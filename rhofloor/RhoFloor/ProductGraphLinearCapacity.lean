module

public import RhoFloor.ProjectivePlaneLinearCapacity

/-!
# Linear capacities of Cartesian products of networks

Rank duality (`rank_duality`) bounds every linear code on an undirected
network by the ranks of the differences of matrix labels on its vertices.
This file carries that bound to Cartesian products with any number of
factors, matches it by coordinate-order routing, and tests it on graphs of
degree three.

Throughout, a network is a `Track76.Ports`, a code is a `Ports.LinearND`
over a field `K` (linear local constraints on arbitrary `K`-modules, so
vector-linear codes are included), every demand carries `B` symbols and
every edge `M` slots.

## Products

* `boxPi`, `boxProd`, `boxPow`: the product `G₀ □ ⋯ □ Gₙ` with an
  arbitrary demand pattern, with the product demand pattern, and the
  power `G^{□ (n + 1)}`.
* `rank_duality_pi`: labels on one factor bound every linear code on the
  product, for every demand pattern; the slots of the other coordinates
  contribute rank zero.
* `RankCert.box_bound`, `RankCert.pow_bound`: the resulting bound for
  product demands.
* `Routes.box`, `Routes.boxProd`, `pow_attains`: coordinate-order routing.
  If the base demand pattern is regular (every vertex is the source of
  `δ` demands and the sink of `δ` demands) the load is balanced and the
  bound is attained.

## Exact capacities, every number of factors

* `cube_capacity`: hypercubes, antipodal demands, every field.
* `heawood_pow_capacity`: powers of the Heawood graph, every field.
* `tutte_pow_capacity`: powers of the Tutte–Coxeter graph, every field.
* `pg_pow_capacity`: powers of the incidence graph of the plane over a
  finite field `F`, every field containing `F`.

In each case the demands are the products of the pairs at the largest
distance of the factor, in both directions.

## Every demand pattern

* `MetricCert`, `box_distance_bound`, `MetricCert.pow_distance_bound`: if
  every factor has labels that dominate its graph distance, the product
  distances of the demands of any linear code, for any demand pattern,
  sum to at most the number of slots.
* `RankCert.metric`: such labels from injectivity on the pairs at the
  largest distance.
* `cube_distance_bound`, `heawood_pow_distance_bound`,
  `biclique_pow_distance_bound` (every field), `pg_pow_distance_bound`
  (fields containing `F`).

## Degree three

* `ccc_distance_bound`, `ccc_routes`, `ccc_capacity`: on the
  cube-connected cycles `CCC_{n+1}` (cubic for `n ≥ 2`; at `n = 0` the
  cycle edge is a self-loop and at `n = 1` the two cycle edges are
  parallel) the pulled-back hypercube labels give the exact linear
  capacity of the antipodal permutation, one symbol per `2 (n + 1)`
  slots, over every field.
* `ccc_cut_bound`, `ccc_cut_capacity`: the same bound holds for every code
  over every finite alphabet, because here it is a sum of cuts.
* `RankCert.pull_bound`, `trunc_heawood_capacity`: labels pulled back
  along a graph map, and the exact linear capacity, over every field, of
  the truncated Heawood graph (called the cycle-split Heawood graph
  below), the cubic graph on 42 vertices obtained from the Heawood graph
  by replacing every vertex with a triangle.

## Scope

* Apart from `ccc_cut_bound` and `ccc_cut_capacity`, every bound here is
  for linear codes only.
* The bounds for hypercubes and cube-connected cycles are sums of
  coordinate cuts. They hold for all codes and show no gap between
  coding and routing that a cut would not show; rank duality adds nothing
  there.
* The products have degree growing with the number of factors. For graphs
  of bounded degree this file contains one infinite family, the
  cube-connected cycles, where the bound is a cut bound, and one graph on
  42 vertices. It contains no bound for an infinite family of bounded
  degree that is not a sum of cuts.
* No comparison with cut bounds is proved for the Heawood, Tutte–Coxeter
  and plane families, nor for the graph on 42 vertices.
* The exact capacities are for product demands of a regular base pattern.
  For other demand patterns only the distance-sum upper bound is proved,
  without a matching routing; this includes all patterns on powers of
  `K₂,₃`. For the Tutte–Coxeter graph no distance-sum bound is proved.
* Nothing here applies to nonlinear codes on the Heawood, Tutte–Coxeter
  or plane families, to general protocols, or to circuit lower bounds.
-/

@[expose] public section
noncomputable section
namespace RhoFloor.LinearNetworkCapacity
open Track76 Fintype Module LinearMap

section Routes
variable {V I E : Type}

/-- `S` parallel slots on every edge and `T` symbols on every demand. -/
def bundle (G : Ports V I E) (T S : Type) : Ports V (I × T) (E × S) where
  s i := G.s i.1
  t i := G.t i.1
  l e := G.l e.1
  r e := G.r e.1

/-- A naming of the slots by symbols *routes* the network when every
symbol can travel from its source to its sink through slots that carry
its name. Stated without paths: any vertex colouring that is constant
along the slots named `i` gives the two ends of demand `i` the same
colour. -/
def Routes (G : Ports V I E) (name : E → I) : Prop :=
  ∀ a : V → I → Bool, (∀ e, a (G.l e) (name e) = a (G.r e) (name e)) →
    ∀ i, a (G.s i) i = a (G.t i) i

variable {G : Ports V I E} {name : E → I}

/-- Routing transports values of any type, not only bits. -/
theorem Routes.any (h : Routes G name) {X : Type} (a : V → I → X)
    (ha : ∀ e, a (G.l e) (name e) = a (G.r e) (name e)) (i : I) :
    a (G.s i) i = a (G.t i) i := by
  classical
  have h1 := h (fun v j => decide (a v j = a (G.s j) j)) (fun e => by rw [ha e]) i
  have h2 : decide (a (G.t i) i = a (G.s i) i) = true := by
    rw [← h1]
    exact decide_eq_true rfl
  exact (of_decide_eq_true h2).symm

/-- A network whose soundness is that of a routing code over some field
is routed. -/
theorem routes_of_field {K : Type} [Field K]
    (h : ∀ a : V → I → K, (∀ e, a (G.l e) (name e) = a (G.r e) (name e)) →
      ∀ i, a (G.s i) i = a (G.t i) i) : Routes G name := by
  intro a ha i
  have h1 := h (fun v j => if a v j then 1 else 0) (fun e => by rw [ha e]) i
  cases hs : a (G.s i) i <;> cases ht : a (G.t i) i <;> simp_all

/-- **Routing is a linear code over every field.** Every vertex stores a
value for every symbol and every slot compares the symbol it is named
after. -/
def Routes.code (h : Routes G name) (K : Type) [Field K] : G.LinearND (fun _ => I → K) K where
  src i := proj i
  dst i := proj i
  lval e := proj (name e)
  rval e := proj (name e)
  sound a ha i := h.any a ha i
  lift := LinearMap.pi fun _ => LinearMap.id
  matchEdge _ _ := rfl
  read _ _ := rfl

/-- Routing moves along any relabelling of symbols and slots that keeps
the ends of every demand and realises every old slot by a new one. -/
theorem Routes.transfer {I' E' : Type} {G' : Ports V I' E'} (h : Routes G name)
    (p : I → I') (q : I' → I) (g : E → E') (name' : E' → I')
    (hpq : ∀ i, p (q i) = i) (hs : ∀ i, G'.s i = G.s (q i)) (ht : ∀ i, G'.t i = G.t (q i))
    (hl : ∀ e, G'.l (g e) = G.l e) (hr : ∀ e, G'.r (g e) = G.r e)
    (hn : ∀ e, name' (g e) = p (name e)) : Routes G' name' := by
  intro a ha i
  have h1 : a (G.s (q i)) (p (q i)) = a (G.t (q i)) (p (q i)) :=
    h (fun v j => a v (p j)) (fun e => by
      have h2 := ha (g e)
      rwa [hl, hr, hn] at h2) (q i)
  rwa [hpq, ← hs, ← ht] at h1

/-- Every demand in both directions. -/
def sym (G : Ports V I E) : Ports V (I ⊕ I) E where
  s := Sum.elim G.s G.t
  t := Sum.elim G.t G.s
  l := G.l
  r := G.r

/-- Two copies of the slots of a routing serve the two directions. -/
def symName {T S : Type} (name : E × S → I × T) : E × (S ⊕ S) → (I ⊕ I) × T
  | (e, .inl x) => (.inl (name (e, x)).1, (name (e, x)).2)
  | (e, .inr x) => (.inr (name (e, x)).1, (name (e, x)).2)

theorem Routes.sym {T S : Type} {name : E × S → I × T} (h : Routes (bundle G T S) name) :
    Routes (bundle (sym G) T (S ⊕ S)) (symName name) := by
  intro a ha
  rintro ⟨i | i, t⟩
  · exact h (fun v j => a v (.inl j.1, j.2)) (fun e => ha (e.1, .inl e.2)) (i, t)
  · exact (h (fun v j => a v (.inr j.1, j.2)) (fun e => ha (e.1, .inr e.2)) (i, t)).symm

end Routes

section Certificate
variable {V I E K U : Type} [Field K] [AddCommGroup U] [Module K U]

/-- A rank-metric certificate for a network: vertex labels whose
difference has rank at most `r` across every supply slot and is injective
across every demand. -/
structure RankCert (K : Type) [Field K] {V I E : Type} (G : Ports V I E) (U : Type)
    [AddCommGroup U] [Module K U] where
  Θ : V → U →ₗ[K] U
  r : ℕ
  pos : 0 < r
  edge : ∀ e, finrank K (range (Θ (G.l e) - Θ (G.r e))) ≤ r
  dem : ∀ d, Function.Injective (Θ (G.s d) - Θ (G.t d))

variable {G : Ports V I E}

/-- A certificate also certifies the network with every demand reversed. -/
def RankCert.sym (c : RankCert K G U) : RankCert K (sym G) U where
  Θ := c.Θ
  r := c.r
  pos := c.pos
  edge := c.edge
  dem
    | .inl d => c.dem d
    | .inr d => (injective_iff_map_eq_zero _).mpr fun x hx =>
        (injective_iff_map_eq_zero _).mp (c.dem d) x (by
          have h : (c.Θ (G.t d) - c.Θ (G.s d)) x = 0 := hx
          rw [← neg_sub, LinearMap.neg_apply, h, neg_zero])

end Certificate

section Box
variable {n : ℕ} {V I E : Fin (n + 1) → Type}

/-- The slots of a Cartesian product: a coordinate `i`, an edge of the
`i`-th factor, a resting vertex in every other factor, and one of the
`S i` parallel slots of that edge. -/
abbrev BoxSlot (V E S : Fin (n + 1) → Type) : Type :=
  Σ i : Fin (n + 1), E i × (∀ k : Fin n, V (i.succAbove k)) × S i

/-- **The Cartesian product `G₀ □ ⋯ □ Gₙ`** with an arbitrary demand
pattern `s t : J → ∀ i, V i`. A supply slot moves one coordinate along an
edge of its factor while all other coordinates rest. -/
def boxPi (G : ∀ i, Ports (V i) (I i) (E i)) (S : Fin (n + 1) → Type) {J : Type}
    (s t : J → ∀ i, V i) : Ports (∀ i, V i) J (BoxSlot V E S) where
  s := s
  t := t
  l e := Fin.insertNth (α := V) e.1 ((G e.1).l e.2.1) e.2.2.1
  r e := Fin.insertNth (α := V) e.1 ((G e.1).r e.2.1) e.2.2.1

/-- The Cartesian product with the product demand pattern: one demand of
every factor, to be met in all coordinates at once, carrying symbols
indexed by `T`. -/
def boxProd (G : ∀ i, Ports (V i) (I i) (E i)) (T : Type) (S : Fin (n + 1) → Type) :
    Ports (∀ i, V i) ((∀ i, I i) × T) (BoxSlot V E S) :=
  boxPi G S (fun d i => (G i).s (d.1 i)) (fun d i => (G i).t (d.1 i))

variable {K : Type} [Field K] [∀ i, Fintype (V i)] [∀ i, Fintype (E i)]
  {G : ∀ i, Ports (V i) (I i) (E i)} {S : Fin (n + 1) → Type} [∀ i, Fintype (S i)]

/-- **Coordinatewise rank duality on a product.** Labels on the `i`-th
factor bound every linear code on the product, for every demand pattern:
the slots of the other coordinates contribute nothing, so the `i`-th
coordinates of the demands have to be carried by the copies of the `i`-th
factor alone. -/
theorem rank_duality_pi {J : Type} [Fintype J] {s t : J → ∀ i, V i}
    {A : (∀ i, V i) → Type} [∀ v, AddCommGroup (A v)] [∀ v, Module K (A v)]
    (C : (boxPi G S s t).LinearND A K) (i : Fin (n + 1)) {U : Type} [AddCommGroup U]
    [Module K U] [Module.Finite K U] (Θ : V i → U →ₗ[K] U) :
    ∑ d, finrank K (range (Θ (s d i) - Θ (t d i))) ≤
      (∏ k, card (V (i.succAbove k))) * card (S i) *
        ∑ e, finrank K (range (Θ ((G i).l e) - Θ ((G i).r e))) := by
  have h := rank_duality C fun v => Θ (v i)
  refine h.trans (le_of_eq ?_)
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hc : ∀ y : (∀ k : Fin n, V (i.succAbove k)) × S i,
        finrank K (range (Θ ((boxPi G S s t).l ⟨i, e, y⟩ i) -
          Θ ((boxPi G S s t).r ⟨i, e, y⟩ i))) =
        finrank K (range (Θ ((G i).l e) - Θ ((G i).r e))) := by
      intro y
      change finrank K (range (Θ (Fin.insertNth (α := V) i ((G i).l e) y.1 i) -
        Θ (Fin.insertNth (α := V) i ((G i).r e) y.1 i))) = _
      rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
    rw [Finset.sum_congr rfl fun y _ => hc y, Finset.sum_const, Finset.card_univ, card_prod,
      card_pi, smul_eq_mul]
  · intro j _ hj
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj.symm
    refine Finset.sum_eq_zero fun y _ => ?_
    change finrank K (range (Θ (Fin.insertNth (α := V) j ((G j).l y.1) y.2.1 (j.succAbove k)) -
      Θ (Fin.insertNth (α := V) j ((G j).r y.1) y.2.1 (j.succAbove k)))) = 0
    rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove, sub_self,
      LinearMap.range_zero, finrank_bot]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

variable [∀ i, Fintype (I i)] {T : Type} [Fintype T]

/-- **Product bound.** A certificate for the `i`-th factor bounds every
linear code for the product demands of `G₀ □ ⋯ □ Gₙ`: the symbols of all
demands fit in the slots of the `i`-th coordinate. -/
theorem RankCert.box_bound {A : (∀ i, V i) → Type} [∀ v, AddCommGroup (A v)]
    [∀ v, Module K (A v)] (i : Fin (n + 1)) {U : Type} [AddCommGroup U] [Module K U]
    [Module.Finite K U] (c : RankCert K (G i) U) (C : (boxProd G T S).LinearND A K) :
    finrank K U * (card (∀ j, I j) * card T) ≤
      c.r * (card (E i) * ((∏ k, card (V (i.succAbove k))) * card (S i))) := by
  have h := rank_duality_pi C i c.Θ
  have hl : ∑ d : (∀ j, I j) × T,
      finrank K (range (c.Θ ((G i).s (d.1 i)) - c.Θ ((G i).t (d.1 i)))) =
        finrank K U * (card (∀ j, I j) * card T) := by
    rw [Finset.sum_congr rfl fun d _ => LinearMap.finrank_range_of_inj (c.dem (d.1 i)),
      Finset.sum_const, Finset.card_univ, card_prod, smul_eq_mul, mul_comm]
  have hr : ∑ e, finrank K (range (c.Θ ((G i).l e) - c.Θ ((G i).r e))) ≤ card (E i) * c.r := by
    refine (Finset.sum_le_sum fun e _ => c.edge e).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  calc finrank K U * (card (∀ j, I j) * card T)
      = ∑ d : (∀ j, I j) × T,
          finrank K (range (c.Θ ((G i).s (d.1 i)) - c.Θ ((G i).t (d.1 i)))) := hl.symm
    _ ≤ (∏ k, card (V (i.succAbove k))) * card (S i) *
          ∑ e, finrank K (range (c.Θ ((G i).l e) - c.Θ ((G i).r e))) := h
    _ ≤ (∏ k, card (V (i.succAbove k))) * card (S i) * (card (E i) * c.r) :=
        Nat.mul_le_mul_left _ hr
    _ = c.r * (card (E i) * ((∏ k, card (V (i.succAbove k))) * card (S i))) := by ring

end Box

section BoxRouting
variable {n : ℕ} {V I E : Fin (n + 1) → Type}

/-- Where the other coordinates rest while coordinate `i` moves: the
coordinates before `i` have arrived at their sinks, those after `i` still
wait at their sources. -/
def rest (G : ∀ i, Ports (V i) (I i) (E i)) (i : Fin (n + 1))
    (c : ∀ k : Fin n, I (i.succAbove k)) (k : Fin n) : V (i.succAbove k) :=
  if (i.succAbove k).val < i.val then (G (i.succAbove k)).t (c k)
  else (G (i.succAbove k)).s (c k)

/-- The product of networks with the slots it needs for coordinate-order
routing: a slot is an edge slot of one factor together with a demand of
every other factor, and lies in the copy where those demands rest. -/
def boxRoute (G : ∀ i, Ports (V i) (I i) (E i)) :
    Ports (∀ i, V i) (∀ i, I i) (Σ i : Fin (n + 1), E i × ∀ k : Fin n, I (i.succAbove k)) where
  s d i := (G i).s (d i)
  t d i := (G i).t (d i)
  l e := Fin.insertNth (α := V) e.1 ((G e.1).l e.2.1) (rest G e.1 e.2.2)
  r e := Fin.insertNth (α := V) e.1 ((G e.1).r e.2.1) (rest G e.1 e.2.2)

/-- The product demand carried by a slot of `boxRoute`. -/
def boxName (name : ∀ i, E i → I i)
    (e : Σ i : Fin (n + 1), E i × ∀ k : Fin n, I (i.succAbove k)) : ∀ i, I i :=
  Fin.insertNth (α := I) e.1 (name e.1 e.2.1) e.2.2

/-- **Coordinate-order routing.** If every factor is routed, so is the
product: a product demand moves its coordinates one after the other, each
along the route of its factor. -/
theorem Routes.box {G : ∀ i, Ports (V i) (I i) (E i)} {name : ∀ i, E i → I i}
    (h : ∀ i, Routes (G i) (name i)) : Routes (boxRoute G) (boxName name) := by
  intro a ha d
  let hyb : ℕ → ∀ j, V j := fun m j => if j.val < m then (G j).t (d j) else (G j).s (d j)
  have step : ∀ m (hm : m < n + 1), a (hyb m) d = a (hyb (m + 1)) d := by
    intro m hm
    have hrest : rest G ⟨m, hm⟩ (Fin.removeNth ⟨m, hm⟩ d) = Fin.removeNth ⟨m, hm⟩ (hyb m) :=
      rfl
    have key := (h ⟨m, hm⟩).any
      (fun v x => a (Function.update (hyb m) ⟨m, hm⟩ v) (Function.update d ⟨m, hm⟩ x))
      (fun e => by
        have h1 := ha ⟨⟨m, hm⟩, e, Fin.removeNth ⟨m, hm⟩ d⟩
        simp only [boxRoute, boxName, hrest, Fin.insertNth_removeNth] at h1
        exact h1) (d ⟨m, hm⟩)
    have e0 : Function.update d ⟨m, hm⟩ (d ⟨m, hm⟩) = d := Function.update_eq_self _ _
    have e1 : Function.update (hyb m) ⟨m, hm⟩ ((G ⟨m, hm⟩).s (d ⟨m, hm⟩)) = hyb m := by
      funext j
      by_cases hj : j = ⟨m, hm⟩
      · subst hj
        simp [hyb]
      · simp [Function.update_of_ne hj]
    have e2 : Function.update (hyb m) ⟨m, hm⟩ ((G ⟨m, hm⟩).t (d ⟨m, hm⟩)) = hyb (m + 1) := by
      funext j
      by_cases hj : j = ⟨m, hm⟩
      · subst hj
        simp [hyb]
      · have hne : j.val ≠ m := fun h => hj (Fin.ext h)
        have hiff : j.val < m + 1 ↔ j.val < m := by omega
        simp [Function.update_of_ne hj, hyb, hiff]
    rw [e0, e1, e2] at key
    exact key
  have all : ∀ m, m ≤ n + 1 → a (hyb 0) d = a (hyb m) d := by
    intro m
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih => exact fun hm => (ih (by omega)).trans (step m (by omega))
  have h0 : hyb 0 = (boxRoute G).s d := by
    funext j
    simp [hyb, boxRoute]
  have h1 : hyb (n + 1) = (boxRoute G).t d := by
    funext j
    simp [hyb, boxRoute, j.isLt]
  rw [← h0, ← h1]
  exact all (n + 1) le_rfl

end BoxRouting

section BoxTransfer
variable {n : ℕ} {V I E : Fin (n + 1) → Type} (G : ∀ i, Ports (V i) (I i) (E i))
  {T S : Fin (n + 1) → Type} {δ : Fin (n + 1) → ℕ} (σs σt : ∀ i, I i ≃ V i × Fin (δ i))

/-- Index a resting demand by the vertex where it rests and one of `δ`
labels: by its sink before coordinate `i`, by its source after it. -/
def restEquiv (i : Fin (n + 1)) (k : Fin n) :
    I (i.succAbove k) ≃ V (i.succAbove k) × Fin (δ (i.succAbove k)) :=
  if (i.succAbove k).val < i.val then σt (i.succAbove k) else σs (i.succAbove k)

theorem restEquiv_fst (hs : ∀ i d, (σs i d).1 = (G i).s d) (ht : ∀ i d, (σt i d).1 = (G i).t d)
    (i : Fin (n + 1)) (c : ∀ k : Fin n, I (i.succAbove k)) (k : Fin n) :
    (restEquiv σs σt i k (c k)).1 = rest G i c k := by
  unfold restEquiv rest
  split_ifs
  · exact ht _ _
  · exact hs _ _

variable {T' : Type} {S' : Fin (n + 1) → Type} (eT : T' ≃ ∀ i, T i)
  (eS : ∀ i, S' i ≃ S i × ∀ k : Fin n, Fin (δ (i.succAbove k)) × T (i.succAbove k))

/-- A tuple of symbols of the factors is one symbol of the product. -/
def boxSymbol (d : ∀ i, I i × T i) : (∀ i, I i) × T' :=
  (fun i => (d i).1, eT.symm fun i => (d i).2)

/-- The slot of the Cartesian product that realises a slot of `boxRoute`. -/
def boxSlot
    (e : Σ i : Fin (n + 1), (E i × S i) × ∀ k : Fin n, I (i.succAbove k) × T (i.succAbove k)) :
    BoxSlot V E S' :=
  ⟨e.1, e.2.1.1, rest (fun i => bundle (G i) (T i) (S i)) e.1 e.2.2,
    (eS e.1).symm (e.2.1.2, fun k => ((restEquiv σs σt e.1 k (e.2.2 k).1).2, (e.2.2 k).2))⟩

/-- The slot of `boxRoute` read off a slot of the Cartesian product. -/
def boxSlotInv (e : BoxSlot V E S') :
    Σ i : Fin (n + 1), (E i × S i) × ∀ k : Fin n, I (i.succAbove k) × T (i.succAbove k) :=
  ⟨e.1, (e.2.1, (eS e.1 e.2.2.2).1), fun k =>
    ((restEquiv σs σt e.1 k).symm (e.2.2.1 k, ((eS e.1 e.2.2.2).2 k).1),
      ((eS e.1 e.2.2.2).2 k).2)⟩

theorem boxSlotInv_boxSlot (hs : ∀ i d, (σs i d).1 = (G i).s d)
    (ht : ∀ i d, (σt i d).1 = (G i).t d)
    (e : Σ i : Fin (n + 1), (E i × S i) × ∀ k : Fin n, I (i.succAbove k) × T (i.succAbove k)) :
    boxSlotInv σs σt eS (boxSlot G σs σt eS e) = e := by
  obtain ⟨i, ⟨e, x⟩, c⟩ := e
  change boxSlotInv σs σt eS ⟨i, e, rest (fun i => bundle (G i) (T i) (S i)) i c,
    (eS i).symm (x, fun k => ((restEquiv σs σt i k (c k).1).2, (c k).2))⟩ = _
  simp only [boxSlotInv]
  rw [Equiv.apply_symm_apply]
  refine congrArg (Sigma.mk i) (Prod.ext rfl (funext fun k => Prod.ext ?_ rfl))
  have h := restEquiv_fst G σs σt hs ht i (fun k => (c k).1) k
  change (restEquiv σs σt i k).symm (rest (fun i => bundle (G i) (T i) (S i)) i c k,
    (restEquiv σs σt i k (c k).1).2) = (c k).1
  rw [show rest (fun i => bundle (G i) (T i) (S i)) i c k =
    (restEquiv σs σt i k (c k).1).1 from h.symm, Prod.mk.eta, Equiv.symm_apply_apply]

/-- The symbol carried by a slot of the Cartesian product. -/
def boxProdName (name : ∀ i, E i × S i → I i × T i) (e : BoxSlot V E S') : (∀ i, I i) × T' :=
  boxSymbol eT (boxName name (boxSlotInv σs σt eS e))

/-- **Routing on a Cartesian product.** Let every factor be routed with
`T i` symbols per demand and `S i` slots per edge, and let every vertex of
the `i`-th factor be the source of `δ i` demands and the sink of `δ i`
demands. Then the product demands are routed on the Cartesian product
with one symbol for every tuple of symbols, and with one slot on an edge
of coordinate `i` for every slot of the factor and every choice of a
demand label and a symbol in each other coordinate. Every copy of every
factor carries the same load. -/
theorem Routes.boxProd {name : ∀ i, E i × S i → I i × T i}
    (h : ∀ i, Routes (bundle (G i) (T i) (S i)) (name i))
    (hs : ∀ i d, (σs i d).1 = (G i).s d) (ht : ∀ i d, (σt i d).1 = (G i).t d) :
    Routes (boxProd G T' S') (boxProdName σs σt eT eS name) :=
  (Routes.box h).transfer (boxSymbol eT) (fun d i => (d.1 i, eT d.2 i)) (boxSlot G σs σt eS) _
    (fun d => Prod.ext rfl (eT.symm_apply_apply d.2)) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
    (fun e => by rw [boxProdName, boxSlotInv_boxSlot G σs σt eS hs ht])

end BoxTransfer

section Power
variable {V I E : Type}

/-- **The Cartesian power `G^{□ (n + 1)}`** with `M` parallel slots on
every edge and `B` symbols on every product demand. -/
abbrev boxPow (G : Ports V I E) (n B M : ℕ) :
    Ports (Fin (n + 1) → V) ((Fin (n + 1) → I) × Fin B)
      (BoxSlot (fun _ : Fin (n + 1) => V) (fun _ => E) fun _ => Fin M) :=
  boxProd (fun _ : Fin (n + 1) => G) (Fin B) fun _ => Fin M

/-- If every value of `f` is taken exactly `δ` times, the domain is
indexed by the value together with one of `δ` labels. -/
def fiberEquiv [Finite I] {f : I → V} {δ : ℕ} (h : ∀ v, Nat.card {d // f d = v} = δ) :
    I ≃ V × Fin δ :=
  (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight fun v => Finite.equivFinOfCardEq (h v)).trans
      (Equiv.sigmaEquivProd V (Fin δ)))

theorem fiberEquiv_fst [Finite I] {f : I → V} {δ : ℕ} (h : ∀ v, Nat.card {d // f d = v} = δ)
    (d : I) : (fiberEquiv h d).1 = f d :=
  rfl

/-- **Routing on a Cartesian power.** If `G` is routed with `|T₀|` symbols
per demand and `|S₀|` slots per edge, and every vertex is the source of
`δ` demands and the sink of `δ` demands, then `G^{□ (n + 1)}` is routed
with `|T₀|^(n+1)` symbols per product demand and `|S₀| (δ |T₀|)^n` slots
per edge. -/
theorem pow_attains [Fintype I] (G : Ports V I E) {T₀ S₀ : Type} [Fintype T₀] [Fintype S₀]
    {name : E × S₀ → I × T₀} (h : Routes (bundle G T₀ S₀) name) {δ : ℕ}
    (hs : ∀ v, Nat.card {d // G.s d = v} = δ) (ht : ∀ v, Nat.card {d // G.t d = v} = δ)
    (n : ℕ) (K : Type) [Field K] {B M : ℕ} (hB : B = card T₀ ^ (n + 1))
    (hM : M = card S₀ * (δ * card T₀) ^ n) :
    Nonempty ((boxPow G n B M).LinearND (fun _ => (Fin (n + 1) → I) × Fin B → K) K) := by
  have eT : Fin B ≃ (Fin (n + 1) → T₀) := Fintype.equivOfCardEq (by simp [hB])
  have eS : Fin M ≃ S₀ × (Fin n → Fin δ × T₀) := Fintype.equivOfCardEq (by simp [hM])
  exact ⟨(Routes.boxProd (fun _ : Fin (n + 1) => G) (fun _ => fiberEquiv hs)
    (fun _ => fiberEquiv ht) eT (fun _ => eS) (fun _ => h) (fun _ _ => rfl)
    (fun _ _ => rfl)).code K⟩

/-- **Product bound for a Cartesian power.** Let `G` carry a certificate
that is tight at `|T₀|` symbols per demand and `|S₀|` slots per edge, and
let every vertex be the source of `δ` demands. Then no linear code on
`G^{□ (n + 1)}` beats `|T₀| / (|S₀| δ^n)` symbols per product demand per
slot. -/
theorem RankCert.pow_bound {K U : Type} [Field K] [AddCommGroup U] [Module K U]
    [Module.Finite K U] [Fintype V] [Fintype I] [Fintype E] [Nonempty V] [Nonempty E]
    {G : Ports V I E} (c : RankCert K G U) {T₀ S₀ : Type} [Fintype T₀] [Fintype S₀]
    (tight : finrank K U * (card I * card T₀) = c.r * (card E * card S₀)) {δ : ℕ}
    (hs : ∀ v, Nat.card {d // G.s d = v} = δ) {n B M : ℕ}
    {A : (Fin (n + 1) → V) → Type} [∀ v, AddCommGroup (A v)] [∀ v, Module K (A v)]
    (C : (boxPow G n B M).LinearND A K) : card S₀ * δ ^ n * B ≤ card T₀ * M := by
  have hI : card I = δ * card V := by
    rw [Fintype.card_congr (fiberEquiv hs), card_prod, card_fin, mul_comm]
  have h := RankCert.box_bound (G := fun _ : Fin (n + 1) => G) (T := Fin B)
    (S := fun _ => Fin M) 0 c C
  simp only [card_fun, card_fin, Finset.prod_const, Finset.card_univ] at h
  have key : (c.r * card E * card V ^ n) * (card S₀ * δ ^ n * B) ≤
      (c.r * card E * card V ^ n) * (card T₀ * M) :=
    calc (c.r * card E * card V ^ n) * (card S₀ * δ ^ n * B)
        = c.r * (card E * card S₀) * ((δ * card V) ^ n * B) := by ring
      _ = finrank K U * (card I * card T₀) * (card I ^ n * B) := by rw [tight, hI]
      _ = card T₀ * (finrank K U * (card I ^ (n + 1) * B)) := by ring
      _ ≤ card T₀ * (c.r * (card E * (card V ^ n * M))) := Nat.mul_le_mul_left _ h
      _ = (c.r * card E * card V ^ n) * (card T₀ * M) := by ring
  exact Nat.le_of_mul_le_mul_left key
    (Nat.mul_pos (Nat.mul_pos c.pos card_pos) (pow_pos card_pos n))

end Power

section Cube
variable {K : Type} [Field K]

/-- A single edge with one demand in each direction. -/
def edgePorts : Ports Bool Bool Unit where
  s b := b
  t b := !b
  l _ := false
  r _ := true

/-- The first slot of the edge carries the demand out of `false`, the
second the demand out of `true`. -/
def edgeName (e : Unit × Fin 2) : Bool × Fin 1 :=
  (decide (e.2 = 1), 0)

theorem edge_routes : Routes (bundle edgePorts (Fin 1) (Fin 2)) edgeName := by
  intro a ha
  have h0 := ha ((), 0)
  have h1 := ha ((), 1)
  rintro ⟨b, t⟩
  obtain rfl : t = 0 := Subsingleton.elim _ _
  cases b
  · exact h0
  · exact h1.symm

/-- The labels `0` and `1` on the two ends of an edge. -/
def edgeCert (K : Type) [Field K] : RankCert K edgePorts K where
  Θ b := if b then LinearMap.id else 0
  r := 1
  pos := Nat.one_pos
  edge _ := (Submodule.finrank_le _).trans (by simp)
  dem d := by
    cases d
    · intro x y h
      simpa [edgePorts] using h
    · intro x y h
      simpa [edgePorts] using h

theorem edge_regular : (∀ v, Nat.card {d // edgePorts.s d = v} = 1) ∧
    ∀ v, Nat.card {d // edgePorts.t d = v} = 1 := by
  constructor <;> intro v <;> rw [Nat.card_eq_fintype_card] <;> revert v <;> decide

/-- **Hypercubes, every dimension, every field.** On the hypercube
`Q_{n+1}` let every vertex send to its antipode. No linear code beats one
symbol per two slots, and bit-fixing routing attains it. -/
theorem cube_capacity (K : Type) [Field K] (n : ℕ) :
    (∀ (B M : ℕ) (A : (Fin (n + 1) → Bool) → Type) [∀ v, AddCommGroup (A v)]
      [∀ v, Module K (A v)], (boxPow edgePorts n B M).LinearND A K → 2 * B ≤ M) ∧
    Nonempty ((boxPow edgePorts n 1 2).LinearND
      (fun _ => (Fin (n + 1) → Bool) × Fin 1 → K) K) := by
  refine ⟨fun B M A _ _ C => ?_, pow_attains edgePorts edge_routes edge_regular.1
    edge_regular.2 n K (by simp) (by simp)⟩
  have h := (edgeCert K).pow_bound (T₀ := Fin 1) (S₀ := Fin 2) (by simp [edgeCert])
    edge_regular.1 C
  simpa using h

end Cube

section Boards
open Track85
variable {K : Type} [Field K]

/-- A board on the finite vertex set `Fin N`: its edges and its pairs,
without multiplicities. -/
def finBoard (P : Board) (N : ℕ) [NeZero N] : Ports (Fin N) P.Item P.Wire where
  s i := Fin.ofNat N (P.pairs.get i).1
  t i := Fin.ofNat N (P.pairs.get i).2
  l e := Fin.ofNat N (P.edges.get e).1
  r e := Fin.ofNat N (P.edges.get e).2

/-- A checked table of paths routes the board. -/
theorem board_routes {P : Board} {B M : ℕ} [NeZero P.pairs.length] [NeZero B]
    [NeZero P.edges.length] [NeZero M] (N : ℕ) [NeZero N] (names : List (List Arc))
    (paths : List (List (List Hop)))
    (ok : ∀ i : P.Item × Fin B, follows P B M names i (P.pairs.get i.1).1
      (((paths[i.1.val]?.getD [])[i.2.val]?).getD [])) :
    Routes (bundle (finBoard P N) (Fin B) (Fin M)) (wireName P B names) := by
  intro a ha i
  exact chain Bool names (fun v => a (Fin.ofNat N v)) i ha _ _ (ok i)

theorem mulVecLin_sub {k : ℕ} (M N : Matrix (Fin k) (Fin k) K) :
    M.mulVecLin - N.mulVecLin = (M - N).mulVecLin := by
  refine LinearMap.ext fun v => ?_
  simp

/-- The label of a vertex as a matrix over `K`. -/
def Cert.mat (c : Cert) (K : Type) [Field K] (v : ℕ) : Matrix (Fin c.k) (Fin c.k) K :=
  fun i j => (c.th v i j : K)

/-- A packed certificate, read over a field in which `n = 0` and `N ≠ 0`,
is a rank-metric certificate for the board on `Fin N`. -/
def Cert.rankCert (c : Cert) {P : Board} (N : ℕ) [NeZero N] (hr : 0 < c.r)
    (hE : ∀ e : P.Wire, (P.edges.get e).1 < N ∧ (P.edges.get e).2 < N)
    (hP : ∀ d : P.Item, (P.pairs.get d).1 < N ∧ (P.pairs.get d).2 < N)
    (he : edgeOk P c = true) (hd : pairOk P c 0 P.pairs.length = true)
    (hn : (c.n : K) = 0) (hN : (c.N : K) ≠ 0) : RankCert K (finBoard P N) (Fin c.k → K) where
  Θ v := (c.mat K v.val).mulVecLin
  r := c.r
  pos := hr
  edge e := by
    simp only [edgeOk, decide_eq_true_eq] at he
    have la : (Fin.ofNat N (P.edges.get e).1).val = (P.edges.get e).1 :=
      Nat.mod_eq_of_lt (hE e).1
    have lb : (Fin.ofNat N (P.edges.get e).2).val = (P.edges.get e).2 :=
      Nat.mod_eq_of_lt (hE e).2
    change finrank K (range ((c.mat K (Fin.ofNat N (P.edges.get e).1).val).mulVecLin -
      (c.mat K (Fin.ofNat N (P.edges.get e).2).val).mulVecLin)) ≤ c.r
    rw [la, lb, mulVecLin_sub]
    have hUW : c.mat K (P.edges.get e).1 - c.mat K (P.edges.get e).2 =
        (Matrix.of fun (i : Fin c.k) (q : Fin c.r) => (c.u e i q : K)) *
          (Matrix.of fun (q : Fin c.r) (j : Fin c.k) => (c.v e q j : K)) := by
      ext i j
      have h := cast_zero (K := K) hn (he e i j)
      rw [List.sum_ofFn] at h
      push_cast at h
      rw [Matrix.sub_apply, Matrix.mul_apply]
      exact sub_eq_zero.mp h
    rw [hUW]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  dem d := by
    simp only [pairOk, decide_eq_true_eq] at hd
    have hd' := hd d (Nat.zero_le _) d.isLt
    have la : (Fin.ofNat N (P.pairs.get d).1).val = (P.pairs.get d).1 :=
      Nat.mod_eq_of_lt (hP d).1
    have lb : (Fin.ofNat N (P.pairs.get d).2).val = (P.pairs.get d).2 :=
      Nat.mod_eq_of_lt (hP d).2
    change Function.Injective ((c.mat K (Fin.ofNat N (P.pairs.get d).1).val).mulVecLin -
      (c.mat K (Fin.ofNat N (P.pairs.get d).2).val).mulVecLin)
    rw [la, lb, mulVecLin_sub]
    refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
    let D : Fin c.k → Fin c.k → K := fun q j =>
      (c.th (P.pairs.get d).1 q j : K) - (c.th (P.pairs.get d).2 q j : K)
    have hD : ∀ q, ∑ j, D q j * z j = 0 := fun q => congrFun hz q
    have inv : ∀ a j : Fin c.k, ∑ q : Fin c.k, (c.g d a q : K) * D q j =
        if a = j then (c.den d : K) else 0 := by
      intro a j
      have h := cast_zero (K := K) hn (hd'.2 a j)
      rw [List.sum_ofFn] at h
      push_cast at h
      exact sub_eq_zero.mp h
    have hc : (c.den d : K) ≠ 0 := by
      obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero hd'.1
      intro h0
      apply hN
      rw [hm]
      push_cast
      rw [h0, zero_mul]
    funext a
    have e2 : ∑ j, (∑ q : Fin c.k, (c.g d a q : K) * D q j) * z j = 0 := by
      calc ∑ j, (∑ q : Fin c.k, (c.g d a q : K) * D q j) * z j
          = ∑ q : Fin c.k, (c.g d a q : K) * ∑ j, D q j * z j := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun q _ =>
              Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
        _ = 0 := by simp [hD]
    simp only [inv, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at e2
    exact (mul_eq_zero.mp e2).resolve_left hc

end Boards

section Heawood
open Track85
variable {K : Type} [Field K]

/-- The Heawood graph on fourteen vertices, with its 28 non-flags as
demands in both directions: every vertex sends to the four vertices at
distance three. -/
abbrev heawoodSym : Ports (Fin 14) (Track92.heawood.Item ⊕ Track92.heawood.Item)
    Track92.heawood.Wire :=
  sym (finBoard Track92.heawood 14)

theorem heawood_routes : ∃ name, Routes (bundle heawoodSym (Fin 1) (Fin 4 ⊕ Fin 4)) name := by
  let : NeZero Track92.heawood.pairs.length := ⟨by decide⟩
  let : NeZero Track92.heawood.edges.length := ⟨by decide⟩
  exact ⟨_, (board_routes 14 h92Names h92Paths (by decide +kernel)).sym⟩

theorem heawood_regular : (∀ v, Nat.card {d // heawoodSym.s d = v} = 4) ∧
    ∀ v, Nat.card {d // heawoodSym.t d = v} = 4 := by
  constructor <;> intro v <;> rw [Nat.card_eq_fintype_card] <;> revert v <;> decide +kernel

private theorem heawood_lt : (∀ e : Track92.heawood.Wire,
      (Track92.heawood.edges.get e).1 < 14 ∧ (Track92.heawood.edges.get e).2 < 14) ∧
    ∀ d : Track92.heawood.Item,
      (Track92.heawood.pairs.get d).1 < 14 ∧ (Track92.heawood.pairs.get d).2 < 14 := by
  decide +kernel

/-- **Upper bound for the Cartesian powers of the Heawood graph, every
field.** -/
theorem heawood_pow_bound {n B M : ℕ} {A : (Fin (n + 1) → Fin 14) → Type}
    [∀ v, AddCommGroup (A v)] [∀ v, Module K (A v)]
    (C : (boxPow heawoodSym n B M).LinearND A K) : 8 * 4 ^ n * B ≤ M := by
  have : Nonempty Track92.heawood.Wire := ⟨⟨0, by decide⟩⟩
  by_cases h2 : (2 : K) = 0
  · have h := (h92Two.rankCert (K := K) 14 (by decide) heawood_lt.1 heawood_lt.2
      (by decide +kernel) (by decide +kernel) (by change ((2 : ℤ) : K) = 0; exact_mod_cast h2)
      (by change ((1 : ℤ) : K) ≠ 0; simp)).sym.pow_bound (T₀ := Fin 1) (S₀ := Fin 4 ⊕ Fin 4)
      (by
        simp only [Module.finrank_fin_fun, card_sum, card_fin, RankCert.sym, Cert.rankCert]
        decide +kernel) heawood_regular.1 C
    simpa using h
  · have h8 : ((8 : ℤ) : K) ≠ 0 := by
      have e : ((8 : ℤ) : K) = 2 ^ 3 := by norm_num
      rw [e]
      exact pow_ne_zero 3 h2
    have h := (h92Odd.rankCert (K := K) 14 (by decide) heawood_lt.1 heawood_lt.2
      (by decide +kernel) (by decide +kernel) (by change ((0 : ℤ) : K) = 0; simp)
      h8).sym.pow_bound (T₀ := Fin 1) (S₀ := Fin 4 ⊕ Fin 4)
      (by
        simp only [Module.finrank_fin_fun, card_sum, card_fin, RankCert.sym, Cert.rankCert]
        decide +kernel) heawood_regular.1 C
    simpa using h

/-- **Exact linear capacity of every Cartesian power of the Heawood
graph, over every field.** In `Heawood^{□ (n + 1)}`, a graph on
`14^(n+1)` vertices of degree `3 (n + 1)` and diameter `3 (n + 1)`, let
every vertex send to the `4^(n+1)` vertices at distance three in every
coordinate. No linear code beats one symbol per `8 · 4^n` slots, and
coordinate-order geodesic routing attains it. -/
theorem heawood_pow_capacity (K : Type) [Field K] (n : ℕ) :
    (∀ (B M : ℕ) (A : (Fin (n + 1) → Fin 14) → Type) [∀ v, AddCommGroup (A v)]
      [∀ v, Module K (A v)], (boxPow heawoodSym n B M).LinearND A K → 8 * 4 ^ n * B ≤ M) ∧
    Nonempty ((boxPow heawoodSym n 1 (8 * 4 ^ n)).LinearND
      (fun _ => (Fin (n + 1) → Track92.heawood.Item ⊕ Track92.heawood.Item) × Fin 1 → K) K) := by
  obtain ⟨name, h⟩ := heawood_routes
  exact ⟨fun _ _ _ _ _ C => heawood_pow_bound C,
    pow_attains heawoodSym h heawood_regular.1 heawood_regular.2 n K (by simp) (by simp)⟩

/-- A certificate of ratio one third for the Heawood graph, over every
field. -/
theorem heawood_cert (K : Type) [Field K] :
    ∃ (k : ℕ) (c : RankCert K heawoodSym (Fin k → K)), finrank K (Fin k → K) = 3 * c.r := by
  by_cases h2 : (2 : K) = 0
  · exact ⟨_, (h92Two.rankCert (K := K) 14 (by decide) heawood_lt.1 heawood_lt.2
      (by decide +kernel) (by decide +kernel) (by change ((2 : ℤ) : K) = 0; exact_mod_cast h2)
      (by change ((1 : ℤ) : K) ≠ 0; simp)).sym, (by
        simp only [Module.finrank_fin_fun, RankCert.sym, Cert.rankCert]
        decide +kernel)⟩
  · have h8 : ((8 : ℤ) : K) ≠ 0 := by
      have e : ((8 : ℤ) : K) = 2 ^ 3 := by norm_num
      rw [e]
      exact pow_ne_zero 3 h2
    exact ⟨_, (h92Odd.rankCert (K := K) 14 (by decide) heawood_lt.1 heawood_lt.2
      (by decide +kernel) (by decide +kernel) (by change ((0 : ℤ) : K) = 0; simp) h8).sym, (by
        simp only [Module.finrank_fin_fun, RankCert.sym, Cert.rankCert]
        decide +kernel)⟩

end Heawood

section Tutte
open Track85
variable {K : Type} [Field K]

/-- The Tutte-Coxeter graph on thirty vertices, with its 120 antipodal
pairs as demands in both directions: every vertex sends to the eight
vertices at distance four. -/
abbrev tutteSym : Ports (Fin 30) (Track92.tutte.Item ⊕ Track92.tutte.Item) Track92.tutte.Wire :=
  sym (finBoard Track92.tutte 30)

theorem tutte_routes : ∃ name, Routes (bundle tutteSym (Fin 3) (Fin 32 ⊕ Fin 32)) name := by
  let : NeZero Track92.tutte.pairs.length := ⟨by decide⟩
  let : NeZero Track92.tutte.edges.length := ⟨by decide⟩
  exact ⟨_, (board_routes 30 tcNames tcPaths (by decide +kernel)).sym⟩

theorem tutte_regular : (∀ v, Nat.card {d // tutteSym.s d = v} = 8) ∧
    ∀ v, Nat.card {d // tutteSym.t d = v} = 8 := by
  constructor <;> intro v <;> rw [Nat.card_eq_fintype_card] <;> revert v <;> decide +kernel

private theorem tutte_lt : (∀ e : Track92.tutte.Wire,
      (Track92.tutte.edges.get e).1 < 30 ∧ (Track92.tutte.edges.get e).2 < 30) ∧
    ∀ d : Track92.tutte.Item,
      (Track92.tutte.pairs.get d).1 < 30 ∧ (Track92.tutte.pairs.get d).2 < 30 := by
  decide +kernel

private theorem tcTwo_edge' : edgeOk Track92.tutte tcTwo = true := by decide +kernel
private theorem tcTwo_q0 : pairOk Track92.tutte tcTwo 0 20 = true := by decide +kernel
private theorem tcTwo_q1 : pairOk Track92.tutte tcTwo 20 40 = true := by decide +kernel
private theorem tcTwo_q2 : pairOk Track92.tutte tcTwo 40 60 = true := by decide +kernel
private theorem tcTwo_q3 : pairOk Track92.tutte tcTwo 60 80 = true := by decide +kernel
private theorem tcTwo_q4 : pairOk Track92.tutte tcTwo 80 100 = true := by decide +kernel
private theorem tcTwo_q5 : pairOk Track92.tutte tcTwo 100 120 = true := by decide +kernel
private theorem tcTwo_pair' : pairOk Track92.tutte tcTwo 0 120 = true :=
  pair_split (pair_split (pair_split tcTwo_q0 tcTwo_q1) (pair_split tcTwo_q2 tcTwo_q3))
    (pair_split tcTwo_q4 tcTwo_q5)

private theorem tcThree_edge' : edgeOk Track92.tutte tcThree = true := by decide +kernel
private theorem tcThree_q0 : pairOk Track92.tutte tcThree 0 60 = true := by decide +kernel
private theorem tcThree_q1 : pairOk Track92.tutte tcThree 60 120 = true := by decide +kernel

private theorem tcFive_edge' : edgeOk Track92.tutte tcFive = true := by decide +kernel
private theorem tcFive_q0 : pairOk Track92.tutte tcFive 0 60 = true := by decide +kernel
private theorem tcFive_q1 : pairOk Track92.tutte tcFive 60 120 = true := by decide +kernel

private theorem tcInt_edge' : edgeOk Track92.tutte tcInt = true := by decide +kernel
private theorem tcInt_pair' : pairOk Track92.tutte tcInt 0 120 = true := by decide +kernel

/-- A rank-metric certificate for the Tutte-Coxeter graph over every
field: the four packed certificates of the base graph, by characteristic. -/
theorem tutte_cert (K : Type) [Field K] : ∃ (k : ℕ) (c : RankCert K tutteSym (Fin k → K)),
    finrank K (Fin k → K) * (card (Track92.tutte.Item ⊕ Track92.tutte.Item) * card (Fin 3)) =
      c.r * (card Track92.tutte.Wire * card (Fin 32 ⊕ Fin 32)) := by
  by_cases h2 : (2 : K) = 0
  · exact ⟨_, (tcTwo.rankCert (K := K) 30 (by decide) tutte_lt.1 tutte_lt.2 tcTwo_edge'
      tcTwo_pair' (by change ((2 : ℤ) : K) = 0; exact_mod_cast h2)
      (by change ((1 : ℤ) : K) ≠ 0; simp)).sym, by
        simp only [Module.finrank_fin_fun, card_sum, card_fin, RankCert.sym, Cert.rankCert]
        decide +kernel⟩
  by_cases h3 : (3 : K) = 0
  · exact ⟨_, (tcThree.rankCert (K := K) 30 (by decide) tutte_lt.1 tutte_lt.2 tcThree_edge'
      (pair_split tcThree_q0 tcThree_q1) (by change ((3 : ℤ) : K) = 0; exact_mod_cast h3)
      (by change ((1 : ℤ) : K) ≠ 0; simp)).sym, by
        simp only [Module.finrank_fin_fun, card_sum, card_fin, RankCert.sym, Cert.rankCert]
        decide +kernel⟩
  by_cases h5 : (5 : K) = 0
  · exact ⟨_, (tcFive.rankCert (K := K) 30 (by decide) tutte_lt.1 tutte_lt.2 tcFive_edge'
      (pair_split tcFive_q0 tcFive_q1) (by change ((5 : ℤ) : K) = 0; exact_mod_cast h5)
      (by change ((1 : ℤ) : K) ≠ 0; simp)).sym, by
        simp only [Module.finrank_fin_fun, card_sum, card_fin, RankCert.sym, Cert.rankCert]
        decide +kernel⟩
  have h7200 : ((7200 : ℤ) : K) ≠ 0 := by
    have e : ((7200 : ℤ) : K) = 2 ^ 5 * 3 ^ 2 * 5 ^ 2 := by norm_num
    rw [e]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 5 h2) (pow_ne_zero 2 h3)) (pow_ne_zero 2 h5)
  exact ⟨_, (tcInt.rankCert (K := K) 30 (by decide) tutte_lt.1 tutte_lt.2 tcInt_edge'
    tcInt_pair' (by change ((0 : ℤ) : K) = 0; simp) h7200).sym, by
      simp only [Module.finrank_fin_fun, card_sum, card_fin, RankCert.sym, Cert.rankCert]
      decide +kernel⟩

/-- **Upper bound for the Cartesian powers of the Tutte-Coxeter graph,
every field.** -/
theorem tutte_pow_bound {n B M : ℕ} {A : (Fin (n + 1) → Fin 30) → Type}
    [∀ v, AddCommGroup (A v)] [∀ v, Module K (A v)]
    (C : (boxPow tutteSym n B M).LinearND A K) : 64 * 8 ^ n * B ≤ 3 * M := by
  have : Nonempty Track92.tutte.Wire := ⟨⟨0, by decide⟩⟩
  obtain ⟨k, c, hc⟩ := tutte_cert K
  have h := c.pow_bound (T₀ := Fin 3) (S₀ := Fin 32 ⊕ Fin 32) hc tutte_regular.1 C
  simpa using h

/-- **Exact linear capacity of every Cartesian power of the Tutte-Coxeter
graph, over every field.** In `Tutte^{□ (n + 1)}`, a graph on `30^(n+1)`
vertices of degree `3 (n + 1)` and diameter `4 (n + 1)`, let every vertex
send to the `8^(n+1)` vertices at distance four in every coordinate. No
linear code beats three symbols per `64 · 8^n` slots, and coordinate-order
geodesic routing attains it with `3^(n+1)` symbols and `64 · 24^n` slots. -/
theorem tutte_pow_capacity (K : Type) [Field K] (n : ℕ) :
    (∀ (B M : ℕ) (A : (Fin (n + 1) → Fin 30) → Type) [∀ v, AddCommGroup (A v)]
      [∀ v, Module K (A v)], (boxPow tutteSym n B M).LinearND A K → 64 * 8 ^ n * B ≤ 3 * M) ∧
    Nonempty ((boxPow tutteSym n (3 ^ (n + 1)) (64 * 24 ^ n)).LinearND
      (fun _ => (Fin (n + 1) → Track92.tutte.Item ⊕ Track92.tutte.Item) ×
        Fin (3 ^ (n + 1)) → K) K) := by
  obtain ⟨name, h⟩ := tutte_routes
  exact ⟨fun _ _ _ _ _ C => tutte_pow_bound C,
    pow_attains tutteSym h tutte_regular.1 tutte_regular.2 n K (by simp) (by simp)⟩

end Tutte

section PlanePowers
open Configuration
variable {P L : Type} [Membership P L]

/-- The incidence graph of a point-line geometry with its antiflags as
demands, without multiplicities. -/
def planePorts (P L : Type) [Membership P L] : Ports (P ⊕ L) (Anti P L) (Flag P L) where
  s i := .inl i.1.1
  t i := .inr i.1.2
  l e := .inl e.1.1
  r e := .inr e.1.2

/-- A plane certificate is a rank-metric certificate of the incidence
graph. -/
def PlaneCert.rankCert {K U : Type} [Field K] [AddCommGroup U] [Module K U]
    (c : PlaneCert K P L U) : RankCert K (planePorts P L) U where
  Θ := c.Θ
  r := c.r
  pos := c.pos
  edge e := c.flag _ _ e.2
  dem d := c.anti _ _ d.2

variable [ProjectivePlane P L] [Finite P] [Finite L]

/-- Geodesic routing in a projective plane, as a routing of the incidence
graph. -/
theorem plane_routes {T S : Type} [Finite T] [Finite S]
    (hT : Nat.card T = ProjectivePlane.order P L + 1)
    (hS : Nat.card S = 3 * ProjectivePlane.order P L ^ 2) :
    ∃ name, Routes (bundle (planePorts P L) T S) name := by
  have τ (d : Anti P L) : Nonempty ({m : L // d.1.1 ∈ m} ≃ T) :=
    Finite.card_eq.mp ((card_through d.1.1).trans hT.symm)
  have φ (f : Flag P L) : Nonempty (Slot f ≃ S) := by
    refine Finite.card_eq.mp ?_
    rw [Nat.card_sum, Nat.card_sum, Nat.card_prod, card_missing, card_off,
      card_others_on _ _ f.2, card_others_through _ _ f.2, hS]
    ring
  exact ⟨slotName (fun d => (τ d).some) (fun f => (φ f).some),
    routes_of_field (K := ℚ) fun a ha i =>
      (planeRouting (fun d => (τ d).some) (fun f => (φ f).some) ℚ).sound a ha i⟩

/-- With the antiflags as demands in both directions, every vertex of the
incidence graph of a plane of order `q` is the source of `q²` demands and
the sink of `q²` demands. -/
theorem plane_regular :
    (∀ v, Nat.card {d // (sym (planePorts P L)).s d = v} = ProjectivePlane.order P L ^ 2) ∧
    ∀ v, Nat.card {d // (sym (planePorts P L)).t d = v} = ProjectivePlane.order P L ^ 2 := by
  constructor
  · rintro (p | l)
    · rw [← card_missing (L := L) p]
      refine (Nat.card_eq_of_bijective (fun l : {l : L // p ∉ l} =>
        (⟨.inl ⟨(p, l.1), l.2⟩, rfl⟩ : {d // (sym (planePorts P L)).s d = .inl p})) ⟨?_, ?_⟩).symm
      · intro l l' h
        have h' := congrArg (fun x => x.1) h
        simp only [Sum.inl.injEq, Subtype.mk.injEq, Prod.mk.injEq, true_and] at h'
        exact Subtype.ext h'
      · rintro ⟨⟨⟨p', l⟩, hpl⟩ | a, hd⟩
        · obtain rfl : p' = p := Sum.inl.inj hd
          exact ⟨⟨l, hpl⟩, rfl⟩
        · exact (Sum.inr_ne_inl hd).elim
    · rw [← card_off (P := P) l]
      refine (Nat.card_eq_of_bijective (fun p : {p : P // p ∉ l} =>
        (⟨.inr ⟨(p.1, l), p.2⟩, rfl⟩ : {d // (sym (planePorts P L)).s d = .inr l})) ⟨?_, ?_⟩).symm
      · intro p p' h
        have h' := congrArg (fun x => x.1) h
        simp only [Sum.inr.injEq, Subtype.mk.injEq, Prod.mk.injEq, and_true] at h'
        exact Subtype.ext h'
      · rintro ⟨a | ⟨⟨p, l'⟩, hpl⟩, hd⟩
        · exact (Sum.inl_ne_inr hd).elim
        · obtain rfl : l' = l := Sum.inr.inj hd
          exact ⟨⟨p, hpl⟩, rfl⟩
  · rintro (p | l)
    · rw [← card_missing (L := L) p]
      refine (Nat.card_eq_of_bijective (fun l : {l : L // p ∉ l} =>
        (⟨.inr ⟨(p, l.1), l.2⟩, rfl⟩ : {d // (sym (planePorts P L)).t d = .inl p})) ⟨?_, ?_⟩).symm
      · intro l l' h
        have h' := congrArg (fun x => x.1) h
        simp only [Sum.inr.injEq, Subtype.mk.injEq, Prod.mk.injEq, true_and] at h'
        exact Subtype.ext h'
      · rintro ⟨a | ⟨⟨p', l⟩, hpl⟩, hd⟩
        · exact (Sum.inr_ne_inl hd).elim
        · obtain rfl : p' = p := Sum.inl.inj hd
          exact ⟨⟨l, hpl⟩, rfl⟩
    · rw [← card_off (P := P) l]
      refine (Nat.card_eq_of_bijective (fun p : {p : P // p ∉ l} =>
        (⟨.inl ⟨(p.1, l), p.2⟩, rfl⟩ : {d // (sym (planePorts P L)).t d = .inr l})) ⟨?_, ?_⟩).symm
      · intro p p' h
        have h' := congrArg (fun x => x.1) h
        simp only [Sum.inl.injEq, Subtype.mk.injEq, Prod.mk.injEq, and_true] at h'
        exact Subtype.ext h'
      · rintro ⟨⟨⟨p, l'⟩, hpl⟩ | a, hd⟩
        · obtain rfl : l' = l := Sum.inr.inj hd
          exact ⟨⟨p, hpl⟩, rfl⟩
        · exact (Sum.inl_ne_inr hd).elim

variable {K U : Type} [Field K] [AddCommGroup U] [Module K U] [Module.Finite K U]

/-- **Product bound for the powers of a projective plane.** In the
`(n + 1)`-fold Cartesian power of the incidence graph of a plane of order
`q`, with the product of the antiflag demands in both directions, a
certificate gives `6 q² · q^(2n) · B ≤ (q + 1) M`. -/
theorem PlaneCert.pow_bound (c : PlaneCert K P L U) {n B M : ℕ}
    {A : (Fin (n + 1) → P ⊕ L) → Type} [∀ v, AddCommGroup (A v)] [∀ v, Module K (A v)]
    (C : (boxPow (sym (planePorts P L)) n B M).LinearND A K) :
    6 * ProjectivePlane.order P L ^ 2 * (ProjectivePlane.order P L ^ 2) ^ n * B ≤
      (ProjectivePlane.order P L + 1) * M := by
  have := Fintype.ofFinite (P ⊕ L)
  have := Fintype.ofFinite (Anti P L)
  have := Fintype.ofFinite (Flag P L)
  have hf : Nonempty (Flag P L) := Finite.card_pos_iff.mp (by
    rw [card_flag]
    positivity)
  have : Nonempty (P ⊕ L) := hf.map fun f => .inl f.1.1
  have tight : finrank K U * (card (Anti P L ⊕ Anti P L) *
      card (Fin (ProjectivePlane.order P L + 1))) = c.r * (card (Flag P L) *
        card (Fin (3 * ProjectivePlane.order P L ^ 2) ⊕ Fin (3 * ProjectivePlane.order P L ^ 2))) := by
    rw [c.dim, card_sum, card_sum, card_fin, card_fin, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, card_anti, card_flag]
    ring
  have h := c.rankCert.sym.pow_bound tight plane_regular.1 C
  have e : 3 * ProjectivePlane.order P L ^ 2 + 3 * ProjectivePlane.order P L ^ 2 =
      6 * ProjectivePlane.order P L ^ 2 := by ring
  rwa [card_sum, card_fin, card_fin, e] at h

end PlanePowers

section PlaneOverFieldPowers
open Configuration
variable {F K : Type} [Field F] [Finite F] [Field K]

/-- **Exact linear capacity of every Cartesian power of every Desarguesian
plane.** Let `F` be a finite field of order `q` and `K` any field
containing it. In the `(n + 1)`-fold Cartesian power of the incidence
graph of the plane over `F`, let every vertex send to the `q^(2n+2)`
vertices at distance three in every coordinate. No linear code over `K`
beats `(q + 1) / (6 q^(2n+2))` symbols per slot, and coordinate-order
geodesic routing attains it. -/
theorem pg_pow_capacity (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K] (n : ℕ) :
    (∀ (B M : ℕ) (A : (Fin (n + 1) → PG F ⊕ PG F) → Type) [∀ v, AddCommGroup (A v)]
      [∀ v, Module K (A v)],
      (boxPow (sym (planePorts (PG F) (PG F))) n B M).LinearND A K →
        6 * Nat.card F ^ 2 * (Nat.card F ^ 2) ^ n * B ≤ (Nat.card F + 1) * M) ∧
    Nonempty ((boxPow (sym (planePorts (PG F) (PG F))) n ((Nat.card F + 1) ^ (n + 1))
        (6 * Nat.card F ^ 2 * (Nat.card F ^ 2 * (Nat.card F + 1)) ^ n)).LinearND
      (fun _ => (Fin (n + 1) → Anti (PG F) (PG F) ⊕ Anti (PG F) (PG F)) ×
        Fin ((Nat.card F + 1) ^ (n + 1)) → K) K) := by
  classical
  have hq := pg_order (F := F)
  refine ⟨fun B M A _ _ C => ?_, ?_⟩
  · have h := (pgCert F K).pow_bound C
    rwa [hq] at h
  · have := Fintype.ofFinite (Anti (PG F) (PG F))
    obtain ⟨name, h⟩ := plane_routes (P := PG F) (L := PG F) (T := Fin (Nat.card F + 1))
      (S := Fin (3 * Nat.card F ^ 2)) (by rw [Nat.card_fin, hq]) (by rw [Nat.card_fin, hq])
    have hr := plane_regular (P := PG F) (L := PG F)
    rw [hq] at hr
    exact pow_attains _ h.sym hr.1 hr.2 n K (by simp)
      (by rw [card_sum, card_fin, card_fin]; ring)

end PlaneOverFieldPowers

section Metric
variable {K : Type} [Field K]

/-- A *distance-tight* certificate for a graph with edges `l e — r e`:
vertex labels whose difference has rank at most `ρ` across every edge and
at least `ρ` times the distance `dist a b` between any two vertices. -/
structure MetricCert (K : Type) [Field K] {V E : Type} (l r : E → V) (dist : V → V → ℕ)
    (U : Type) [AddCommGroup U] [Module K U] where
  Θ : V → U →ₗ[K] U
  ρ : ℕ
  pos : 0 < ρ
  edge : ∀ e, finrank K (range (Θ (l e) - Θ (r e))) ≤ ρ
  far : ∀ a b, ρ * dist a b ≤ finrank K (range (Θ a - Θ b))

variable {n : ℕ} {V I E : Fin (n + 1) → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (E i)]
  {G : ∀ i, Ports (V i) (I i) (E i)} {S : Fin (n + 1) → Type} [∀ i, Fintype (S i)]
  {J : Type} [Fintype J] {s t : J → ∀ i, V i}
  {A : (∀ i, V i) → Type} [∀ v, AddCommGroup (A v)] [∀ v, Module K (A v)]

/-- **One coordinate of the distance bound.** Under a distance-tight
certificate of the `i`-th factor, the `i`-th coordinate distances of the
demands of any linear code on the product, for any demand pattern, sum to
at most the number of slots of the `i`-th coordinate. -/
theorem MetricCert.coord_bound (C : (boxPi G S s t).LinearND A K) (i : Fin (n + 1))
    {dist : V i → V i → ℕ} {U : Type} [AddCommGroup U] [Module K U] [Module.Finite K U]
    (c : MetricCert K (G i).l (G i).r dist U) :
    ∑ d, dist (s d i) (t d i) ≤
      (∏ k, card (V (i.succAbove k))) * card (S i) * card (E i) := by
  have h := rank_duality_pi C i c.Θ
  have lo : c.ρ * ∑ d, dist (s d i) (t d i) ≤
      ∑ d, finrank K (range (c.Θ (s d i) - c.Θ (t d i))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun d _ => c.far _ _
  have hi : ∑ e, finrank K (range (c.Θ ((G i).l e) - c.Θ ((G i).r e))) ≤ card (E i) * c.ρ := by
    refine (Finset.sum_le_sum fun e _ => c.edge e).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  refine Nat.le_of_mul_le_mul_left ?_ c.pos
  calc c.ρ * ∑ d, dist (s d i) (t d i)
      ≤ (∏ k, card (V (i.succAbove k))) * card (S i) *
          ∑ e, finrank K (range (c.Θ ((G i).l e) - c.Θ ((G i).r e))) := lo.trans h
    _ ≤ (∏ k, card (V (i.succAbove k))) * card (S i) * (card (E i) * c.ρ) :=
        Nat.mul_le_mul_left _ hi
    _ = c.ρ * ((∏ k, card (V (i.succAbove k))) * card (S i) * card (E i)) := by ring

/-- **Distance-sum bound on a Cartesian product, for every demand
pattern.** If every factor carries a distance-tight certificate, then for
any linear code on `G₀ □ ⋯ □ Gₙ`, whatever the sources and sinks are, the
product distances of the demands sum to at most the number of slots. -/
theorem box_distance_bound (C : (boxPi G S s t).LinearND A K)
    {dist : ∀ i, V i → V i → ℕ} {U : Fin (n + 1) → Type} [∀ i, AddCommGroup (U i)]
    [∀ i, Module K (U i)] [∀ i, Module.Finite K (U i)]
    (c : ∀ i, MetricCert K (G i).l (G i).r (dist i) (U i)) :
    ∑ d, ∑ i, dist i (s d i) (t d i) ≤ card (BoxSlot V E S) := by
  rw [Finset.sum_comm, card_sigma]
  refine Finset.sum_le_sum fun i _ => ((c i).coord_bound C i).trans (le_of_eq ?_)
  rw [card_prod, card_prod, card_pi]
  ring

end Metric

section MetricPower
variable {K : Type} [Field K] {V I E : Type} [Fintype V] [Fintype E]

/-- **Distance-sum bound on a Cartesian power, for every demand pattern.**
Let `G` carry a distance-tight certificate. On `G^{□ (n + 1)}` with `M`
slots on every edge, any linear code serves demands whose product
distances sum to at most the number `(n + 1) |E| |V|^n M` of slots. -/
theorem MetricCert.pow_distance_bound {G : Ports V I E} {dist : V → V → ℕ} {U : Type}
    [AddCommGroup U] [Module K U] [Module.Finite K U] (c : MetricCert K G.l G.r dist U)
    {n M : ℕ} {J : Type} [Fintype J] {s t : J → Fin (n + 1) → V}
    {A : (Fin (n + 1) → V) → Type} [∀ v, AddCommGroup (A v)] [∀ v, Module K (A v)]
    (C : (boxPi (fun _ : Fin (n + 1) => G) (fun _ => Fin M) s t).LinearND A K) :
    ∑ d, ∑ i, dist (s d i) (t d i) ≤ (n + 1) * card E * card V ^ n * M := by
  have h := box_distance_bound C (dist := fun _ => dist) fun _ => c
  refine h.trans (le_of_eq ?_)
  rw [card_sigma]
  simp only [card_prod, card_fun, card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

/-- The labels `0` and `1` on the ends of an edge are distance-tight. -/
def edgeMetric (K : Type) [Field K] :
    MetricCert K edgePorts.l edgePorts.r (fun a b : Bool => if a = b then 0 else 1) K where
  Θ := (edgeCert K).Θ
  ρ := 1
  pos := Nat.one_pos
  edge := (edgeCert K).edge
  far a b := by
    cases a <;> cases b
    · simp
    · exact le_trans (by simp) (LinearMap.finrank_range_of_inj ((edgeCert K).dem false)).ge
    · exact le_trans (by simp) (LinearMap.finrank_range_of_inj ((edgeCert K).dem true)).ge
    · simp

/-- **Hamming bound on the hypercube, for every demand pattern and every
field.** With `M` slots on every edge of `Q_{n+1}`, the Hamming distances
of the demands of any linear code sum to at most the number
`(n + 1) 2^n M` of slots. -/
theorem cube_distance_bound {n M : ℕ} {J : Type} [Fintype J] {s t : J → Fin (n + 1) → Bool}
    {A : (Fin (n + 1) → Bool) → Type} [∀ v, AddCommGroup (A v)] [∀ v, Module K (A v)]
    (C : (boxPi (fun _ : Fin (n + 1) => edgePorts) (fun _ => Fin M) s t).LinearND A K) :
    ∑ d, (Finset.univ.filter fun i => s d i ≠ t d i).card ≤ (n + 1) * 2 ^ n * M := by
  have h := (edgeMetric K).pow_distance_bound C
  have e : ∀ d, (Finset.univ.filter fun i => s d i ≠ t d i).card =
      ∑ i, if s d i = t d i then 0 else 1 := by
    intro d
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp_all
  rw [Finset.sum_congr rfl fun d _ => e d]
  simpa using h

end MetricPower

section MetricPlane
open Configuration
variable {P L : Type} [Membership P L] [ProjectivePlane P L]
  {K U : Type} [Field K] [AddCommGroup U] [Module K U] [Module.Finite K U]

/-- A plane certificate is distance-tight for the incidence graph. -/
def PlaneCert.metricCert (c : PlaneCert K P L U) :
    MetricCert K (planePorts P L).l (planePorts P L).r planeDist U where
  Θ := c.Θ
  ρ := c.r
  pos := c.pos
  edge e := c.flag _ _ e.2
  far := c.dist_le

/-- **No linear coding gain on any Cartesian power of a Desarguesian
plane, for any demands.** Let `F` be a finite field of order `q` and `K`
any field containing it. On the `(n + 1)`-fold Cartesian power of the
incidence graph of the plane over `F`, with `M` slots on every edge, any
linear code over `K` serves demands whose product distances sum to at
most the number of slots. -/
theorem pg_pow_distance_bound {F K : Type} [Field F] [Finite F] [Field K] [Algebra F K]
    {n M : ℕ} {J : Type} [Fintype J] {s t : J → Fin (n + 1) → PG F ⊕ PG F}
    {A : (Fin (n + 1) → PG F ⊕ PG F) → Type} [∀ v, AddCommGroup (A v)] [∀ v, Module K (A v)]
    (C : (boxPi (fun _ : Fin (n + 1) => planePorts (PG F) (PG F)) (fun _ => Fin M)
      s t).LinearND A K) :
    ∑ d, ∑ i, planeDist (s d i) (t d i) ≤
      (n + 1) * ((Nat.card F ^ 2 + Nat.card F + 1) * (Nat.card F + 1)) *
        (2 * (Nat.card F ^ 2 + Nat.card F + 1)) ^ n * M := by
  classical
  have := Fintype.ofFinite (PG F)
  have := Fintype.ofFinite (Flag (PG F) (PG F))
  have h := (pgCert F K).metricCert.pow_distance_bound C
  have hP : Fintype.card (PG F) = Nat.card F ^ 2 + Nat.card F + 1 := by
    rw [ProjectivePlane.card_points (PG F) (PG F), pg_order (F := F)]
  rwa [← Nat.card_eq_fintype_card (α := Flag (PG F) (PG F)), card_flag, pg_order (F := F),
    card_sum, hP, ← two_mul] at h

end MetricPlane

section MetricBoards
open Track85
variable {K : Type} [Field K]

/-- **From far pairs to all pairs.** Let a certificate be injective on the
demands, let these be the pairs at the largest distance `D`, and let the
dimension be `D` times the edge rank. If every pair that is not a demand
has a neighbour of its second vertex that is farther from the first, the
certificate is distance-tight: geodesics extend to demands, and ranks are
subadditive along them. -/
def RankCert.metric {V I E U : Type} [AddCommGroup U] [Module K U] [Module.Finite K U]
    {G : Ports V I E} (c : RankCert K G U) (D : ℕ) (hU : finrank K U = c.r * D)
    (dist : V → V → ℕ)
    (hfar : ∀ a b, D ≤ dist a b → dist a b = D ∧ ∃ d, G.s d = a ∧ G.t d = b)
    (hext : ∀ a b, dist a b < D → ∃ b',
      (∃ e, (G.l e = b ∧ G.r e = b') ∨ (G.l e = b' ∧ G.r e = b)) ∧ dist a b < dist a b') :
    MetricCert K G.l G.r dist U where
  Θ := c.Θ
  ρ := c.r
  pos := c.pos
  edge := c.edge
  far := by
    have key : ∀ m a b, D - dist a b ≤ m →
        c.r * dist a b ≤ finrank K (range (c.Θ a - c.Θ b)) := by
      intro m
      induction m with
      | zero =>
        intro a b h
        obtain ⟨hD, d, rfl, rfl⟩ := hfar a b (by omega)
        rw [LinearMap.finrank_range_of_inj (c.dem d), hU, hD]
      | succ m ih =>
        intro a b h
        by_cases hlt : dist a b < D
        · obtain ⟨b', ⟨e, he⟩, hb⟩ := hext a b hlt
          have h1 := ih a b' (by omega)
          have t := rank_triangle (c.Θ a) (c.Θ b) (c.Θ b')
          have h2 : finrank K (range (c.Θ b - c.Θ b')) ≤ c.r := by
            rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact c.edge e
            · rw [rank_symm]
              exact c.edge e
          have h3 : c.r * (dist a b + 1) ≤ c.r * dist a b' := Nat.mul_le_mul_left _ hb
          rw [Nat.mul_add, Nat.mul_one] at h3
          omega
        · exact ih a b (by omega)
    exact fun a b => key _ a b le_rfl

/-- Distance in the Heawood graph: the vertices `0, …, 6` are its points
and `7, …, 13` its lines. -/
def heawoodDist (a b : Fin 14) : ℕ :=
  if a = b then 0
  else if ∃ e, (heawoodSym.l e = a ∧ heawoodSym.r e = b) ∨
      (heawoodSym.l e = b ∧ heawoodSym.r e = a) then 1
  else if (a.val < 7 ↔ b.val < 7) then 2
  else 3

/-- The Heawood graph has a distance-tight certificate over every field. -/
theorem heawood_metric (K : Type) [Field K] :
    ∃ k, Nonempty (MetricCert K heawoodSym.l heawoodSym.r heawoodDist (Fin k → K)) := by
  obtain ⟨k, c, hk⟩ := heawood_cert K
  exact ⟨k, ⟨c.metric 3 (by rw [hk, mul_comm]) heawoodDist (by decide +kernel)
    (by decide +kernel)⟩⟩

/-- **No linear coding gain on any Cartesian power of the Heawood graph,
for any demands, over any field.** With `M` slots on every edge of
`Heawood^{□ (n + 1)}`, the product distances of the demands of any linear
code sum to at most the number `21 (n + 1) 14^n M` of slots. -/
theorem heawood_pow_distance_bound {n M : ℕ} {J : Type} [Fintype J]
    {s t : J → Fin (n + 1) → Fin 14} {A : (Fin (n + 1) → Fin 14) → Type}
    [∀ v, AddCommGroup (A v)] [∀ v, Module K (A v)]
    (C : (boxPi (fun _ : Fin (n + 1) => heawoodSym) (fun _ => Fin M) s t).LinearND A K) :
    ∑ d, ∑ i, heawoodDist (s d i) (t d i) ≤ (n + 1) * 21 * 14 ^ n * M := by
  obtain ⟨k, ⟨c⟩⟩ := heawood_metric K
  have h := c.pow_distance_bound C
  have hE : card Track92.heawood.Wire = 21 := (card_fin _).trans (by decide +kernel)
  rwa [hE, card_fin] at h

/-- The complete bipartite graph `K₂,₃` on five vertices, with its four
pairs at distance two as demands in both directions. -/
abbrev bicliqueSym : Ports (Fin 5) (Track92.biclique.Item ⊕ Track92.biclique.Item)
    Track92.biclique.Wire :=
  sym (finBoard Track92.biclique 5)

/-- Distance in `K₂,₃`. -/
def bicliqueDist (a b : Fin 5) : ℕ :=
  if a = b then 0
  else if ∃ e, (bicliqueSym.l e = a ∧ bicliqueSym.r e = b) ∨
      (bicliqueSym.l e = b ∧ bicliqueSym.r e = a) then 1
  else 2

/-- `K₂,₃` has a distance-tight certificate over every field. -/
def bicliqueMetric (K : Type) [Field K] :
    MetricCert K bicliqueSym.l bicliqueSym.r bicliqueDist (Fin k23.k → K) :=
  (k23.rankCert (K := K) (P := Track92.biclique) 5 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by change ((0 : ℤ) : K) = 0; simp) (by change ((1 : ℤ) : K) ≠ 0; simp)).sym.metric 2
    (by
      simp only [Module.finrank_fin_fun, RankCert.sym, Cert.rankCert]
      decide +kernel) bicliqueDist (by decide +kernel) (by decide +kernel)

/-- **No linear coding gain on any Cartesian power of `K₂,₃`, for any
demands, over any field.** With `M` slots on every edge of
`K₂,₃^{□ (n + 1)}`, the product distances of the demands of any linear
code sum to at most the number `6 (n + 1) 5^n M` of slots. -/
theorem biclique_pow_distance_bound {n M : ℕ} {J : Type} [Fintype J]
    {s t : J → Fin (n + 1) → Fin 5} {A : (Fin (n + 1) → Fin 5) → Type}
    [∀ v, AddCommGroup (A v)] [∀ v, Module K (A v)]
    (C : (boxPi (fun _ : Fin (n + 1) => bicliqueSym) (fun _ => Fin M) s t).LinearND A K) :
    ∑ d, ∑ i, bicliqueDist (s d i) (t d i) ≤ (n + 1) * 6 * 5 ^ n * M := by
  have h := (bicliqueMetric K).pow_distance_bound C
  have hE : card Track92.biclique.Wire = 6 := (card_fin _).trans (by decide +kernel)
  rwa [hE, card_fin] at h

end MetricBoards

section CCC
variable {n : ℕ}

/-- The vertices of the cube-connected cycles: the corner `i` of the cycle
that replaces the vertex `x` of the hypercube `Q_{n+1}`. -/
abbrev CccVertex (n : ℕ) : Type := (Fin (n + 1) → Bool) × Fin (n + 1)

/-- The slots of the cube-connected cycles: `S` slots on every cube edge
(a direction and the remaining bits) and `S'` slots on every cycle edge
(the corner it leaves). -/
abbrev CccSlot (n : ℕ) (S S' : Type) : Type :=
  ((Fin (n + 1) × (Fin n → Bool)) × S) ⊕ (CccVertex n × S')

/-- **The cube-connected cycles `CCC_{n+1}`**, with an arbitrary demand
pattern. The graph is cubic (degree three) for `n ≥ 2`; at `n = 0` the
cycle edge is a self-loop, and at `n = 1` the two cycle edges of a cycle
are parallel. The cube edge in direction `i` joins the
corners `i` of the two cycles; a cycle edge joins the corners `i` and
`i + 1` of one cycle. -/
def cccPorts (n : ℕ) (S S' : Type) {J : Type} (s t : J → CccVertex n) :
    Ports (CccVertex n) J (CccSlot n S S') where
  s := s
  t := t
  l := Sum.elim (fun e => (Fin.insertNth (α := fun _ => Bool) e.1.1 false e.1.2, e.1.1))
    fun e => e.1
  r := Sum.elim (fun e => (Fin.insertNth (α := fun _ => Bool) e.1.1 true e.1.2, e.1.1))
    fun e => (e.1.1, e.1.2 + 1)

/-- The labels `0` and `1` have difference of rank one exactly when they
differ. -/
theorem bit_rank (K : Type) [Field K] (a b : Bool) :
    finrank K (range ((edgeCert K).Θ a - (edgeCert K).Θ b)) = if a = b then 0 else 1 := by
  cases a <;> cases b
  · simp
  · exact le_antisymm ((Submodule.finrank_le _).trans (by simp)) ((edgeMetric K).far false true)
  · exact le_antisymm ((Submodule.finrank_le _).trans (by simp)) ((edgeMetric K).far true false)
  · simp

/-- Only the cube slots of direction `i` change bit `i`. -/
theorem ccc_cross {S S' J : Type} [Fintype S] [Fintype S'] (s t : J → CccVertex n)
    (i : Fin (n + 1)) :
    ∑ e, (if ((cccPorts n S S' s t).l e).1 i = ((cccPorts n S S' s t).r e).1 i then 0 else 1) ≤
      2 ^ n * card S := by
  have hw : ∀ e : CccSlot n S S',
      (if ((cccPorts n S S' s t).l e).1 i = ((cccPorts n S S' s t).r e).1 i then 0 else 1) ≤
        Sum.elim (fun e : (Fin (n + 1) × (Fin n → Bool)) × S => if e.1.1 = i then 1 else 0)
          (fun _ => 0) e := by
    rintro (⟨⟨j, y⟩, σ⟩ | e)
    · by_cases hj : j = i
      · refine le_trans (b := 1) ?_ (by simp [hj])
        split_ifs <;> omega
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq fun h : i = j => hj h.symm
        have h : ((cccPorts n S S' s t).l (.inl ((j, y), σ))).1 (j.succAbove k) =
            ((cccPorts n S S' s t).r (.inl ((j, y), σ))).1 (j.succAbove k) := by
          change Fin.insertNth (α := fun _ => Bool) j false y (j.succAbove k) =
            Fin.insertNth (α := fun _ => Bool) j true y (j.succAbove k)
          rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
        simp [h]
    · simp [cccPorts]
  refine (Finset.sum_le_sum fun e _ => hw e).trans (le_of_eq ?_)
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- Coordinatewise bounds add up to a bound on Hamming distances. -/
theorem hamming_sum {J : Type} [Fintype J] {s t : J → CccVertex n} {c : ℕ}
    (h : ∀ i, ∑ d, (if (s d).1 i = (t d).1 i then 0 else 1) ≤ c) :
    ∑ d, (Finset.univ.filter fun i => (s d).1 i ≠ (t d).1 i).card ≤ (n + 1) * c := by
  have e : ∀ d, (Finset.univ.filter fun i => (s d).1 i ≠ (t d).1 i).card =
      ∑ i, if (s d).1 i = (t d).1 i then 0 else 1 := by
    intro d
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp_all
  rw [Finset.sum_congr rfl fun d _ => e d, Finset.sum_comm]
  refine (Finset.sum_le_sum fun i _ => h i).trans (le_of_eq ?_)
  simp

/-- **Rank duality on the cube-connected cycles.** Pull the hypercube
labels back along the projection onto the cube. For every demand pattern
and every field, the Hamming distances between the cube coordinates of the
demands of a linear code sum to at most the number `(n + 1) 2^n |S|` of
cube slots. -/
theorem ccc_distance_bound {K : Type} [Field K] {S S' J : Type} [Fintype S] [Fintype S']
    [Fintype J] {s t : J → CccVertex n} {A : CccVertex n → Type} [∀ v, AddCommGroup (A v)]
    [∀ v, Module K (A v)] (C : (cccPorts n S S' s t).LinearND A K) :
    ∑ d, (Finset.univ.filter fun i => (s d).1 i ≠ (t d).1 i).card ≤
      (n + 1) * 2 ^ n * card S := by
  have hi : ∀ i, ∑ d, (if (s d).1 i = (t d).1 i then 0 else 1) ≤ 2 ^ n * card S := by
    intro i
    have h := rank_duality C fun v => (edgeCert K).Θ (v.1 i)
    simp only [bit_rank] at h
    exact h.trans (ccc_cross s t i)
  rw [mul_assoc]
  exact hamming_sum hi

/-- **The same bound is a cut bound.** On the cube-connected cycles the
rank-duality bound is the sum of the `n + 1` coordinate cuts, so it holds
for every code over every finite alphabet, linear or not. -/
theorem ccc_cut_bound {Q S S' J : Type} [Fintype Q] [Fintype S] [Fintype S'] [Fintype J]
    {s t : J → CccVertex n} {A : CccVertex n → Type}
    (C : (cccPorts n S S' s t).Relation A Q) (hq : 1 < card Q) :
    ∑ d, (Finset.univ.filter fun i => (s d).1 i ≠ (t d).1 i).card ≤
      (n + 1) * 2 ^ n * card S := by
  have hi : ∀ i, ∑ d, (if (s d).1 i = (t d).1 i then 0 else 1) ≤ 2 ^ n * card S := by
    intro i
    have h := C.hybrid_cut hq fun v => v.1 i
    rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter, Finset.card_filter] at h
    refine le_trans (le_of_eq ?_) (h.trans ((le_of_eq ?_).trans (ccc_cross (S := S) (S' := S') s t i)))
    · exact Finset.sum_congr rfl fun _ _ => (ite_not _ _ _).symm
    · exact Finset.sum_congr rfl fun _ _ => ite_not _ _ _
  rw [mul_assoc]
  exact hamming_sum hi

/-- The antipodal permutation on the cube-connected cycles: every corner
sends `T` symbols to the same corner of the antipodal cycle. -/
abbrev cccAnti (n : ℕ) (T S S' : Type) : Ports (CccVertex n) (CccVertex n × T) (CccSlot n S S') :=
  cccPorts n S S' (fun d => d.1) fun d => (fun k => !d.1.1 k, d.1.2)

/-- For the antipodal permutation the bound reads `2 (n + 1) |T| ≤ |S|`. -/
theorem ccc_anti_count {T : Type} [Fintype T] {c : ℕ}
    (h : ∑ d : CccVertex n × T, (Finset.univ.filter fun i => d.1.1 i ≠ !d.1.1 i).card ≤
      (n + 1) * 2 ^ n * c) : 2 * (n + 1) * card T ≤ c := by
  have e : ∀ d : CccVertex n × T,
      (Finset.univ.filter fun i => d.1.1 i ≠ !d.1.1 i).card = n + 1 := by
    intro d
    rw [Finset.card_filter]
    simp
  have e2 : (n + 1) * 2 ^ n * (2 * (n + 1) * card T) =
      ∑ d : CccVertex n × T, (Finset.univ.filter fun i => d.1.1 i ≠ !d.1.1 i).card := by
    rw [Finset.sum_congr rfl fun d _ => e d]
    simp only [Finset.sum_const, Finset.card_univ, card_prod, card_fun, card_fin, card_bool,
      smul_eq_mul]
    ring
  exact Nat.le_of_mul_le_mul_left (e2.le.trans h) (by positivity)

/-- The cube coordinates after the first `m` steps of cyclic bit-fixing
from corner `j`: the bits `j, j + 1, …, j + m - 1` are flipped. -/
def cccFlip (x : Fin (n + 1) → Bool) (j : Fin (n + 1)) (m : ℕ) : Fin (n + 1) → Bool :=
  fun k => if (k - j).val < m then !x k else x k

theorem cccFlip_flip (x : Fin (n + 1) → Bool) (j : Fin (n + 1)) (m : ℕ) :
    cccFlip (cccFlip x j m) j m = x := by
  funext k
  unfold cccFlip
  split_ifs <;> simp

theorem fin_succ (m : Fin (n + 1)) : m + 1 = Fin.ofNat (n + 1) (m.val + 1) := by
  apply Fin.ext
  rw [Fin.val_add]
  change (m.val + 1 % (n + 1)) % (n + 1) = (m.val + 1) % (n + 1)
  rw [Nat.add_mod_mod]

/-- Cyclic bit-fixing: the slot `(m, b)` of the cube edge in direction `i`
carries, from its end with bit `b`, the demand that started `m` corners
earlier; the slot `m` of a cycle edge carries the demand that started `m`
corners earlier and has just fixed its bit. -/
def cccName : CccSlot n (Fin (n + 1) × Bool) (Fin (n + 1) × Bool) → CccVertex n × Unit :=
  Sum.elim
    (fun e => ((cccFlip (Fin.insertNth (α := fun _ => Bool) e.1.1 e.2.2 e.1.2) (e.1.1 - e.2.1)
      e.2.1.val, e.1.1 - e.2.1), ()))
    (fun e => ((cccFlip e.1.1 (e.1.2 - e.2.1) (e.2.1.val + 1), e.1.2 - e.2.1), ()))

/-- **Cyclic bit-fixing routes the antipodal permutation** with one symbol
per demand and `2 (n + 1)` slots per edge. -/
theorem ccc_routes :
    Routes (cccAnti n Unit (Fin (n + 1) × Bool) (Fin (n + 1) × Bool)) cccName := by
  intro a ha
  rintro ⟨⟨x, j⟩, ⟨⟩⟩
  have step : ∀ mf : Fin (n + 1), a (cccFlip x j mf.val, j + mf) ((x, j), ()) =
      a (cccFlip x j (mf.val + 1), j + mf + 1) ((x, j), ()) := by
    intro mf
    obtain ⟨i, hi⟩ : ∃ i, i = j + mf := ⟨_, rfl⟩
    have hij : i - mf = j := by rw [hi, add_sub_cancel_right]
    have hzi : cccFlip x j mf.val i = x i := by
      simp [cccFlip, hi]
    have e0 : Function.update (cccFlip x j mf.val) i (x i) = cccFlip x j mf.val := by
      rw [← hzi, Function.update_eq_self]
    have e1 : cccFlip x j (mf.val + 1) = Function.update (cccFlip x j mf.val) i (!x i) := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp [cccFlip, hi]
      · have hne : (k - j).val ≠ mf.val := fun h => hk (by
          rw [hi, ← sub_add_cancel k j, Fin.ext h]
          exact add_comm _ _)
        have hlt : (k - j).val < mf.val + 1 ↔ (k - j).val < mf.val := by omega
        simp [Function.update_of_ne hk, cccFlip, hlt]
    have h1 : a (Function.update (cccFlip x j mf.val) i false, i)
          ((cccFlip (Function.update (cccFlip x j mf.val) i (x i)) j mf.val, j), ()) =
        a (Function.update (cccFlip x j mf.val) i true, i)
          ((cccFlip (Function.update (cccFlip x j mf.val) i (x i)) j mf.val, j), ()) := by
      have h := ha (.inl ((i, Fin.removeNth i (cccFlip x j mf.val)), (mf, x i)))
      simp only [cccPorts, cccName, Sum.elim_inl, Fin.insertNth_removeNth, hij] at h
      exact h
    have h2 : a (cccFlip x j (mf.val + 1), i)
          ((cccFlip (cccFlip x j (mf.val + 1)) j (mf.val + 1), j), ()) =
        a (cccFlip x j (mf.val + 1), i + 1)
          ((cccFlip (cccFlip x j (mf.val + 1)) j (mf.val + 1), j), ()) := by
      have h := ha (.inr ((cccFlip x j (mf.val + 1), i), (mf, false)))
      simp only [cccPorts, cccName, Sum.elim_inr, hij] at h
      exact h
    rw [e0, cccFlip_flip] at h1
    rw [cccFlip_flip] at h2
    have hc : a (cccFlip x j mf.val, i) ((x, j), ()) =
        a (cccFlip x j (mf.val + 1), i) ((x, j), ()) := by
      rw [e1]
      cases hb : x i
      · rw [hb] at e0
        rw [e0] at h1
        exact h1
      · rw [hb] at e0
        rw [e0] at h1
        exact h1.symm
    rw [← hi]
    exact hc.trans h2
  have all : ∀ m, m ≤ n + 1 →
      a (x, j) ((x, j), ()) = a (cccFlip x j m, j + Fin.ofNat (n + 1) m) ((x, j), ()) := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : cccFlip x j 0 = x := by
        funext k
        simp [cccFlip]
      have hz : Fin.ofNat (n + 1) 0 = 0 := rfl
      rw [h0, hz, add_zero]
    | succ m ih =>
      intro hm
      have hmf : Fin.ofNat (n + 1) m = ⟨m, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
      have h := ih (by omega)
      rw [hmf] at h
      have e : j + Fin.ofNat (n + 1) (m + 1) = j + (⟨m, by omega⟩ : Fin (n + 1)) + 1 := by
        rw [add_assoc]
        exact congrArg (j + ·) (fin_succ ⟨m, by omega⟩).symm
      rw [e]
      exact h.trans (step ⟨m, by omega⟩)
  have h := all (n + 1) le_rfl
  have hc : Fin.ofNat (n + 1) (n + 1) = 0 := Fin.ext (by simp)
  have h1 : cccFlip x j (n + 1) = fun k => !x k := by
    funext k
    have hk : (k - j).val < n + 1 := (k - j).isLt
    simp [cccFlip, hk]
  rw [hc, add_zero, h1] at h
  exact h

/-- **Exact linear capacity of the antipodal permutation on the
cube-connected cycles, every dimension, every field.** On `CCC_{n+1}`
(cubic for `n ≥ 2`; at `n = 0` the cycle edge is a self-loop and at
`n = 1` the cycle edges are parallel), let every corner send to the same corner of the antipodal
cycle. No linear code beats one symbol per `2 (n + 1)` slots of a cube
edge, and cyclic bit-fixing attains it with `2 (n + 1)` slots on every
edge. -/
theorem ccc_capacity (K : Type) [Field K] (n : ℕ) :
    (∀ (T S S' : Type) [Fintype T] [Fintype S] [Fintype S'] (A : CccVertex n → Type)
      [∀ v, AddCommGroup (A v)] [∀ v, Module K (A v)],
      (cccAnti n T S S').LinearND A K → 2 * (n + 1) * card T ≤ card S) ∧
    Nonempty ((cccAnti n Unit (Fin (n + 1) × Bool) (Fin (n + 1) × Bool)).LinearND
      (fun _ => CccVertex n × Unit → K) K) :=
  ⟨fun _ _ _ _ _ _ _ _ _ C => ccc_anti_count (ccc_distance_bound C), ⟨ccc_routes.code K⟩⟩

/-- **No coding gain of any kind on the cube-connected cycles.** The
bound of `ccc_capacity` holds for every code over every finite alphabet:
here rank duality proves nothing beyond the cut-set bound. -/
theorem ccc_cut_capacity {Q T S S' : Type} [Fintype Q] [Fintype T] [Fintype S] [Fintype S']
    {A : CccVertex n → Type} (C : (cccAnti n T S S').Relation A Q) (hq : 1 < card Q) :
    2 * (n + 1) * card T ≤ card S :=
  ccc_anti_count (ccc_cut_bound C hq)

end CCC

section Pullback
variable {V I E K U : Type} [Field K] [AddCommGroup U] [Module K U] [Module.Finite K U]
  {G : Ports V I E}

/-- **Pulling a certificate back along a graph map.** Let `π` map the
vertices of a network `G'` to those of `G` so that every demand of `G'`
lies over a demand of `G` and every edge of `G'` is either contracted or
lies over an edge of `G`. Then a certificate of `G` bounds every linear
code on `G'`, and only the edges that are not contracted are charged. -/
theorem RankCert.pull_bound {V' I' E' : Type} [Fintype I'] [Fintype E'] [DecidableEq V]
    {G' : Ports V' I' E'} (π : V' → V) (c : RankCert K G U)
    (hd : ∀ d', ∃ d, G.s d = π (G'.s d') ∧ G.t d = π (G'.t d'))
    (he : ∀ e', π (G'.l e') = π (G'.r e') ∨ ∃ e, (G.l e = π (G'.l e') ∧ G.r e = π (G'.r e')) ∨
      (G.l e = π (G'.r e') ∧ G.r e = π (G'.l e')))
    {T S : Type} [Fintype T] [Fintype S] {A : V' → Type} [∀ v, AddCommGroup (A v)]
    [∀ v, Module K (A v)] (C : (bundle G' T S).LinearND A K) :
    finrank K U * (card I' * card T) ≤
      c.r * (card {e' // π (G'.l e') ≠ π (G'.r e')} * card S) := by
  have h := rank_duality C fun v => c.Θ (π v)
  have lo : ∑ d : I' × T, finrank K (range (c.Θ (π (G'.s d.1)) - c.Θ (π (G'.t d.1)))) =
      finrank K U * (card I' * card T) := by
    have e : ∀ d : I' × T,
        finrank K (range (c.Θ (π (G'.s d.1)) - c.Θ (π (G'.t d.1)))) = finrank K U := by
      intro d
      obtain ⟨d0, hs, ht⟩ := hd d.1
      rw [← hs, ← ht]
      exact LinearMap.finrank_range_of_inj (c.dem d0)
    rw [Finset.sum_congr rfl fun d _ => e d, Finset.sum_const, Finset.card_univ, card_prod,
      smul_eq_mul, mul_comm]
  have hi : ∑ e : E' × S, finrank K (range (c.Θ (π (G'.l e.1)) - c.Θ (π (G'.r e.1)))) ≤
      ∑ e : E' × S, c.r * (if π (G'.l e.1) ≠ π (G'.r e.1) then 1 else 0) := by
    refine Finset.sum_le_sum fun e _ => ?_
    by_cases hq : π (G'.l e.1) = π (G'.r e.1)
    · rw [hq, sub_self, range_zero, finrank_bot]
      exact Nat.zero_le _
    · have hr : (if π (G'.l e.1) ≠ π (G'.r e.1) then 1 else 0) = 1 := by simp [hq]
      rw [hr, mul_one]
      obtain ⟨e0, h0 | h0⟩ := (he e.1).resolve_left hq
      · rw [← h0.1, ← h0.2]
        exact c.edge e0
      · rw [← h0.1, ← h0.2, rank_symm]
        exact c.edge e0
  have cnt : ∑ e : E' × S, c.r * (if π (G'.l e.1) ≠ π (G'.r e.1) then 1 else 0) =
      c.r * (card {e' // π (G'.l e') ≠ π (G'.r e')} * card S) := by
    rw [← Finset.mul_sum, Fintype.sum_prod_type, Fintype.card_subtype, Finset.card_filter,
      Finset.sum_mul]
    refine congrArg _ (Finset.sum_congr rfl fun e' _ => ?_)
    change ∑ _y : S, (if π (G'.l e') ≠ π (G'.r e') then 1 else 0) = _
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  calc finrank K U * (card I' * card T)
      = ∑ d : I' × T, finrank K (range (c.Θ (π (G'.s d.1)) - c.Θ (π (G'.t d.1)))) := lo.symm
    _ ≤ ∑ e : E' × S, finrank K (range (c.Θ (π (G'.l e.1)) - c.Θ (π (G'.r e.1)))) := h
    _ ≤ ∑ e : E' × S, c.r * (if π (G'.l e.1) ≠ π (G'.r e.1) then 1 else 0) := hi
    _ = c.r * (card {e' // π (G'.l e') ≠ π (G'.r e')} * card S) := cnt

end Pullback

section TruncatedHeawood
open Track85
variable {K : Type} [Field K]

/-- **The cycle-split Heawood graph**, better known as the truncated
Heawood graph, a cubic graph on 42 vertices: the
vertex `u` of the Heawood graph becomes the triangle `3u, 3u + 1, 3u + 2`,
and the edge of colour `c` between `u` and `w`, in a proper colouring of
the edges with three colours, joins `3u + c` and `3w + c`. The first 21
edges are these, the other 42 are the sides of the triangles. Every corner
sends to the corner of its colour at each of the four vertices at distance
three: 168 demands. -/
def truncHeawood : Board where
  edges := [(0,24),(1,31),(2,38),(3,21),(5,32),(4,34),(7,28),(6,30),(8,41),(10,22),(11,26),(9,27),(13,25),(14,35),(12,39),(17,23),(15,36),(16,40),(20,29),(18,33),(19,37),(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(6,7),(7,8),(8,6),(9,10),(10,11),(11,9),(12,13),(13,14),(14,12),(15,16),(16,17),(17,15),(18,19),(19,20),(20,18),(21,22),(22,23),(23,21),(24,25),(25,26),(26,24),(27,28),(28,29),(29,27),(30,31),(31,32),(32,30),(33,34),(34,35),(35,33),(36,37),(37,38),(38,36),(39,40),(40,41),(41,39)]
  pairs := [(0,21),(1,22),(2,23),(21,0),(22,1),(23,2),(0,27),(1,28),(2,29),(27,0),(28,1),(29,2),(0,33),(1,34),(2,35),(33,0),(34,1),(35,2),(0,39),(1,40),(2,41),(39,0),(40,1),(41,2),(3,24),(4,25),(5,26),(24,3),(25,4),(26,5),(3,27),(4,28),(5,29),(27,3),(28,4),(29,5),(3,36),(4,37),(5,38),(36,3),(37,4),(38,5),(3,39),(4,40),(5,41),(39,3),(40,4),(41,5),(6,21),(7,22),(8,23),(21,6),(22,7),(23,8),(6,24),(7,25),(8,26),(24,6),(25,7),(26,8),(6,33),(7,34),(8,35),(33,6),(34,7),(35,8),(6,36),(7,37),(8,38),(36,6),(37,7),(38,8),(9,30),(10,31),(11,32),(30,9),(31,10),(32,11),(9,33),(10,34),(11,35),(33,9),(34,10),(35,11),(9,36),(10,37),(11,38),(36,9),(37,10),(38,11),(9,39),(10,40),(11,41),(39,9),(40,10),(41,11),(12,21),(13,22),(14,23),(21,12),(22,13),(23,14),(12,27),(13,28),(14,29),(27,12),(28,13),(29,14),(12,30),(13,31),(14,32),(30,12),(31,13),(32,14),(12,36),(13,37),(14,38),(36,12),(37,13),(38,14),(15,24),(16,25),(17,26),(24,15),(25,16),(26,17),(15,27),(16,28),(17,29),(27,15),(28,16),(29,17),(15,30),(16,31),(17,32),(30,15),(31,16),(32,17),(15,33),(16,34),(17,35),(33,15),(34,16),(35,17),(18,21),(19,22),(20,23),(21,18),(22,19),(23,20),(18,24),(19,25),(20,26),(24,18),(25,19),(26,20),(18,30),(19,31),(20,32),(30,18),(31,19),(32,20),(18,39),(19,40),(20,41),(39,18),(40,19),(41,20)]

/-- Slot names of the geodesic routing in the cycle-split Heawood graph. -/
def thNames : List (List Arc) :=
  [[(0,0),(4,0),(6,0),(9,0),(12,0),(17,0),(18,0),(21,0),(26,0),(27,0),(54,0),(57,0),(74,0),(76,0),(86,0),(89,0),(109,0),(112,0),(115,0),(119,0),(120,0),(123,0),(151,0),(153,0)],[(1,0),(3,0),(7,0),(10,0),(13,0),(16,0),(19,0),(23,0),(26,0),(27,0),(38,0),(41,0),(54,0),(57,0),(66,0),(71,0),(74,0),(76,0),(109,0),(112,0),(132,0),(136,0),(157,0),(160,0)],[(2,0),(5,0),(8,0),(11,0),(14,0),(15,0),(20,0),(22,0),(38,0),(41,0),(66,0),(71,0),(86,0),(89,0),(115,0),(119,0),(120,0),(123,0),(132,0),(136,0),(151,0),(153,0),(157,0),(160,0)],[(1,0),(3,0),(24,0),(29,0),(30,0),(33,0),(36,0),(39,0),(42,0),(46,0),(48,0),(51,0),(73,0),(77,0),(79,0),(82,0),(98,0),(99,0),(134,0),(137,0),(140,0),(142,0),(144,0),(147,0)],[(1,0),(3,0),(13,0),(16,0),(26,0),(27,0),(32,0),(34,0),(38,0),(41,0),(44,0),(47,0),(48,0),(51,0),(60,0),(64,0),(73,0),(77,0),(110,0),(113,0),(134,0),(137,0),(156,0),(161,0)],[(13,0),(16,0),(25,0),(28,0),(31,0),(35,0),(37,0),(40,0),(43,0),(45,0),(60,0),(64,0),(79,0),(82,0),(98,0),(99,0),(110,0),(113,0),(140,0),(142,0),(144,0),(147,0),(156,0),(161,0)],[(7,0),(10,0),(32,0),(34,0),(49,0),(52,0),(55,0),(59,0),(61,0),(63,0),(67,0),(70,0),(72,0),(75,0),(90,0),(95,0),(102,0),(106,0),(127,0),(130,0),(158,0),(159,0),(164,0),(167,0)],[(7,0),(10,0),(19,0),(23,0),(32,0),(34,0),(44,0),(47,0),(48,0),(51,0),(54,0),(57,0),(60,0),(64,0),(66,0),(71,0),(72,0),(75,0),(108,0),(111,0),(133,0),(135,0),(158,0),(159,0)],[(19,0),(23,0),(44,0),(47,0),(50,0),(53,0),(56,0),(58,0),(62,0),(65,0),(68,0),(69,0),(90,0),(95,0),(102,0),(106,0),(108,0),(111,0),(127,0),(130,0),(133,0),(135,0),(164,0),(167,0)],[(0,0),(4,0),(24,0),(29,0),(30,0),(33,0),(49,0),(52,0),(73,0),(77,0),(79,0),(82,0),(85,0),(87,0),(91,0),(94,0),(97,0),(100,0),(122,0),(125,0),(128,0),(129,0),(146,0),(148,0)],[(0,0),(4,0),(6,0),(9,0),(24,0),(29,0),(55,0),(59,0),(74,0),(76,0),(80,0),(83,0),(86,0),(89,0),(92,0),(93,0),(97,0),(100,0),(103,0),(105,0),(122,0),(125,0),(152,0),(155,0)],[(6,0),(9,0),(30,0),(33,0),(49,0),(52,0),(55,0),(59,0),(72,0),(75,0),(78,0),(81,0),(84,0),(88,0),(90,0),(95,0),(103,0),(105,0),(128,0),(129,0),(146,0),(148,0),(152,0),(155,0)],[(12,0),(17,0),(18,0),(21,0),(25,0),(28,0),(56,0),(58,0),(80,0),(83,0),(92,0),(93,0),(97,0),(100,0),(103,0),(105,0),(109,0),(112,0),(115,0),(119,0),(121,0),(124,0),(150,0),(154,0)],[(12,0),(17,0),(25,0),(28,0),(43,0),(45,0),(62,0),(65,0),(80,0),(83,0),(98,0),(99,0),(104,0),(107,0),(110,0),(113,0),(116,0),(118,0),(139,0),(143,0),(150,0),(154,0),(162,0),(165,0)],[(18,0),(21,0),(43,0),(45,0),(56,0),(58,0),(62,0),(65,0),(92,0),(93,0),(96,0),(101,0),(102,0),(106,0),(108,0),(111,0),(114,0),(117,0),(121,0),(124,0),(139,0),(143,0),(162,0),(165,0)],[(2,0),(5,0),(36,0),(39,0),(42,0),(46,0),(50,0),(53,0),(85,0),(87,0),(91,0),(94,0),(96,0),(101,0),(122,0),(125,0),(128,0),(129,0),(134,0),(137,0),(140,0),(142,0),(145,0),(149,0)],[(2,0),(5,0),(20,0),(22,0),(36,0),(39,0),(68,0),(69,0),(85,0),(87,0),(114,0),(117,0),(120,0),(123,0),(126,0),(131,0),(132,0),(136,0),(138,0),(141,0),(145,0),(149,0),(163,0),(166,0)],[(20,0),(22,0),(42,0),(46,0),(50,0),(53,0),(68,0),(69,0),(91,0),(94,0),(96,0),(101,0),(114,0),(117,0),(121,0),(124,0),(127,0),(130,0),(133,0),(135,0),(139,0),(143,0),(163,0),(166,0)],[(8,0),(11,0),(31,0),(35,0),(61,0),(63,0),(67,0),(70,0),(78,0),(81,0),(84,0),(88,0),(104,0),(107,0),(126,0),(131,0),(146,0),(148,0),(152,0),(155,0),(158,0),(159,0),(164,0),(167,0)],[(14,0),(15,0),(31,0),(35,0),(37,0),(40,0),(61,0),(63,0),(78,0),(81,0),(104,0),(107,0),(116,0),(118,0),(138,0),(141,0),(144,0),(147,0),(150,0),(154,0),(156,0),(161,0),(162,0),(165,0)],[(8,0),(11,0),(14,0),(15,0),(37,0),(40,0),(67,0),(70,0),(84,0),(88,0),(116,0),(118,0),(126,0),(131,0),(138,0),(141,0),(145,0),(149,0),(151,0),(153,0),(157,0),(160,0),(163,0),(166,0)],[(3,0),(4,0),(26,0),(27,0),(54,0),(57,0),(74,0),(76,0),(109,0),(112,0)],[(22,0),(23,0),(38,0),(41,0),(66,0),(71,0),(132,0),(136,0),(157,0),(160,0)],[(15,0),(17,0),(86,0),(89,0),(115,0),(119,0),(120,0),(123,0),(151,0),(153,0)],[(45,0),(46,0),(79,0),(82,0),(98,0),(99,0),(140,0),(142,0),(144,0),(147,0)],[(13,0),(16,0),(34,0),(35,0),(60,0),(64,0),(110,0),(113,0),(156,0),(161,0)],[(1,0),(3,0),(27,0),(29,0),(48,0),(51,0),(73,0),(77,0),(134,0),(137,0)],[(7,0),(10,0),(32,0),(34,0),(63,0),(64,0),(72,0),(75,0),(158,0),(159,0)],[(58,0),(59,0),(90,0),(95,0),(102,0),(106,0),(127,0),(130,0),(164,0),(167,0)],[(19,0),(23,0),(44,0),(47,0),(69,0),(71,0),(108,0),(111,0),(133,0),(135,0)],[(30,0),(33,0),(49,0),(52,0),(87,0),(88,0),(128,0),(129,0),(146,0),(148,0)],[(0,0),(4,0),(24,0),(29,0),(76,0),(77,0),(97,0),(100,0),(122,0),(125,0)],[(6,0),(9,0),(55,0),(59,0),(93,0),(95,0),(103,0),(105,0),(152,0),(155,0)],[(18,0),(21,0),(56,0),(58,0),(92,0),(93,0),(105,0),(106,0),(121,0),(124,0)],[(12,0),(17,0),(25,0),(28,0),(80,0),(83,0),(118,0),(119,0),(150,0),(154,0)],[(43,0),(45,0),(62,0),(65,0),(99,0),(101,0),(139,0),(143,0),(162,0),(165,0)],[(20,0),(22,0),(68,0),(69,0),(114,0),(117,0),(135,0),(136,0),(163,0),(166,0)],[(42,0),(46,0),(50,0),(53,0),(91,0),(94,0),(96,0),(101,0),(142,0),(143,0)],[(2,0),(5,0),(36,0),(39,0),(85,0),(87,0),(129,0),(131,0),(145,0),(149,0)],[(14,0),(15,0),(37,0),(40,0),(116,0),(118,0),(138,0),(141,0),(153,0),(154,0)],[(8,0),(11,0),(67,0),(70,0),(84,0),(88,0),(126,0),(131,0),(148,0),(149,0)],[(31,0),(35,0),(61,0),(63,0),(78,0),(81,0),(104,0),(107,0),(159,0),(161,0)],[(0,0),(1,0),(24,0),(29,0),(30,0),(33,0),(73,0),(77,0),(79,0),(82,0)],[(85,0),(87,0),(91,0),(94,0),(122,0),(125,0),(128,0),(129,0),(145,0),(146,0)],[(36,0),(39,0),(42,0),(46,0),(96,0),(98,0),(134,0),(137,0),(140,0),(142,0)],[(12,0),(17,0),(18,0),(21,0),(109,0),(112,0),(115,0),(119,0),(150,0),(151,0)],[(55,0),(56,0),(80,0),(83,0),(92,0),(93,0),(97,0),(100,0),(103,0),(105,0)],[(0,0),(4,0),(6,0),(9,0),(24,0),(26,0),(74,0),(76,0),(86,0),(89,0)],[(49,0),(52,0),(55,0),(59,0),(72,0),(75,0),(90,0),(95,0),(102,0),(103,0)],[(31,0),(32,0),(61,0),(63,0),(67,0),(70,0),(158,0),(159,0),(164,0),(167,0)],[(78,0),(81,0),(84,0),(88,0),(126,0),(128,0),(146,0),(148,0),(152,0),(155,0)],[(7,0),(10,0),(19,0),(23,0),(54,0),(57,0),(66,0),(71,0),(132,0),(133,0)],[(1,0),(3,0),(13,0),(16,0),(26,0),(27,0),(38,0),(41,0),(73,0),(74,0)],[(32,0),(34,0),(44,0),(47,0),(48,0),(51,0),(60,0),(64,0),(156,0),(158,0)],[(31,0),(35,0),(37,0),(40,0),(60,0),(61,0),(144,0),(147,0),(156,0),(161,0)],[(25,0),(28,0),(43,0),(45,0),(98,0),(99,0),(110,0),(113,0),(139,0),(140,0)],[(12,0),(14,0),(104,0),(107,0),(116,0),(118,0),(150,0),(154,0),(162,0),(165,0)],[(84,0),(85,0),(126,0),(131,0),(138,0),(141,0),(145,0),(149,0),(163,0),(166,0)],[(8,0),(11,0),(14,0),(15,0),(115,0),(116,0),(151,0),(153,0),(157,0),(160,0)],[(2,0),(5,0),(20,0),(22,0),(66,0),(68,0),(120,0),(123,0),(132,0),(136,0)],[(42,0),(43,0),(96,0),(101,0),(114,0),(117,0),(121,0),(124,0),(139,0),(143,0)],[(19,0),(20,0),(50,0),(53,0),(68,0),(69,0),(127,0),(130,0),(133,0),(135,0)],[(56,0),(58,0),(62,0),(65,0),(90,0),(92,0),(102,0),(106,0),(108,0),(111,0)]]

/-- Paths of the geodesic routing in the cycle-split Heawood graph. -/
def thPaths : List (List (List Hop)) :=
  [[[(0,0,24),(47,0,26),(10,0,11),(31,0,10),(9,0,22),(42,0,21)]],[[(1,0,31),(52,0,32),(4,0,5),(26,0,3),(3,0,21),(42,1,22)]],[[(2,0,38),(59,0,36),(16,0,15),(38,0,17),(15,0,23)]],[[(3,1,3),(26,1,5),(4,1,32),(52,1,31),(1,1,1),(21,0,0)]],[[(9,1,10),(31,1,11),(10,1,26),(47,1,24),(0,1,0),(21,1,1)]],[[(15,1,17),(38,1,15),(16,1,36),(59,1,38),(2,1,2)]],[[(0,2,24),(47,2,26),(10,2,11),(32,0,9),(11,0,27)]],[[(1,2,31),(51,0,30),(7,0,6),(27,0,7),(6,0,28)]],[[(2,2,38),(58,0,37),(20,0,19),(40,0,20),(18,0,29)]],[[(11,1,9),(32,1,11),(10,3,26),(47,3,24),(0,3,0)]],[[(6,1,7),(27,1,6),(7,1,30),(51,1,31),(1,3,1)]],[[(18,1,20),(40,1,19),(20,1,37),(58,1,38),(2,3,2)]],[[(0,4,24),(45,0,25),(12,0,13),(34,0,14),(13,0,35),(56,0,33)]],[[(1,4,31),(52,2,32),(4,2,5),(25,0,4),(5,0,34)]],[[(2,4,38),(58,2,37),(20,2,19),(39,0,18),(19,0,33),(56,1,35)]],[[(19,1,18),(39,1,19),(20,3,37),(58,3,38),(2,5,2),(23,0,0)]],[[(5,1,4),(25,1,5),(4,3,32),(52,3,31),(1,5,1)]],[[(13,1,14),(34,1,13),(12,1,25),(45,1,24),(0,5,0),(23,1,2)]],[[(0,6,24),(45,2,25),(12,2,13),(33,0,12),(14,0,39)]],[[(1,6,31),(51,2,30),(7,2,6),(29,0,8),(8,0,41),(61,0,40)]],[[(2,6,38),(59,2,36),(16,2,15),(36,0,16),(17,0,40),(61,1,41)]],[[(14,1,12),(33,1,13),(12,3,25),(45,3,24),(0,7,0)]],[[(17,1,16),(36,1,15),(16,3,36),(59,3,38),(2,7,2),(22,0,1)]],[[(8,1,8),(29,1,6),(7,3,30),(51,3,31),(1,7,1),(22,1,2)]],[[(3,2,21),(42,2,22),(9,2,10),(31,2,11),(10,4,26),(47,4,24)]],[[(5,2,34),(55,0,35),(13,2,14),(34,2,13),(12,4,25)]],[[(4,4,32),(52,4,31),(1,8,1),(21,2,0),(0,8,24),(47,5,26)]],[[(0,9,0),(21,3,1),(1,9,31),(52,5,32),(4,5,5),(26,2,3)]],[[(12,5,13),(34,3,14),(13,3,35),(55,1,34),(5,3,4)]],[[(10,5,11),(31,3,10),(9,3,22),(42,3,21),(3,3,3),(26,3,5)]],[[(3,4,21),(42,4,22),(9,4,10),(30,0,9),(11,2,27)]],[[(5,4,34),(54,0,33),(19,2,18),(41,0,20),(18,2,29),(49,0,28)]],[[(4,6,32),(53,0,30),(7,4,6),(27,2,7),(6,2,28),(49,1,29)]],[[(11,3,9),(30,1,10),(9,5,22),(42,5,21),(3,5,3)]],[[(6,3,7),(27,3,6),(7,5,30),(53,1,32),(4,7,5),(25,2,4)]],[[(18,3,20),(41,1,18),(19,3,33),(54,1,34),(5,5,4),(25,3,5)]],[[(3,6,21),(44,0,23),(15,2,17),(38,2,15),(16,4,36)]],[[(5,6,34),(54,2,33),(19,4,18),(39,2,19),(20,4,37)]],[[(4,8,32),(52,6,31),(1,10,1),(22,2,2),(2,8,38)]],[[(16,5,15),(38,3,17),(15,3,23),(44,1,21),(3,7,3)]],[[(20,5,19),(39,3,18),(19,5,33),(54,3,34),(5,7,4)]],[[(2,9,2),(22,3,1),(1,11,31),(52,7,32),(4,9,5)]],[[(3,8,21),(44,2,23),(15,4,17),(37,0,16),(17,2,40),(60,0,39)]],[[(5,8,34),(55,2,35),(13,4,14),(35,0,12),(14,2,39),(60,1,40)]],[[(4,10,32),(53,2,30),(7,6,6),(29,2,8),(8,2,41)]],[[(14,3,12),(35,1,14),(13,5,35),(55,3,34),(5,9,4),(24,0,3)]],[[(17,3,16),(37,1,17),(15,5,23),(44,3,21),(3,9,3),(24,1,4)]],[[(8,3,8),(29,3,6),(7,7,30),(53,3,32),(4,11,5)]],[[(7,8,30),(53,4,32),(4,12,5),(26,4,3),(3,10,21)]],[[(6,4,28),(48,0,27),(11,4,9),(30,2,10),(9,6,22)]],[[(8,4,41),(61,2,40),(17,4,16),(37,2,17),(15,6,23)]],[[(3,11,3),(26,5,5),(4,13,32),(53,5,30),(7,9,6)]],[[(9,7,10),(30,3,9),(11,5,27),(48,1,28),(6,5,7)]],[[(15,7,17),(37,3,16),(17,5,40),(61,3,41),(8,5,8)]],[[(7,10,30),(51,4,31),(1,12,1),(21,4,0),(0,10,24)]],[[(6,6,28),(48,2,27),(11,6,9),(32,2,11),(10,6,26),(46,0,25)]],[[(8,6,41),(62,0,39),(14,4,12),(33,2,13),(12,6,25),(46,1,26)]],[[(0,11,0),(21,5,1),(1,13,31),(51,5,30),(7,11,6)]],[[(12,7,13),(33,3,12),(14,5,39),(62,1,41),(8,7,8),(28,0,7)]],[[(10,7,11),(32,3,9),(11,7,27),(48,3,28),(6,7,7),(28,1,8)]],[[(7,12,30),(53,6,32),(4,14,5),(25,4,4),(5,10,34),(54,4,33)]],[[(6,8,28),(49,2,29),(18,4,20),(41,2,18),(19,6,33),(54,5,34)]],[[(8,8,41),(62,2,39),(14,6,12),(35,2,14),(13,6,35)]],[[(19,7,18),(41,3,20),(18,5,29),(49,3,28),(6,9,7),(27,4,6)]],[[(5,11,4),(25,5,5),(4,15,32),(53,7,30),(7,13,6),(27,5,7)]],[[(13,7,14),(35,3,12),(14,7,39),(62,3,41),(8,9,8)]],[[(7,14,30),(51,6,31),(1,14,1),(22,4,2),(2,10,38),(59,4,36)]],[[(6,10,28),(49,4,29),(18,6,20),(40,2,19),(20,6,37)]],[[(8,10,41),(61,4,40),(17,6,16),(36,2,15),(16,6,36),(59,5,38)]],[[(16,7,15),(36,3,16),(17,7,40),(61,5,41),(8,11,8),(29,4,6)]],[[(20,7,19),(40,3,20),(18,7,29),(49,5,28),(6,11,7)]],[[(2,11,2),(22,5,1),(1,15,31),(51,7,30),(7,15,6),(29,5,8)]],[[(11,8,27),(48,4,28),(6,12,7),(27,6,6),(7,16,30)]],[[(9,8,22),(42,6,21),(3,12,3),(26,6,5),(4,16,32),(52,8,31)]],[[(10,8,26),(47,6,24),(0,12,0),(21,6,1),(1,16,31),(52,9,32)]],[[(7,17,6),(27,7,7),(6,13,28),(48,5,27),(11,9,9)]],[[(1,17,1),(21,7,0),(0,13,24),(47,7,26),(10,9,11),(31,4,10)]],[[(4,17,5),(26,7,3),(3,13,21),(42,7,22),(9,9,10),(31,5,11)]],[[(11,10,27),(50,0,29),(18,8,20),(41,4,18),(19,8,33)]],[[(9,10,22),(42,8,21),(3,14,3),(24,2,4),(5,12,34)]],[[(10,10,26),(46,2,25),(12,8,13),(34,4,14),(13,8,35)]],[[(19,9,18),(41,5,20),(18,9,29),(50,1,27),(11,11,9)]],[[(5,13,4),(24,3,3),(3,15,21),(42,9,22),(9,11,10)]],[[(13,9,14),(34,5,13),(12,9,25),(46,3,26),(10,11,11)]],[[(11,12,27),(50,2,29),(18,10,20),(40,4,19),(20,8,37),(57,0,36)]],[[(9,12,22),(43,0,23),(15,8,17),(38,4,15),(16,8,36),(57,1,37)]],[[(10,12,26),(47,8,24),(0,14,0),(23,2,2),(2,12,38)]],[[(16,9,15),(38,5,17),(15,9,23),(43,1,22),(9,13,10),(30,4,9)]],[[(20,9,19),(40,5,20),(18,11,29),(50,3,27),(11,13,9),(30,5,10)]],[[(2,13,2),(23,3,0),(0,15,24),(47,9,26),(10,13,11)]],[[(11,14,27),(48,6,28),(6,14,7),(28,2,8),(8,12,41),(62,4,39)]],[[(9,14,22),(43,2,23),(15,10,17),(37,4,16),(17,8,40)]],[[(10,14,26),(46,4,25),(12,10,13),(33,4,12),(14,8,39),(62,5,41)]],[[(14,9,12),(33,5,13),(12,11,25),(46,5,26),(10,15,11),(32,4,9)]],[[(17,9,16),(37,5,17),(15,11,23),(43,3,22),(9,15,10)]],[[(8,13,8),(28,3,7),(6,15,28),(48,7,27),(11,15,9),(32,5,11)]],[[(14,10,39),(60,2,40),(17,10,16),(37,6,17),(15,12,23),(44,4,21)]],[[(12,12,25),(46,6,26),(10,16,11),(31,6,10),(9,16,22)]],[[(13,10,35),(55,4,34),(5,14,4),(24,4,3),(3,16,21),(44,5,23)]],[[(3,17,3),(24,5,4),(5,15,34),(55,5,35),(13,11,14),(35,4,12)]],[[(9,17,10),(31,7,11),(10,17,26),(46,7,25),(12,13,13)]],[[(15,13,17),(37,7,16),(17,11,40),(60,3,39),(14,11,12),(35,5,14)]],[[(14,12,39),(62,6,41),(8,14,8),(28,4,7),(6,16,28),(48,8,27)]],[[(12,14,25),(46,8,26),(10,18,11),(32,6,9),(11,16,27),(48,9,28)]],[[(13,12,35),(56,2,33),(19,10,18),(41,6,20),(18,12,29)]],[[(11,17,9),(32,7,11),(10,19,26),(46,9,25),(12,15,13),(33,6,12)]],[[(6,17,7),(28,5,8),(8,15,41),(62,7,39),(14,13,12),(33,7,13)]],[[(18,13,20),(41,7,18),(19,11,33),(56,3,35),(13,13,14)]],[[(14,14,39),(62,8,41),(8,16,8),(29,6,6),(7,18,30)]],[[(12,16,25),(45,4,24),(0,16,0),(21,8,1),(1,18,31)]],[[(13,14,35),(55,6,34),(5,16,4),(25,6,5),(4,18,32)]],[[(7,19,6),(29,7,8),(8,17,41),(62,9,39),(14,15,12)]],[[(1,19,1),(21,9,0),(0,17,24),(45,5,25),(12,17,13)]],[[(4,19,5),(25,7,4),(5,17,34),(55,7,35),(13,15,14)]],[[(14,16,39),(60,4,40),(17,12,16),(36,4,15),(16,10,36)]],[[(12,18,25),(45,6,24),(0,18,0),(23,4,2),(2,14,38),(58,4,37)]],[[(13,16,35),(56,4,33),(19,12,18),(39,4,19),(20,10,37),(58,5,38)]],[[(16,11,15),(36,5,16),(17,13,40),(60,5,39),(14,17,12)]],[[(20,11,19),(39,5,18),(19,13,33),(56,5,35),(13,17,14),(34,6,13)]],[[(2,15,2),(23,5,0),(0,19,24),(45,7,25),(12,19,13),(34,7,14)]],[[(16,12,36),(59,6,38),(2,16,2),(23,6,0),(0,20,24)]],[[(17,14,40),(60,6,39),(14,18,12),(33,8,13),(12,20,25)]],[[(15,14,23),(43,4,22),(9,18,10),(31,8,11),(10,20,26)]],[[(0,21,0),(23,7,2),(2,17,38),(59,7,36),(16,13,15)]],[[(12,21,13),(33,9,12),(14,19,39),(60,7,40),(17,15,16)]],[[(10,21,11),(31,9,10),(9,19,22),(43,5,23),(15,15,17)]],[[(16,14,36),(57,2,37),(20,12,19),(40,6,20),(18,14,29),(50,4,27)]],[[(17,16,40),(61,6,41),(8,18,8),(28,6,7),(6,18,28)]],[[(15,16,23),(43,6,22),(9,20,10),(30,6,9),(11,18,27),(50,5,29)]],[[(11,19,9),(30,7,10),(9,21,22),(43,7,23),(15,17,17),(38,6,15)]],[[(6,19,7),(28,7,8),(8,19,41),(61,7,40),(17,17,16)]],[[(18,15,20),(40,7,19),(20,13,37),(57,3,36),(16,15,15),(38,7,17)]],[[(16,16,36),(59,8,38),(2,18,2),(22,6,1),(1,20,31),(51,8,30)]],[[(17,18,40),(61,8,41),(8,20,8),(29,8,6),(7,20,30),(51,9,31)]],[[(15,18,23),(44,6,21),(3,18,3),(26,8,5),(4,20,32)]],[[(7,21,6),(29,9,8),(8,21,41),(61,9,40),(17,19,16),(36,6,15)]],[[(1,21,1),(22,7,2),(2,19,38),(59,9,36),(16,17,15),(36,7,16)]],[[(4,21,5),(26,9,3),(3,19,21),(44,7,23),(15,19,17)]],[[(16,18,36),(57,4,37),(20,14,19),(39,6,18),(19,14,33)]],[[(17,20,40),(60,8,39),(14,20,12),(35,6,14),(13,18,35),(55,8,34)]],[[(15,20,23),(44,8,21),(3,20,3),(24,6,4),(5,18,34),(55,9,35)]],[[(19,15,18),(39,7,19),(20,15,37),(57,5,36),(16,19,15)]],[[(5,19,4),(24,7,3),(3,21,21),(44,9,23),(15,21,17),(37,8,16)]],[[(13,19,14),(35,7,12),(14,21,39),(60,9,40),(17,21,16),(37,9,17)]],[[(19,16,33),(54,6,34),(5,20,4),(24,8,3),(3,22,21)]],[[(20,16,37),(57,6,36),(16,20,15),(38,8,17),(15,22,23),(43,8,22)]],[[(18,16,29),(50,6,27),(11,20,9),(30,8,10),(9,22,22),(43,9,23)]],[[(3,23,3),(24,9,4),(5,21,34),(54,7,33),(19,17,18)]],[[(9,23,10),(30,9,9),(11,21,27),(50,7,29),(18,17,20),(40,8,19)]],[[(15,23,17),(38,9,15),(16,21,36),(57,7,37),(20,17,19),(40,9,20)]],[[(19,18,33),(56,6,35),(13,20,14),(34,8,13),(12,22,25),(45,8,24)]],[[(20,18,37),(58,6,38),(2,20,2),(23,8,0),(0,22,24),(45,9,25)]],[[(18,18,29),(50,8,27),(11,22,9),(32,8,11),(10,22,26)]],[[(0,23,0),(23,9,2),(2,21,38),(58,7,37),(20,19,19),(39,8,18)]],[[(12,23,13),(34,9,14),(13,21,35),(56,7,33),(19,19,18),(39,9,19)]],[[(10,23,11),(32,9,9),(11,23,27),(50,9,29),(18,19,20)]],[[(19,20,33),(54,8,34),(5,22,4),(25,8,5),(4,22,32),(53,8,30)]],[[(20,20,37),(58,8,38),(2,22,2),(22,8,1),(1,22,31)]],[[(18,20,29),(49,6,28),(6,20,7),(27,8,6),(7,22,30),(53,9,32)]],[[(7,23,6),(27,9,7),(6,21,28),(49,7,29),(18,21,20),(41,8,18)]],[[(1,23,1),(22,9,2),(2,23,38),(58,9,37),(20,21,19)]],[[(4,23,5),(25,9,4),(5,23,34),(54,9,33),(19,21,18),(41,9,20)]],[[(19,22,33),(56,8,35),(13,22,14),(35,8,12),(14,22,39)]],[[(20,22,37),(57,8,36),(16,22,15),(36,8,16),(17,22,40)]],[[(18,22,29),(49,8,28),(6,22,7),(28,8,8),(8,22,41)]],[[(14,23,12),(35,9,14),(13,23,35),(56,9,33),(19,23,18)]],[[(17,23,16),(36,9,15),(16,23,36),(57,9,37),(20,23,19)]],[[(8,23,8),(28,9,7),(6,23,28),(49,9,29),(18,23,20)]]]

/-- The corner `3u + c` lies over the vertex `u` of the Heawood graph. -/
def truncProj (v : Fin 42) : Fin 14 :=
  Fin.ofNat 14 (v.val / 3)

/-- Every vertex of the cycle-split Heawood graph has degree three. -/
theorem trunc_cubic : ∀ v : Fin 42,
    card {e // (finBoard truncHeawood 42).l e = v ∨ (finBoard truncHeawood 42).r e = v} = 3 := by
  decide +kernel

/-- Every demand lies over a pair of vertices at distance three. -/
theorem trunc_dem : ∀ d', ∃ d, heawoodSym.s d = truncProj ((finBoard truncHeawood 42).s d') ∧
    heawoodSym.t d = truncProj ((finBoard truncHeawood 42).t d') := by
  decide +kernel

/-- Every edge is a side of a triangle or lies over an edge. -/
theorem trunc_edge : ∀ e', truncProj ((finBoard truncHeawood 42).l e') =
      truncProj ((finBoard truncHeawood 42).r e') ∨
    ∃ e, (heawoodSym.l e = truncProj ((finBoard truncHeawood 42).l e') ∧
        heawoodSym.r e = truncProj ((finBoard truncHeawood 42).r e')) ∨
      (heawoodSym.l e = truncProj ((finBoard truncHeawood 42).r e') ∧
        heawoodSym.r e = truncProj ((finBoard truncHeawood 42).l e')) := by
  decide +kernel

/-- Exactly 21 edges are not sides of triangles. -/
theorem trunc_cross : card {e' // truncProj ((finBoard truncHeawood 42).l e') ≠
    truncProj ((finBoard truncHeawood 42).r e')} = 21 := by
  decide +kernel

/-- Geodesic routing in the cycle-split Heawood graph: one symbol per
demand and 24 slots on every edge. -/
theorem trunc_routes :
    ∃ name, Routes (bundle (finBoard truncHeawood 42) (Fin 1) (Fin 24)) name := by
  let : NeZero truncHeawood.pairs.length := ⟨by decide +kernel⟩
  let : NeZero truncHeawood.edges.length := ⟨by decide +kernel⟩
  exact ⟨_, board_routes 42 thNames thPaths (by decide +kernel)⟩

/-- **Upper bound for the cycle-split Heawood graph, every field.** The
labels of the Heawood graph, pulled back to the corners, charge only the
21 edges between triangles. -/
theorem trunc_heawood_bound {B M : ℕ} {A : Fin 42 → Type} [∀ v, AddCommGroup (A v)]
    [∀ v, Module K (A v)]
    (C : (bundle (finBoard truncHeawood 42) (Fin B) (Fin M)).LinearND A K) : 24 * B ≤ M := by
  obtain ⟨k, c, hk⟩ := heawood_cert K
  have h := c.pull_bound truncProj trunc_dem trunc_edge C
  rw [hk, trunc_cross] at h
  simp only [card_fin] at h
  have hI : truncHeawood.pairs.length = 168 := by decide +kernel
  rw [hI] at h
  have key : c.r * 21 * (24 * B) ≤ c.r * 21 * M :=
    calc c.r * 21 * (24 * B) = 3 * c.r * (168 * B) := by ring
      _ ≤ c.r * (21 * M) := h
      _ = c.r * 21 * M := by ring
  exact Nat.le_of_mul_le_mul_left key (Nat.mul_pos c.pos (by norm_num))

/-- **Exact linear capacity of a cubic graph, over every field.** In the
cycle-split Heawood graph, with `M` slots on each of its 63 edges, let
every corner send `B` symbols to the corner of its colour at each of the
four vertices at distance three. No linear code beats one symbol per 24
slots, and geodesic routing attains it. -/
theorem trunc_heawood_capacity (K : Type) [Field K] :
    (∀ (B M : ℕ) (A : Fin 42 → Type) [∀ v, AddCommGroup (A v)] [∀ v, Module K (A v)],
      (bundle (finBoard truncHeawood 42) (Fin B) (Fin M)).LinearND A K → 24 * B ≤ M) ∧
    Nonempty ((bundle (finBoard truncHeawood 42) (Fin 1) (Fin 24)).LinearND
      (fun _ => truncHeawood.Item × Fin 1 → K) K) := by
  obtain ⟨name, h⟩ := trunc_routes
  exact ⟨fun _ _ _ _ _ C => trunc_heawood_bound C, ⟨h.code K⟩⟩

end TruncatedHeawood

end RhoFloor.LinearNetworkCapacity
