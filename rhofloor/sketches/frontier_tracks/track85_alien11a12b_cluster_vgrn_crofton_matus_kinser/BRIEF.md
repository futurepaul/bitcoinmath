# Track 85 · Cluster ranks, cut prices and acyclic product demands

Import `RhoFloor.Frontier.Track85`. The conjunction `RhoFloor.Track85.track85_master_capstone` contains all 117 public component theorems with their original quantifiers. Each proof entry is the named theorem itself. The kernel audit covers generated declarations and private proofs too.

## Non-causal linear codes

For a Track 76 `Ports.LinearND` over any field with finite edge-slot type `E` and finite message-index type `I`, the cluster views are the images of *all* consistent states on incident edge slots. A partition may have any finite set of cluster labels `K`. Keeping every crossing slot gives

\[
\sum_k \dim U_k \le \dim\operatorname{im}(\mathrm{pack}) + |E_{\rm cut}|.
\]

Here `pack` records all retained views jointly. Over any finite bundle-index type `J`, the sum of crossing bundle ranks also works when each bundle joins a fixed pair of clusters. For a binary partition there is equality with the joint crossing rank. With all slots retained (still for finite `E`, `I`, and `K`), the joint rank is bounded by the rank of the edge and source trace, or by the dimension of the full state kernel when finite. The vertex type `V` and local state modules need no finiteness or dimension bounds. There is no decoding schedule, uniqueness assumption, or identification of joint rank with demand rank.

For the following literal boards each edge has `M` slots and each listed demand has `B` independent symbols. Lean proves the integer inequalities for all natural `B,M` and the rate bounds for `M > 0`. Each cut value below is a proved minimum over **all** two-colorings, with a witness separating positive demand.

| Board and demands | Lean bound on B/M | Intermediate comparison | Exact cut | Attained (B,M) |
|---|---:|---:|---:|---:|
| Heawood, 28 nonflags | 9/32 | 9/28 | 1/3 | — |
| PG(2,3), 117 nonflags | 34/171 | 1795/9018 | 16/69 | — |
| Tutte–Coxeter, 120 distance-four pairs | 11/89 | 81/652 | 1/8 | — |
| Petersen, three matched pairs | 13/8 | 48/29 | 5/3 | (26,16) |
| Contracted Petersen, three matched pairs | 13/8 | 48/29 | 5/3 | (26,16) |
| K₃,₃ minus one edge, Track 76 `triple` | 8/7 | — | 4/3 | (16,14) |
| K₃,₃,₃, all nine within-part pairs | 3/2 | — | 2 | (6,4) |

All four attainments are actual `LinearND` constructions over every field. The first three rows assert upper bounds only. The intermediate values are strictly above the new bounds and below the cuts. Track 76's Petersen `13/8` was a flow result. Its matching is isomorphic to this one. The full and contracted coding bounds here use separate certificates. The quotient used here merges `{0,1,2}` and `{3,4}`. The edge list suggested for contraction in 12B does not yield the stated parallel edge. The Heawood value `1/3` is a minimum cut, whereas isolating one vertex costs `3/4`.

## Information and geometry

* Kinser uses `m = n − 2`. For `n ≥ 4` it proves the linear rank inequality on subspaces of any finite-dimensional space over a field. The Shannon wall is `(n−1) NEG ≤ n POS`, with ratio form for positive POS and limit one. The formulas also have Lean proofs for every natural `m`. The name “non-Shannon” here refers to a linear rank constraint beyond submodularity. No general entropic validity is assumed.
* For every Track 76 `Poly` on four bits and real `s ≥ 0` the 14-row identity bounds NEG/POS, when defined with POS positive, by `(6s²+22s+6)/(6s²+21s+6) ≤ 34/33`. One polymatroid gives equality in the first bound for all parameters. The second is sharp at one. The limit theorem uses natural parameters. Both walls concern the stated positive/negative decompositions. They give no general bound on combinations of unrelated network inequalities.
* On any finite set of sites in a finite-dimensional real inner product space with its Borel measurable structure, one nonnegative family of threshold weights represents normalized Gaussian mean width for every nonempty subset. All homogeneous cut inequalities transfer. Weights can vanish, so strict interior membership would be too strong. The rectangle theorem checks the specified weighted sum algebraically.
* Over `ZMod 2` the linear AND-preserving maps have one coordinate or zero in each row, giving `(d+1)^d` choices. Without linearity the outputs are conjunctions or constant false. In either setting exactly `d!` bijections work, including `d=0`.

## Product demands

For every `n ≥ 3` the explicit acyclic **edge** code uses one bit per ordered pair and two bits per link. Normalized rates are `1` for optimal directed routing, `n/2` for this code and at least `(n(n−1)+3)/(n+2) > n/2` for undirected Track 71 `MCFlow`. The latter uses the same links without orientation. The directed statement uses the two available path forms. Track 77's bounded-degree node-broadcast premise is a separate model.

For deterministic zero-error acyclic protocols with `B` bits per ordered pair and `M` bits per edge, deleting any finite edge set `D` gives `MAIS(reach) B ≤ |D| M`. The exact row-order expression and permutation-average lower bound allow empty neighborhoods. The result covers any fixed correct choice of coins.

**Correction to 12B.** With `N(j) = {j,j+1 mod 5}`, `Deletion.cycle_exact` and `rank_six` give a binary linear code of rank **six** and an optimal six-bit zero-error transmission for one bit per ordered pair. This disproves the proposed field-independent lower bound of seven. The matrix, all decoder masks and the MAIS proof are included.

For a Track 71 `BoolCircuit` computing cyclic shift, `n ≥ 4`, `1/2 < c < 1`, positive rational loss `α` satisfying `α ≤ K (log n)^c` and the size-specific Track 77 product-flow premise, Lean gives
\[
 n(\log n)^{1-c}\le 8(\log 4+\log 3)K\,\mathrm{size}.
\]
This is conditional. A uniform positive `K` and fixed `c` give the corresponding asymptotic lower bound wherever those premises hold. The tensor result is a cancellation identity for the displayed size, distance and edge counts. The flat exponent ceiling requires `b > 1`, `γ > 0` and `γ² ≤ b`.

## Lean types in capstone order

The following is the complete output of one `#check` per component, with `pp.proofs` enabled. The capstone conjoins exactly these types.

```text
RhoFloor.Track85.Boolean.select_spec {d : ℕ} (p : Fin d → Option (Fin d)) (x : RhoFloor.Track85.Boolean.Bits d)
  (j : Fin d) : (RhoFloor.Track85.Boolean.select p) x j = (p j).elim 0 x
RhoFloor.Track85.Boolean.select_ok {d : ℕ} (p : Fin d → Option (Fin d)) :
  RhoFloor.Track85.Boolean.respects (RhoFloor.Track85.Boolean.select p)
RhoFloor.Track85.Boolean.rows {d : ℕ} (L : RhoFloor.Track85.Boolean.Mixer d) :
  RhoFloor.Track85.Boolean.respects L ↔ ∃ p, L = RhoFloor.Track85.Boolean.select p
RhoFloor.Track85.Boolean.unique {d : ℕ} : Function.Injective RhoFloor.Track85.Boolean.select
RhoFloor.Track85.Boolean.permutation {d : ℕ} (L : RhoFloor.Track85.Boolean.Mixer d) :
  RhoFloor.Track85.Boolean.respects L ∧ Function.Bijective ⇑L ↔ ∃ p, L = RhoFloor.Track85.Boolean.permute p
RhoFloor.Track85.Boolean.counts (n : ℕ) :
  Nat.card { L // RhoFloor.Track85.Boolean.respects L } = (n + 1) ^ n ∧
    Nat.card { L // RhoFloor.Track85.Boolean.respects L ∧ Function.Bijective ⇑L } = n.factorial
RhoFloor.Track85.Boolean.shift_blocked {d : ℕ} (L : RhoFloor.Track85.Boolean.Mixer d) (a b j : Fin d) (hne : a ≠ b)
  (ha : L (Pi.single a 1) j = 1) (hb : L (Pi.single b 1) j = 1) : ¬RhoFloor.Track85.Boolean.respects L
RhoFloor.Track85.Deletion.order_bound {n : ℕ} (N : RhoFloor.Track85.Deletion.Neighbors n)
  (p : RhoFloor.Track85.Deletion.Order n) :
  (RhoFloor.Track85.Deletion.prefixSet N p).card ≤ RhoFloor.Track85.Deletion.mais N
RhoFloor.Track85.Deletion.expected {n : ℕ} (N : RhoFloor.Track85.Deletion.Neighbors n) :
  ∑ j, (↑n - ↑(N j).card) / (↑(N j).card + 1) ≤ ↑(RhoFloor.Track85.Deletion.mais N)
RhoFloor.Track85.Deletion.row_order {n : ℕ} (N : RhoFloor.Track85.Deletion.Neighbors n) :
  RhoFloor.Track85.Deletion.mais N = Finset.univ.sup fun p => (RhoFloor.Track85.Deletion.prefixSet N p).card
RhoFloor.Track85.Cuts.heawood_cut : RhoFloor.Track85.Cuts.minimum RhoFloor.Track85.heawood 1 3
RhoFloor.Track85.Cuts.plane_cut : RhoFloor.Track85.Cuts.minimum RhoFloor.Track85.plane 16 69
RhoFloor.Track85.Cuts.tutte_cut : RhoFloor.Track85.Cuts.minimum RhoFloor.Track85.tutte 1 8
RhoFloor.Track85.Cuts.planar_cut : RhoFloor.Track85.Cuts.minimum RhoFloor.Track85.planar 4 3
RhoFloor.Track85.Cuts.petersen_cut : RhoFloor.Track85.Cuts.minimum RhoFloor.Track85.petersen 5 3
RhoFloor.Track85.Cuts.contracted_cut : RhoFloor.Track85.Cuts.minimum RhoFloor.Track85.contracted 5 3
RhoFloor.Track85.Cuts.tripartite_cut : RhoFloor.Track85.Cuts.minimum RhoFloor.Track85.tripartite 2 1
RhoFloor.Track85.chromatic {V I E F : Type} {G : RhoFloor.Track76.Ports V I E} {A : V → Type} [Field F]
  [(v : V) → AddCommGroup (A v)] [(v : V) → Module F (A v)] [Fintype I] [Fintype E] (g : V → Fin 3)
  (supply : ∀ (e : E), g (G.l e) ≠ g (G.r e)) (intra : ∀ (i : I), g (G.s i) = g (G.t i))
  (sep : ∀ (i : I), G.s i ≠ G.t i) (code : G.LinearND A F) : 2 * Fintype.card I ≤ Fintype.card E
RhoFloor.Track85.tripartite_bound {F : Type} [Field F] {A : ℕ → Type} [(v : ℕ) → AddCommGroup (A v)]
  [(v : ℕ) → Module F (A v)] {B M : ℕ} (code : (RhoFloor.Track85.tripartite.ports B M).LinearND A F) : 2 * B ≤ 3 * M
RhoFloor.Track85.realizes {V I E F : Type} {G : RhoFloor.Track76.Ports V I E} {A : V → Type} [Field F]
  [(v : V) → AddCommGroup (A v)] [(v : V) → Module F (A v)] (C : G.LinearND A F) (x : ↥(RhoFloor.Track85.Trace C)) :
  ∃ a,
    (∀ (e : E), (C.lval e) (a (G.l e)) = (C.rval e) (a (G.r e))) ∧
      (∀ (e : E), (C.lval e) (a (G.l e)) = ↑x (Sum.inl e)) ∧ ∀ (i : I), (C.src i) (a (G.s i)) = ↑x (Sum.inr i)
RhoFloor.Track85.trace_cut {V I E F : Type} {G : RhoFloor.Track76.Ports V I E} {A : V → Type} [Field F]
  [(v : V) → AddCommGroup (A v)] [(v : V) → Module F (A v)] (C : G.LinearND A F) (x : ↥(RhoFloor.Track85.Trace C))
  (s : V → Bool) (zero : ∀ (e : E), s (G.l e) ≠ s (G.r e) → ↑x (Sum.inl e) = 0) (i : I) (hi : s (G.s i) ≠ s (G.t i)) :
  ↑x (Sum.inr i) = 0
RhoFloor.Track85.view_at {V I E F : Type} {G : RhoFloor.Track76.Ports V I E} {A : V → Type} [Field F]
  [(v : V) → AddCommGroup (A v)] [(v : V) → Module F (A v)] (C : G.LinearND A F) {p : E → Prop}
  (x : ↥(RhoFloor.Track85.Trace C)) {e : E} (h : p e) : (RhoFloor.Track85.view C p) x e = ↑x (Sum.inl e)
RhoFloor.Track85.splice {V I E F : Type} {G : RhoFloor.Track76.Ports V I E} {A : V → Type} [Field F]
  [(v : V) → AddCommGroup (A v)] [(v : V) → Module F (A v)] (C : G.LinearND A F) {K : Type} (g : V → K)
  (keep : E → Prop) (vis : ∀ (e : E), g (G.l e) ≠ g (G.r e) → keep e) :
  (RhoFloor.Track85.defect C g keep).ker = (RhoFloor.Track85.pack C g keep).range
RhoFloor.Track85.selected_vgrn {V I E F : Type} {G : RhoFloor.Track76.Ports V I E} {A : V → Type} [Field F]
  [(v : V) → AddCommGroup (A v)] [(v : V) → Module F (A v)] (C : G.LinearND A F) {K : Type} (g : V → K)
  (keep : E → Prop) [Fintype E] [Fintype I] [Fintype K] [DecidableEq K]
  (vis : ∀ (e : E), g (G.l e) ≠ g (G.r e) → keep e) :
  ∑ k, Module.finrank F ↥(RhoFloor.Track85.LocalView C g keep k) ≤
    Module.finrank F ↥(RhoFloor.Track85.pack C g keep).range + Fintype.card (RhoFloor.Track85.Boundary G g)
RhoFloor.Track85.cluster_vgrn {V I E F : Type} {G : RhoFloor.Track76.Ports V I E} {A : V → Type} [Field F]
  [(v : V) → AddCommGroup (A v)] [(v : V) → Module F (A v)] (C : G.LinearND A F) {K : Type} (g : V → K) [Fintype E]
  [Fintype I] [Fintype K] [DecidableEq K] :
  ∑ k, Module.finrank F ↥(RhoFloor.Track85.LocalView C g (fun x => True) k) ≤
    Module.finrank F ↥(RhoFloor.Track85.Trace C) + Fintype.card (RhoFloor.Track85.Boundary G g)
RhoFloor.Track85.cluster_states {V I E F : Type} {G : RhoFloor.Track76.Ports V I E} {A : V → Type} [Field F]
  [(v : V) → AddCommGroup (A v)] [(v : V) → Module F (A v)] (C : G.LinearND A F) {K : Type} (g : V → K) [Fintype E]
  [Fintype I] [Fintype K] [DecidableEq K] [FiniteDimensional F ↥C.W] :
  ∑ k, Module.finrank F ↥(RhoFloor.Track85.LocalView C g (fun x => True) k) ≤
    Module.finrank F ↥C.W + Fintype.card (RhoFloor.Track85.Boundary G g)
RhoFloor.Track85.contracted_bound {B M : ℕ} {A : ℕ → Type} {F : Type} [Field F] [(v : ℕ) → AddCommGroup (A v)]
  [(v : ℕ) → Module F (A v)] (C : (RhoFloor.Track85.contracted.ports B M).LinearND A F) : 8 * B ≤ 13 * M
RhoFloor.Track85.Crofton.interval {V : Type} [Fintype V] [DecidableEq V] (f : V → ℝ) {s : Finset V} (hs : s.Nonempty)
  (hc : sᶜ.Nonempty) : RhoFloor.Track85.Crofton.fibre f s = Set.Ioc (s.sup' hs f) (sᶜ.inf' hc f)
RhoFloor.Track85.Crofton.threshold {V : Type} [Fintype V] [DecidableEq V] (f : V → ℝ) (a : Finset V) (ha : a.Nonempty) :
  a.sup' ha f - a.inf' ha f =
    ∑ s ∈ RhoFloor.Track85.Crofton.cuts a, MeasureTheory.volume.real (RhoFloor.Track85.Crofton.fibre f s)
RhoFloor.Track85.Crofton.nonnegative {V : Type} [Fintype V] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] (p : V → E) (s : Finset V) : 0 ≤ RhoFloor.Track85.Crofton.weight p s
RhoFloor.Track85.Crofton.hypergraph {V : Type} [Fintype V] [DecidableEq V] {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (p : V → E) (a : Finset V)
  (ha : a.Nonempty) :
  RhoFloor.Track85.Crofton.width p a ha = ∑ s ∈ RhoFloor.Track85.Crofton.cuts a, RhoFloor.Track85.Crofton.weight p s
RhoFloor.Track85.Crofton.pricing {V : Type} [Fintype V] [DecidableEq V] {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (p : V → E) {I : Type} [Fintype I]
  (a : I → Finset V) (ha : ∀ (i : I), (a i).Nonempty) (r : I → ℝ)
  (cut : ∀ (s : Finset V), 0 ≤ ∑ i, if RhoFloor.Track85.Crofton.separates (a i) s then r i else 0) :
  0 ≤ ∑ i, r i * RhoFloor.Track85.Crofton.width p (a i) (ha i)
RhoFloor.Track85.Crofton.rectangle (w l d m : ℝ) :
  (d - l) * m + (d - w) * (2 * m) + 4 * ((w + l - d) / 2) * m = (l + d) * m
RhoFloor.Track85.Cuts.marked_add (c : RhoFloor.Track85.Cuts.Paint) (xs ys : List ℕ) :
  RhoFloor.Track85.Cuts.marked c (xs ++ ys) = RhoFloor.Track85.Cuts.marked c xs + RhoFloor.Track85.Cuts.marked c ys
RhoFloor.Track85.Cuts.size_add (c : RhoFloor.Track85.Cuts.Paint) (xs ys : List RhoFloor.Track76.Arc) :
  RhoFloor.Track85.Cuts.size c (xs ++ ys) = RhoFloor.Track85.Cuts.size c xs + RhoFloor.Track85.Cuts.size c ys
RhoFloor.Track85.Cuts.complement (c : RhoFloor.Track85.Cuts.Paint) (xs : List ℕ) :
  RhoFloor.Track85.Cuts.marked c xs + RhoFloor.Track85.Cuts.marked (RhoFloor.Track85.Cuts.flip c) xs = xs.length
RhoFloor.Track85.Cuts.unchanged (c : RhoFloor.Track85.Cuts.Paint) (es : List RhoFloor.Track76.Arc) :
  RhoFloor.Track85.Cuts.size (RhoFloor.Track85.Cuts.flip c) es = RhoFloor.Track85.Cuts.size c es
RhoFloor.Track85.Cuts.fan_size (c : RhoFloor.Track85.Cuts.Paint) (i : ℕ) (xs : List ℕ) :
  RhoFloor.Track85.Cuts.size c (RhoFloor.Track85.Cuts.fan i xs) =
    if c i = true then RhoFloor.Track85.Cuts.marked (RhoFloor.Track85.Cuts.flip c) xs
    else RhoFloor.Track85.Cuts.marked c xs
RhoFloor.Track85.Cuts.complete_size (c : RhoFloor.Track85.Cuts.Paint) (xs ys : List ℕ) :
  RhoFloor.Track85.Cuts.size c (RhoFloor.Track85.Cuts.complete xs ys) =
    RhoFloor.Track85.Cuts.marked c xs * RhoFloor.Track85.Cuts.marked (RhoFloor.Track85.Cuts.flip c) ys +
      RhoFloor.Track85.Cuts.marked c ys * RhoFloor.Track85.Cuts.marked (RhoFloor.Track85.Cuts.flip c) xs
RhoFloor.Track85.Cuts.clique_size (c : RhoFloor.Track85.Cuts.Paint) (xs : List ℕ) :
  RhoFloor.Track85.Cuts.size c (RhoFloor.Track85.Cuts.clique xs) =
    RhoFloor.Track85.Cuts.marked c xs * RhoFloor.Track85.Cuts.marked (RhoFloor.Track85.Cuts.flip c) xs
RhoFloor.Track85.Cuts.repeated (c : RhoFloor.Track85.Cuts.Paint) {xs ys : List ℕ} {d : ℕ}
  (h : xs.isPerm (List.replicate d ys).flatten = true) :
  RhoFloor.Track85.Cuts.marked c xs = d * RhoFloor.Track85.Cuts.marked c ys
RhoFloor.Track85.Cuts.perm (c : RhoFloor.Track85.Cuts.Paint) {xs ys : List RhoFloor.Track76.Arc}
  (h : xs.isPerm ys = true) : RhoFloor.Track85.Cuts.size c xs = RhoFloor.Track85.Cuts.size c ys
RhoFloor.Track85.Cuts.decompose (c : RhoFloor.Track85.Cuts.Paint) (s : RhoFloor.Track85.Cuts.Star)
  (S : List RhoFloor.Track85.Cuts.Star) :
  RhoFloor.Track85.Cuts.size c (RhoFloor.Track85.Cuts.stars (s :: S)) =
      RhoFloor.Track85.Cuts.size c (RhoFloor.Track85.Cuts.fan s.1 s.2) +
        RhoFloor.Track85.Cuts.size c (RhoFloor.Track85.Cuts.stars S) ∧
    RhoFloor.Track85.Cuts.size c (RhoFloor.Track85.Cuts.blocks (s :: S)) =
        RhoFloor.Track85.Cuts.size c (RhoFloor.Track85.Cuts.clique s.2) +
          RhoFloor.Track85.Cuts.size c (RhoFloor.Track85.Cuts.blocks S) ∧
      RhoFloor.Track85.Cuts.marked c (RhoFloor.Track85.Cuts.leaves (s :: S)) =
          RhoFloor.Track85.Cuts.marked c s.2 + RhoFloor.Track85.Cuts.marked c (RhoFloor.Track85.Cuts.leaves S) ∧
        RhoFloor.Track85.Cuts.marked c (RhoFloor.Track85.Cuts.hubs (s :: S)) =
          RhoFloor.Track85.Cuts.marked c (RhoFloor.Track85.Cuts.hubs S) + if c s.1 = true then 1 else 0
RhoFloor.Track85.Deletion.dot_check (i j : Fin 5) :
  i ∉ RhoFloor.Track85.Deletion.cycle j →
    ∀ (a : RhoFloor.Track85.Deletion.Pair 5),
      a.1 ∉ RhoFloor.Track85.Deletion.cycle j →
        ∑ b,
            RhoFloor.Track85.Deletion.coef (RhoFloor.Track85.Deletion.decoder i j) b *
              RhoFloor.Track85.Deletion.coef (RhoFloor.Track85.Deletion.columns a.1 a.2) b =
          if a = (i, j) then 1 else 0
RhoFloor.Track85.Deletion.recover_unknown (x : RhoFloor.Track85.Deletion.Symbols) (i j : Fin 5)
  (hi : i ∉ RhoFloor.Track85.Deletion.cycle j)
  (zero : ∀ r ∈ RhoFloor.Track85.Deletion.cycle j, ∀ (k : Fin 5), x (r, k) = 0) :
  ∑ b,
      RhoFloor.Track85.Deletion.coef (RhoFloor.Track85.Deletion.decoder i j) b *
        RhoFloor.Track85.Deletion.transmit x b =
    x (i, j)
RhoFloor.Track85.Deletion.binary_six :
  RhoFloor.Track85.Deletion.recovers RhoFloor.Track85.Deletion.cycle RhoFloor.Track85.Deletion.broadcast
RhoFloor.Track85.Deletion.cycle_exact :
  RhoFloor.Track85.Deletion.mais RhoFloor.Track85.Deletion.cycle = 6 ∧
    RhoFloor.Track85.Deletion.recovers RhoFloor.Track85.Deletion.cycle RhoFloor.Track85.Deletion.broadcast ∧
      ∀ (k : ℕ) (send : RhoFloor.Track85.Deletion.Data 5 1 → Fin k → Fin 1 → Bool),
        RhoFloor.Track85.Deletion.recovers RhoFloor.Track85.Deletion.cycle send → 6 ≤ k
RhoFloor.Track85.Deletion.rank_six : Module.finrank (ZMod 2) ↥RhoFloor.Track85.Deletion.transmit.range = 6
RhoFloor.Track85.Deletion.index_bound {n B M : ℕ} {E : Type} [Fintype E] {N : RhoFloor.Track85.Deletion.Neighbors n}
  {send : RhoFloor.Track85.Deletion.Data n B → E → Fin M → Bool} (h : RhoFloor.Track85.Deletion.recovers N send) :
  RhoFloor.Track85.Deletion.mais N * B ≤ Fintype.card E * M
RhoFloor.Track85.Deletion.deletion_index {n B M : ℕ} {V E : Type} (C : RhoFloor.Track85.Deletion.Protocol V E n B M)
  (D : Finset E) : RhoFloor.Track85.Deletion.recovers (RhoFloor.Track85.Deletion.reach C D) fun x e => C.word x ↑e
RhoFloor.Track85.Deletion.deletion_mais {n B M : ℕ} {V E : Type} (C : RhoFloor.Track85.Deletion.Protocol V E n B M)
  (D : Finset E) : RhoFloor.Track85.Deletion.mais (RhoFloor.Track85.Deletion.reach C D) * B ≤ D.card * M
RhoFloor.Track85.Cuts.design_cut (c : RhoFloor.Track85.Cuts.Paint) (P : RhoFloor.Track85.Board) (X : List ℕ)
  (S T : List RhoFloor.Track85.Cuts.Star) (cert : RhoFloor.Track85.Cuts.design P X S T = true) :
  RhoFloor.Track85.Cuts.size c (RhoFloor.Track85.Cuts.blocks T) ≤ 4 * RhoFloor.Track85.Cuts.size c P.edges
RhoFloor.Track85.Bottleneck.amounts {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
  (∀ p ∈ RhoFloor.Track85.Bottleneck.paths i j, 0 ≤ p.1) ∧
    RhoFloor.Track71.mass (RhoFloor.Track85.Bottleneck.paths i j) = RhoFloor.Track85.Bottleneck.sideRate n
RhoFloor.Track85.Bottleneck.flow {n : ℕ} (hn : 3 ≤ n) :
  Nonempty
    (RhoFloor.Track71.MCFlow (RhoFloor.Track85.Bottleneck.network n)
      (RhoFloor.Track77.productPairs RhoFloor.Track85.Bottleneck.input RhoFloor.Track85.Bottleneck.output)
      (RhoFloor.Track85.Bottleneck.sideRate n))
RhoFloor.Track85.Bottleneck.separation {n : ℕ} (hn : 3 ≤ n) :
  (∀ (x : RhoFloor.Track85.Bottleneck.MatrixBits n) (i j : Fin n),
      RhoFloor.Track85.Bottleneck.decode j
          (RhoFloor.Track85.Bottleneck.encode x (RhoFloor.Track85.Bottleneck.Link.fan j))
          (RhoFloor.Track85.Bottleneck.received x j) i =
        x i j) ∧
    (∀ (r : ℚ) (a : RhoFloor.Track85.Bottleneck.Directed n r), ↑n * r ≤ 1) ∧
      Nonempty (RhoFloor.Track85.Bottleneck.Directed n (1 / ↑n)) ∧
        Nonempty
            (RhoFloor.Track71.MCFlow (RhoFloor.Track85.Bottleneck.network n)
              (RhoFloor.Track77.productPairs RhoFloor.Track85.Bottleneck.input RhoFloor.Track85.Bottleneck.output)
              (RhoFloor.Track85.Bottleneck.sideRate n)) ∧
          ↑n / 2 < ↑n * RhoFloor.Track85.Bottleneck.sideRate n
RhoFloor.Track85.Bottleneck.column_only {n : ℕ} {V : Type} [DecidableEq V] {G : RhoFloor.Track71.UGraph V}
  {X Y : Fin n → V} (P : RhoFloor.Track77.ProductProtocol G X Y) (j : Fin n) :
  (Function.Bijective fun w i => P.decode i j w) ∧
    ∀ (x y : RhoFloor.Track77.Messages n), (∀ (i : Fin n), x i j = y i j) → P.word x (Y j) = P.word y (Y j)
RhoFloor.Track85.heawood_bound {B M : ℕ} {A : ℕ → Type} {F : Type} [Field F] [(v : ℕ) → AddCommGroup (A v)]
  [(v : ℕ) → Module F (A v)] (C : (RhoFloor.Track85.heawood.ports B M).LinearND A F) : 32 * B ≤ 9 * M
RhoFloor.Track85.Cuts.incidence_cut (P : RhoFloor.Track85.Board) (X Y : List ℕ) (c : RhoFloor.Track85.Cuts.Paint)
  {d n p q : ℕ} (kind : d = 3 ∧ n = 7 ∧ p = 1 ∧ q = 3 ∨ d = 4 ∧ n = 13 ∧ p = 16 ∧ q = 69)
  (S T : List RhoFloor.Track85.Cuts.Star) (s : RhoFloor.Track85.Cuts.incidence P X Y d S = true)
  (t : RhoFloor.Track85.Cuts.incidence P Y X d T = true) (hx : X.length = n) (hy : Y.length = n)
  (all : (P.edges ++ P.pairs).isPerm (RhoFloor.Track85.Cuts.complete X Y) = true) :
  p * RhoFloor.Track85.Cuts.size c P.pairs ≤ q * RhoFloor.Track85.Cuts.size c P.edges
RhoFloor.Track85.Kinser.identity {α : Type} [SemilatticeSup α] (r : α → ℝ) (a : α) (x : ℕ → α) (m : ℕ) :
  RhoFloor.Track85.Kinser.pos r a x m - RhoFloor.Track85.Kinser.neg r a x m =
    ∑ i ∈ Finset.range m, RhoFloor.Track85.Kinser.step r a (x i) (x (i + 1)) +
        RhoFloor.Track85.Kinser.info r (x 0) (x m) -
      RhoFloor.Track85.Kinser.info r a (x m)
RhoFloor.Track85.Kinser.saturation {α : Type} [SemilatticeSup α] (r : α → ℝ) (a : α) (x : ℕ → α)
  (p : RhoFloor.Track85.Kinser.Shannon r) (m : ℕ) :
  RhoFloor.Track85.Kinser.neg r a x m ≤ RhoFloor.Track85.Kinser.pos r a x m + r a ∧
    (↑m + 1) * RhoFloor.Track85.Kinser.neg r a x m ≤ (↑m + 2) * RhoFloor.Track85.Kinser.pos r a x m
RhoFloor.Track85.Kinser.ratio {α : Type} [SemilatticeSup α] (r : α → ℝ) (a : α) (x : ℕ → α)
  (p : RhoFloor.Track85.Kinser.Shannon r) (m : ℕ) (hp : 0 < RhoFloor.Track85.Kinser.pos r a x m) :
  RhoFloor.Track85.Kinser.neg r a x m / RhoFloor.Track85.Kinser.pos r a x m ≤ (↑m + 2) / (↑m + 1)
RhoFloor.Track85.Kinser.polymatroid {β : Type} [Lattice β] [OrderBot β] (f : β → ℝ) (hz : f ⊥ = 0) (hm : Monotone f)
  (hs : ∀ (b c : β), f (b ⊔ c) + f (b ⊓ c) ≤ f b + f c) : RhoFloor.Track85.Kinser.Shannon f
RhoFloor.Track85.Kinser.decay : Filter.Tendsto (fun m => (↑m + 2) / (↑m + 1)) Filter.atTop (nhds 1)
RhoFloor.Track85.Kinser.linear {F U : Type} [Field F] [AddCommGroup U] [Module F U] [FiniteDimensional F U]
  (a : Submodule F U) (x : ℕ → Submodule F U) (m : ℕ) :
  RhoFloor.Track85.Kinser.neg RhoFloor.Track85.Kinser.dim a x m ≤
    RhoFloor.Track85.Kinser.pos RhoFloor.Track85.Kinser.dim a x m
RhoFloor.Track85.disagreement_kernel {V I E F : Type} {G : RhoFloor.Track76.Ports V I E} {A : V → Type} [Field F]
  [(v : V) → AddCommGroup (A v)] [(v : V) → Module F (A v)] (C : G.LinearND A F) {K J : Type} (g : V → K)
  (keep : E → Prop) (part : RhoFloor.Track85.Boundary G g → J) (l r : J → K)
  (vis : ∀ (e : E), g (G.l e) ≠ g (G.r e) → keep e)
  (aligned :
    ∀ (e : RhoFloor.Track85.Boundary G g),
      g (G.l ↑e) = l (part e) ∧ g (G.r ↑e) = r (part e) ∨ g (G.l ↑e) = r (part e) ∧ g (G.r ↑e) = l (part e)) :
  (RhoFloor.Track85.discrepancy C g part l r).ker =
    (RhoFloor.Track85.defect C g keep ∘ₗ RhoFloor.Track85.distribute C g keep).ker
RhoFloor.Track85.bundle_identity {V I E F : Type} {G : RhoFloor.Track76.Ports V I E} {A : V → Type} [Field F]
  [(v : V) → AddCommGroup (A v)] [(v : V) → Module F (A v)] (C : G.LinearND A F) {K J : Type} (g : V → K)
  (keep : E → Prop) (part : RhoFloor.Track85.Boundary G g → J) (l r : J → K)
  (vis : ∀ (e : E), g (G.l e) ≠ g (G.r e) → keep e)
  (aligned :
    ∀ (e : RhoFloor.Track85.Boundary G g),
      g (G.l ↑e) = l (part e) ∧ g (G.r ↑e) = r (part e) ∨ g (G.l ↑e) = r (part e) ∧ g (G.r ↑e) = l (part e))
  [Fintype K] [Fintype E] [Fintype I] :
  ∑ k, Module.finrank F ↥(RhoFloor.Track85.LocalView C g keep k) =
    Module.finrank F ↥(RhoFloor.Track85.pack C g keep).range +
      Module.finrank F ↥(RhoFloor.Track85.discrepancy C g part l r).range
RhoFloor.Track85.bundle_bound {V I E F : Type} {G : RhoFloor.Track76.Ports V I E} {A : V → Type} [Field F]
  [(v : V) → AddCommGroup (A v)] [(v : V) → Module F (A v)] (C : G.LinearND A F) {K J : Type} (g : V → K)
  (keep : E → Prop) (part : RhoFloor.Track85.Boundary G g → J) (l r : J → K)
  (vis : ∀ (e : E), g (G.l e) ≠ g (G.r e) → keep e)
  (aligned :
    ∀ (e : RhoFloor.Track85.Boundary G g),
      g (G.l ↑e) = l (part e) ∧ g (G.r ↑e) = r (part e) ∨ g (G.l ↑e) = r (part e) ∧ g (G.r ↑e) = l (part e))
  [Fintype K] [Fintype E] [Fintype I] [Fintype J] [DecidableEq J] :
  ∑ k, Module.finrank F ↥(RhoFloor.Track85.LocalView C g keep k) ≤
    Module.finrank F ↥(RhoFloor.Track85.pack C g keep).range +
      ∑ j, Module.finrank F ↥(RhoFloor.Track85.bundle C g part j).range
RhoFloor.Track85.cut_markov {V I E F : Type} {G : RhoFloor.Track76.Ports V I E} {A : V → Type} [Field F]
  [(v : V) → AddCommGroup (A v)] [(v : V) → Module F (A v)] (C : G.LinearND A F) (keep : E → Prop) [Fintype E]
  [Fintype I] (s : V → Bool) (seen : ∀ (e : E), s (G.l e) ≠ s (G.r e) → keep e) :
  ∑ k, Module.finrank F ↥(RhoFloor.Track85.LocalView C s keep k) =
    Module.finrank F ↥(RhoFloor.Track85.pack C s keep).range +
      Module.finrank F ↥(RhoFloor.Track85.bundle C s (fun x => ()) ()).range
RhoFloor.Track85.full_rank {V I E F : Type} {G : RhoFloor.Track76.Ports V I E} {A : V → Type} [Field F]
  [(v : V) → AddCommGroup (A v)] [(v : V) → Module F (A v)] (C : G.LinearND A F) {K : Type} (g : V → K)
  (sep : ∀ (i : I), G.s i ≠ G.t i) :
  Module.finrank F ↥(RhoFloor.Track85.pack C g fun x => True).range = Module.finrank F ↥(RhoFloor.Track85.Trace C)
RhoFloor.Track85.Board.silent {P : RhoFloor.Track85.Board} {B M : ℕ} {A : ℕ → Type} {F : Type} [Field F]
  [(v : ℕ) → AddCommGroup (A v)] [(v : ℕ) → Module F (A v)] (C : (P.ports B M).LinearND A F) {m n : ℕ} {p : List ℕ}
  (ok : P.entails m n p = true) : RhoFloor.Track85.Board.quiet C m ≤ RhoFloor.Track85.Board.quiet C n
RhoFloor.Track85.Board.lower {P : RhoFloor.Track85.Board} {B M : ℕ} {A : ℕ → Type} {F : Type} [Field F]
  [(v : ℕ) → AddCommGroup (A v)] [(v : ℕ) → Module F (A v)] (C : (P.ports B M).LinearND A F) (m n : ℕ) (p : List ℕ)
  (ok : P.entails m n p = true) : RhoFloor.Track85.Board.score C n ≤ RhoFloor.Track85.Board.score C m
RhoFloor.Track85.Board.merge {P : RhoFloor.Track85.Board} {B M : ℕ} {A : ℕ → Type} {F : Type} [Field F]
  [(v : ℕ) → AddCommGroup (A v)] [(v : ℕ) → Module F (A v)] (C : (P.ports B M).LinearND A F) (a b u i : ℕ)
  (p q r : List ℕ) (ok : (P.entails (a ||| b) u p && P.entails a i q && P.entails b i r) = true) :
  RhoFloor.Track85.Board.score C u + RhoFloor.Track85.Board.score C i ≤
    RhoFloor.Track85.Board.score C a + RhoFloor.Track85.Board.score C b
RhoFloor.Track85.Board.independent {P : RhoFloor.Track85.Board} {B M : ℕ} {A : ℕ → Type} {F : Type} [Field F]
  [(v : ℕ) → AddCommGroup (A v)] [(v : ℕ) → Module F (A v)] (C : (P.ports B M).LinearND A F) (m k : ℕ)
  (ok : Fintype.card { i // P.hasD m i = true } = k) : k * B ≤ RhoFloor.Track85.Board.score C m
RhoFloor.Track85.Board.supply {P : RhoFloor.Track85.Board} {B M : ℕ} {A : ℕ → Type} {F : Type} [Field F]
  [(v : ℕ) → AddCommGroup (A v)] [(v : ℕ) → Module F (A v)] (C : (P.ports B M).LinearND A F) (m k : ℕ)
  (ok : Fintype.card { e // P.hasE m e = true } = k ∧ ∀ (i : P.Item), P.hasD m i = false) :
  RhoFloor.Track85.Board.score C m ≤ k * M
RhoFloor.Track85.Wall.track76 (h : RhoFloor.Track76.Rank 4) (n : ℕ) :
  RhoFloor.Track85.Wall.pos h ↑n - RhoFloor.Track85.Wall.neg h ↑n = RhoFloor.Track76.Matus.test h n 1 2 4 8
RhoFloor.Track85.Wall.value_link (h : RhoFloor.Track76.Rank 4) (f : RhoFloor.Track76.Rank 5) (n : ℕ)
  (agree : ∀ (i : BitVec 4), f (BitVec.setWidth 5 i) = h i) :
  RhoFloor.Track85.Wall.pos h ↑n - RhoFloor.Track85.Wall.neg h ↑n = RhoFloor.Track76.Matus.value f n
RhoFloor.Track85.Wall.fourteen (h : RhoFloor.Track76.Rank 4) (s : ℝ) (hz : h 0 = 0) :
  2 * RhoFloor.Track85.Wall.upper s * RhoFloor.Track85.Wall.pos h s -
      2 * RhoFloor.Track85.Wall.lower s * RhoFloor.Track85.Wall.neg h s =
    RhoFloor.Track85.Wall.certificate h s
RhoFloor.Track85.Wall.universal (h : RhoFloor.Track76.Rank 4) (s : ℝ) (p : RhoFloor.Track76.Poly h) (hs : 0 ≤ s) :
  RhoFloor.Track85.Wall.lower s * RhoFloor.Track85.Wall.neg h s ≤
    RhoFloor.Track85.Wall.upper s * RhoFloor.Track85.Wall.pos h s
RhoFloor.Track85.Wall.ceiling (s : ℝ) (hs : 0 ≤ s) :
  RhoFloor.Track85.Wall.upper s / RhoFloor.Track85.Wall.lower s ≤ 34 / 33
RhoFloor.Track85.Wall.ratio (h : RhoFloor.Track76.Rank 4) (s : ℝ) (p : RhoFloor.Track76.Poly h) (hs : 0 ≤ s)
  (hp : 0 < RhoFloor.Track85.Wall.pos h s) :
  RhoFloor.Track85.Wall.neg h s / RhoFloor.Track85.Wall.pos h s ≤
      RhoFloor.Track85.Wall.upper s / RhoFloor.Track85.Wall.lower s ∧
    RhoFloor.Track85.Wall.upper s / RhoFloor.Track85.Wall.lower s ≤ 34 / 33
RhoFloor.Track85.Wall.sharp :
  ∃ f,
    RhoFloor.Track76.Poly f ∧
      ∀ (t : ℝ),
        RhoFloor.Track85.Wall.pos f t = RhoFloor.Track85.Wall.lower t ∧
          RhoFloor.Track85.Wall.neg f t = RhoFloor.Track85.Wall.upper t
RhoFloor.Track85.Wall.decay :
  Filter.Tendsto (fun n => RhoFloor.Track85.Wall.upper ↑n / RhoFloor.Track85.Wall.lower ↑n) Filter.atTop (nhds 1)
RhoFloor.Track85.Boolean.conjunctions {d : ℕ} (f : RhoFloor.Track85.Boolean.Cube d → RhoFloor.Track85.Boolean.Cube d) :
  RhoFloor.Track85.Boolean.preserves f ↔
    ∀ (j : Fin d),
      (∀ (x : RhoFloor.Track85.Boolean.Cube d), j ∉ f x) ∨ ∃ s, ∀ (x : RhoFloor.Track85.Boolean.Cube d), j ∈ f x ↔ s ⊆ x
RhoFloor.Track85.Boolean.all_permutations {d : ℕ}
  (f : RhoFloor.Track85.Boolean.Cube d → RhoFloor.Track85.Boolean.Cube d) :
  RhoFloor.Track85.Boolean.preserves f ∧ Function.Bijective f ↔ ∃ p, f = RhoFloor.Track85.Boolean.relabel p
RhoFloor.Track85.Boolean.unrestricted_count (n : ℕ) :
  Nat.card { g // RhoFloor.Track85.Boolean.preserves g ∧ Function.Bijective g } = n.factorial
RhoFloor.Track85.Board.total {P : RhoFloor.Track85.Board} {B M : ℕ} {A : ℕ → Type} {F : Type} [Field F]
  [(v : ℕ) → AddCommGroup (A v)] [(v : ℕ) → Module F (A v)] (C : (P.ports B M).LinearND A F) (m : ℕ)
  (ok : (∀ (e : P.Wire), P.hasE m e = true) ∧ ∀ (i : P.Item), P.hasD m i = true) :
  RhoFloor.Track85.Board.score C m = Module.finrank F ↥(RhoFloor.Track85.Trace C)
RhoFloor.Track85.Board.boundary_card {P : RhoFloor.Track85.Board} {B M k : ℕ} (g : ℕ → Fin k) :
  Fintype.card (RhoFloor.Track85.Boundary (P.ports B M) g) = Fintype.card { e // P.between g e = true } * M
RhoFloor.Track85.Board.local_bound {P : RhoFloor.Track85.Board} {B M : ℕ} {A : ℕ → Type} {F : Type} [Field F]
  [(v : ℕ) → AddCommGroup (A v)] [(v : ℕ) → Module F (A v)] (C : (P.ports B M).LinearND A F) {k : ℕ} (g : ℕ → Fin k)
  (j : Fin k) (a z : ℕ) (ok : P.fits g j a z) :
  RhoFloor.Track85.Board.score C a ≤ Module.finrank F ↥(RhoFloor.Track85.LocalView C g (P.keep M z) j)
RhoFloor.Track85.Board.partition {P : RhoFloor.Track85.Board} {B M : ℕ} {A : ℕ → Type} {F : Type} [Field F]
  [(v : ℕ) → AddCommGroup (A v)] [(v : ℕ) → Module F (A v)] (C : (P.ports B M).LinearND A F) {k : ℕ} (g : ℕ → Fin k)
  (a : Fin k → ℕ) (z cost : ℕ)
  (ok :
    (∀ (j : Fin k), P.fits g j (a j) z) ∧
      Fintype.card { e // P.between g e = true } = cost ∧ ∀ (e : P.Wire), P.between g e = true → P.hasE z e = true) :
  ∑ j, RhoFloor.Track85.Board.score C (a j) ≤ RhoFloor.Track85.Board.score C z + cost * M
RhoFloor.Track85.petersen_bound {B M : ℕ} {A : ℕ → Type} {F : Type} [Field F] [(v : ℕ) → AddCommGroup (A v)]
  [(v : ℕ) → Module F (A v)] (C : (RhoFloor.Track85.petersen.ports B M).LinearND A F) : 8 * B ≤ 13 * M
RhoFloor.Track85.planar_bound {B M : ℕ} {A : ℕ → Type} {F : Type} [Field F] [(v : ℕ) → AddCommGroup (A v)]
  [(v : ℕ) → Module F (A v)] (C : (RhoFloor.Track85.planar.ports B M).LinearND A F) : 7 * B ≤ 8 * M
RhoFloor.Track85.plane_bound {B M : ℕ} {A : ℕ → Type} {F : Type} [Field F] [(v : ℕ) → AddCommGroup (A v)]
  [(v : ℕ) → Module F (A v)] (C : (RhoFloor.Track85.plane.ports B M).LinearND A F) : 171 * B ≤ 34 * M
RhoFloor.Track85.Bottleneck.acyclic {n : ℕ} (e : RhoFloor.Track85.Bottleneck.Link n) :
  (RhoFloor.Track85.Bottleneck.layers e).1 < (RhoFloor.Track85.Bottleneck.layers e).2
RhoFloor.Track85.Bottleneck.one_pass {n : ℕ} (x : RhoFloor.Track85.Bottleneck.MatrixBits n) (j : Fin n) :
  (RhoFloor.Track85.Bottleneck.encode x RhoFloor.Track85.Bottleneck.Link.neck =
      RhoFloor.Track85.Bottleneck.collect fun i =>
        RhoFloor.Track85.Bottleneck.encode x (RhoFloor.Track85.Bottleneck.Link.feed i)) ∧
    RhoFloor.Track85.Bottleneck.encode x (RhoFloor.Track85.Bottleneck.Link.fan j) =
      RhoFloor.Track85.Bottleneck.encode x RhoFloor.Track85.Bottleneck.Link.neck
RhoFloor.Track85.Bottleneck.recover {n : ℕ} (x : RhoFloor.Track85.Bottleneck.MatrixBits n) (i j : Fin n) :
  RhoFloor.Track85.Bottleneck.decode j (RhoFloor.Track85.Bottleneck.encode x (RhoFloor.Track85.Bottleneck.Link.fan j))
      (RhoFloor.Track85.Bottleneck.received x j) i =
    x i j
RhoFloor.Track85.Bottleneck.directed_upper {n : ℕ} {r : ℚ} (f : RhoFloor.Track85.Bottleneck.Directed n r) : ↑n * r ≤ 1
RhoFloor.Track85.Bottleneck.directed_exact {n : ℕ} (hn : 3 ≤ n) :
  Nonempty (RhoFloor.Track85.Bottleneck.Directed n (1 / ↑n)) ∧ ↑n * (1 / ↑n) = 1
RhoFloor.Track85.Bottleneck.undirected {n : ℕ} (hn : 3 ≤ n) :
  0 < RhoFloor.Track85.Bottleneck.detour n ∧
    (∀ (i : Fin n), RhoFloor.Track85.Bottleneck.diagonal i = RhoFloor.Track85.Bottleneck.sideRate n) ∧
      (∀ (i j : Fin n), i ≠ j → RhoFloor.Track85.Bottleneck.sideLoad i j = 1) ∧
        ↑n * RhoFloor.Track85.Bottleneck.sideRate n = (↑n * (↑n - 1) + 3) / (↑n + 2) ∧
          ↑n / 2 < ↑n * RhoFloor.Track85.Bottleneck.sideRate n
RhoFloor.Track85.heawood_rate {B M : ℕ} {A : ℕ → Type} {F : Type} [Field F] [(v : ℕ) → AddCommGroup (A v)]
  [(v : ℕ) → Module F (A v)] (C : (RhoFloor.Track85.heawood.ports B M).LinearND A F) (hp : 0 < M) :
  ↑B / ↑M ≤ 9 / 32 ∧ 9 / 32 < 9 / 28 ∧ 9 / 28 < 1 / 3
RhoFloor.Track85.plane_rate {B M : ℕ} {A : ℕ → Type} {F : Type} [Field F] [(v : ℕ) → AddCommGroup (A v)]
  [(v : ℕ) → Module F (A v)] (C : (RhoFloor.Track85.plane.ports B M).LinearND A F) (hp : 0 < M) :
  ↑B / ↑M ≤ 34 / 171 ∧ 34 / 171 < 1795 / 9018 ∧ 1795 / 9018 < 16 / 69
RhoFloor.Track85.tutte_rate {B M : ℕ} {A : ℕ → Type} {F : Type} [Field F] [(v : ℕ) → AddCommGroup (A v)]
  [(v : ℕ) → Module F (A v)] (C : (RhoFloor.Track85.tutte.ports B M).LinearND A F) (hp : 0 < M) :
  ↑B / ↑M ≤ 11 / 89 ∧ 11 / 89 < 81 / 652 ∧ 81 / 652 < 1 / 8
RhoFloor.Track85.petersen_rate {B M : ℕ} {A : ℕ → Type} {F : Type} [Field F] [(v : ℕ) → AddCommGroup (A v)]
  [(v : ℕ) → Module F (A v)] (C : (RhoFloor.Track85.petersen.ports B M).LinearND A F) (hp : 0 < M) :
  ↑B / ↑M ≤ 13 / 8 ∧ 13 / 8 < 48 / 29 ∧ 48 / 29 < 5 / 3
RhoFloor.Track85.contracted_rate {B M : ℕ} {A : ℕ → Type} {F : Type} [Field F] [(v : ℕ) → AddCommGroup (A v)]
  [(v : ℕ) → Module F (A v)] (C : (RhoFloor.Track85.contracted.ports B M).LinearND A F) (hp : 0 < M) :
  ↑B / ↑M ≤ 13 / 8 ∧ 13 / 8 < 48 / 29 ∧ 48 / 29 < 5 / 3
RhoFloor.Track85.planar_rate {B M : ℕ} {A : ℕ → Type} {F : Type} [Field F] [(v : ℕ) → AddCommGroup (A v)]
  [(v : ℕ) → Module F (A v)] (C : (RhoFloor.Track85.planar.ports B M).LinearND A F) (hp : 0 < M) :
  ↑B / ↑M ≤ 8 / 7 ∧ 16 / 14 = 8 / 7 ∧ 8 / 7 < 4 / 3
RhoFloor.Track85.tripartite_rate {B M : ℕ} {A : ℕ → Type} {F : Type} [Field F] [(v : ℕ) → AddCommGroup (A v)]
  [(v : ℕ) → Module F (A v)] (C : (RhoFloor.Track85.tripartite.ports B M).LinearND A F) (hp : 0 < M) :
  ↑B / ↑M ≤ 3 / 2 ∧ 6 / 4 = 3 / 2 ∧ 3 / 2 < 2
RhoFloor.Track85.chain {P : RhoFloor.Track85.Board} {B M : ℕ} (F : Type) (names : List (List RhoFloor.Track76.Arc))
  [NeZero P.pairs.length] [NeZero B] [NeZero P.edges.length] [NeZero M] (a : ℕ → P.Item × Fin B → F)
  (i : P.Item × Fin B)
  (matchWire :
    ∀ (e : P.Wire × Fin M),
      a (P.edges.get e.1).1 (RhoFloor.Track85.wireName P B names e) =
        a (P.edges.get e.1).2 (RhoFloor.Track85.wireName P B names e))
  (v : ℕ) (xs : List RhoFloor.Track85.Hop) (ok : RhoFloor.Track85.follows P B M names i v xs = true) :
  a v i = a (P.pairs.get i.1).2 i
RhoFloor.Track85.tripartite_attains (F : Type) [Field F] :
  Nonempty ((RhoFloor.Track85.tripartite.ports 6 4).LinearND (fun x => RhoFloor.Track85.tripartite.Item × Fin 6 → F) F)
RhoFloor.Track85.planar_attains (F : Type) [Field F] :
  Nonempty ((RhoFloor.Track85.planar.ports 16 14).LinearND (fun x => RhoFloor.Track85.planar.Item × Fin 16 → F) F)
RhoFloor.Track85.petersen_attains (F : Type) [Field F] :
  Nonempty ((RhoFloor.Track85.petersen.ports 26 16).LinearND (fun x => RhoFloor.Track85.petersen.Item × Fin 26 → F) F)
RhoFloor.Track85.contracted_attains (F : Type) [Field F] :
  Nonempty
    ((RhoFloor.Track85.contracted.ports 26 16).LinearND (fun x => RhoFloor.Track85.contracted.Item × Fin 26 → F) F)
RhoFloor.Track85.Board.rows {P : RhoFloor.Track85.Board} {B M : ℕ} {A : ℕ → Type} {F : Type} [Field F]
  [(v : ℕ) → AddCommGroup (A v)] [(v : ℕ) → Module F (A v)] (C : (P.ports B M).LinearND A F) :
  P.Rows B M (RhoFloor.Track85.Board.score C)
RhoFloor.Track85.Board.common {P : RhoFloor.Track85.Board} {B M : ℕ} {h : ℕ → ℕ} (R : P.Rows B M h) (a b u i k : ℕ)
  (p q r : List ℕ)
  (ok :
    (P.entails (a ||| b) u p && P.entails a i q && P.entails b i r) = true ∧
      Fintype.card { j // P.hasD i j = true } = k) :
  h u + k * B ≤ h a + h b
RhoFloor.Track85.tutte_bound {B M : ℕ} {A : ℕ → Type} {F : Type} [Field F] [(v : ℕ) → AddCommGroup (A v)]
  [(v : ℕ) → Module F (A v)] (C : (RhoFloor.Track85.tutte.ports B M).LinearND A F) : 178 * B ≤ 22 * M
RhoFloor.Track85.Window.circuit {n ctrl : ℕ} {α : ℚ} {K c : ℝ} {C : RhoFloor.Track71.BoolCircuit n ctrl}
  {enc : Fin n → Fin ctrl → Bool} (hn : 4 ≤ n) (ha : 0 < α) (net : RhoFloor.Track85.Window.atSize n α)
  (hc : C.ComputesShift enc) (lo : 1 / 2 < c) (hi : c < 1) (loss : ↑α ≤ K * Real.log ↑n ^ c) :
  0 < 1 - c ∧ 1 - c < 1 / 2 ∧ ↑n * Real.log ↑n ^ (1 - c) ≤ 8 * (Real.log 4 + Real.log 3) * K * ↑C.size
RhoFloor.Track85.Window.global {n : ℕ} {α : ℚ} (h : RhoFloor.Track77.ProductLiLi α) : RhoFloor.Track85.Window.atSize n α
RhoFloor.Track85.Window.ceiling {γ b : ℝ} (hb : 1 < b) (hg : 0 < γ) (h : γ ^ 2 ≤ b) : RhoFloor.Track77.flat γ b ≤ 1 / 2
RhoFloor.Track85.Window.tensor (r : ℕ) {N E b : ℝ} (hn : 0 < N) (he : 0 < E) :
  N ^ (r + 1) * ((↑r + 1) * b) / ((↑r + 1) * N ^ r * E) = N * b / E
```
