# Track 92 · Proof draft

The statements below follow the dependency order of the arguments. Each expandable block gives the full Lean signatures for that part, including implicit arguments. Names with no qualification in the exposition belong to RhoFloor.Track92. All natural-number masks have their least significant bit at index zero. A mask of vertices and a mask of edge or message labels play different roles.

## 1. Laws of one history

A board consists of indexed lists of undirected edges and ordered pairs of distinct terminals in the applications. The abstract definitions allow an arbitrary Track 85 board. Its vertices have natural number labels, and distinct list entries remain distinct resources. Index an edge by a wire and a demand by an item. A site is one of these two kinds of label. The two endpoints of a site are determined by its list entry.

For a vertex set S let T(S) be all incident wires, Z(S) the wires and items touching S, and ∂S the wires with exactly one endpoint in S. The augmented view Z(S) records the shared message label at either endpoint. A table h evaluates sets of sites in real units. Write H for the value of the whole set and k for the number of items.

The hypothesis Poly is normalization at the empty set, monotonicity and submodularity. Merge bounds the sum of a subset of a union and a subset of the intersection. Weaken compares increments when the conditioning data grow. Attach preserves a zero increment. Batch uses induction on a list to bound an increment by the sum of individual prices, given the stated cover and individual inequalities. A price may be charged repeatedly.

History adds exactly the following requirements to Poly.

* H = kB and every decidably selected set of items has value its cardinality times B.
* Every wire has value at most M.
* For every Boolean shore s, h(Z(s)) + h(Z(¬s)) ≤ H + h(∂s).
* For every coloring g of the vertices by a finite initial segment, the sum of the augmented color views costs at most H plus the sum of single-wire values on edges between different colors.

The binary inequality uses the **joint** crossing value. Its strength matters. Submodularity gives the opposite bound after adjoining the same a containing ∂s to both views. To see equality, charge a to each side, subtract the two overlaps of a with the sides, and apply submodularity again to those overlaps. Their union is a and their intersection contains ∂s. This proves component_split. Any common data d in both views then cost zero given a. If a already contains every item touching s, the opposite side together with a contains all messages and has value H. The s side can then replay every requested subset of its augmented view from a.

<details>
<summary>Lean statements in Track92History</summary>

```text
@RhoFloor.Track92.Poly.merge : ∀ {α : Type} {q : Set α → ℝ},
  RhoFloor.Track92.Poly q → ∀ {a b u i : Set α}, u ⊆ a ∪ b → i ⊆ a → i ⊆ b → q u + q i ≤ q a + q b
@RhoFloor.Track92.Poly.weaken : ∀ {α : Type} {q : Set α → ℝ},
  RhoFloor.Track92.Poly q → ∀ {a b c d : Set α}, a ⊆ b → a ⊆ c → d ⊆ b ∪ c → q d - q c ≤ q b - q a
@RhoFloor.Track92.Poly.attach : ∀ {α : Type} {q : Set α → ℝ},
  RhoFloor.Track92.Poly q → ∀ {a b c : Set α}, q (a ∪ b) ≤ q a → a ⊆ c → q (c ∪ b) ≤ q c
@RhoFloor.Track92.Poly.batch : ∀ {α : Type} {q : Set α → ℝ},
  RhoFloor.Track92.Poly q →
    ∀ {ι : Type} (l : List ι) (a : Set α) (b : ι → Set α) (f : ι → ℝ) (s : Set α),
      (∀ x ∈ s, x ∈ a ∨ ∃ i ∈ l, x ∈ b i) → (∀ i ∈ l, q (a ∪ b i) - q a ≤ f i) → q s - q a ≤ (List.map f l).sum
@RhoFloor.Track92.cut_recovery : ∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : RhoFloor.Track92.Table P},
  RhoFloor.Track92.History P B M h →
    ∀ (s : ℕ → Bool) {a : Set (RhoFloor.Track92.Site P)},
      RhoFloor.Track92.border P s ⊆ a →
        ∀ {d : Set (RhoFloor.Track92.Site P)},
          d ⊆ RhoFloor.Track92.zone P s → (d ⊆ RhoFloor.Track92.zone P fun i => !s i) → h (a ∪ d) ≤ h a
@RhoFloor.Track92.component_split : ∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : RhoFloor.Track92.Table P},
  RhoFloor.Track92.History P B M h →
    ∀ (s : ℕ → Bool) (a : Set (RhoFloor.Track92.Site P)),
      RhoFloor.Track92.border P s ⊆ a →
        h (a ∪ RhoFloor.Track92.zone P s) + h (a ∪ RhoFloor.Track92.zone P fun i => !s i) = h Set.univ + h a
@RhoFloor.Track92.replay : ∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : RhoFloor.Track92.Table P},
  RhoFloor.Track92.History P B M h →
    ∀ (s : ℕ → Bool) {a : Set (RhoFloor.Track92.Site P)},
      RhoFloor.Track92.border P s ⊆ a →
        (∀ (i : P.Item), RhoFloor.Track92.near s (P.pairs.get i) = true → Sum.inr i ∈ a) →
          ∀ {d : Set (RhoFloor.Track92.Site P)}, d ⊆ RhoFloor.Track92.zone P s → h (a ∪ d) ≤ h a
```

</details>

### 1.1. Causal Shannon execution

The labels in an arbitrary type α record the local variables. Their joint entropy q on sets satisfies Poly. A site represents a set of labels. Collect takes their union and preserves Poly by the two subset comparisons for unions and intersections. The execution starts with specified stores and empty physical transcripts. A local gate may append a set a only if q(store ∪ a) ≤ q(store). A send uses a listed edge in either direction, sends a subset of the sender's store, retains all prior data, and requires the receiver to hold the preceding edge transcript. Both endpoints continue to hold the entire transcript.

Induct on this finite Run. A gate cannot increase a containing pool. A within-color send is already known inside that color. For a crossing send, only the receiver's pool can increase, and the increase is bounded by the change in the edge transcript value because the receiver already knows its past. Summing gives partition_account. For a binary cut the receiver's side already contains the past of **all** crossing wires. Replacing the single-wire increment by the joint crossing increment gives binary_account.

Causal additionally requires the following data for real B and M.

* For every finite grouping of the initial stores, the sum of the grouped entropies is kB. Every selected set of full message labels has entropy its size times B.
* The history ends with the stated wire label sets, and each item label set is contained in both final endpoint stores.
* Each complete wire transcript has entropy at most M, counting both directions together.

Thus every augmented view lies in its final pool. One color bounds total entropy above by kB, and the joint messages attain it. The two accounting arguments give History. Fixed-order deterministic exact executions enter at this entropy formulation, with computation and decoding represented by local functional dependencies. A fixed correct random tape can be treated this way. The Lean input is the entropy and Run data themselves. There is no assumed price inequality, probability-space construction or assertion about variable expected costs.

<details>
<summary>Lean statements in Track92Causal</summary>

```text
@RhoFloor.Track92.collect_poly : ∀ {P : RhoFloor.Track85.Board} {α : Type} {q : Set α → ℝ},
  RhoFloor.Track92.Poly q →
    ∀ (f : RhoFloor.Track92.Site P → Set α), RhoFloor.Track92.Poly (q ∘ RhoFloor.Track92.collect f)
@RhoFloor.Track92.binary_account : ∀ {P : RhoFloor.Track85.Board} {α : Type} {q : Set α → ℝ} {init k : ℕ → Set α}
  {t : P.Wire → Set α},
  RhoFloor.Track92.Poly q →
    RhoFloor.Track92.Run P q init k t →
      ∀ (s : ℕ → Bool),
        (∀ (e : P.Wire), t e ⊆ k (P.edges.get e).1 ∧ t e ⊆ k (P.edges.get e).2) ∧
          q (RhoFloor.Track92.pool k s) + q (RhoFloor.Track92.pool k fun i => !s i) ≤
            q (RhoFloor.Track92.pool init s) + q (RhoFloor.Track92.pool init fun i => !s i) +
              q (RhoFloor.Track92.spanCut P t s)
@RhoFloor.Track92.partition_account : ∀ {P : RhoFloor.Track85.Board} {α : Type} {q : Set α → ℝ} {init k : ℕ → Set α}
  {t : P.Wire → Set α},
  RhoFloor.Track92.Poly q →
    RhoFloor.Track92.Run P q init k t →
      ∀ {n : ℕ} (g : ℕ → Fin n),
        ∑ j, q (RhoFloor.Track92.groupView g k j) ≤
          ∑ j, q (RhoFloor.Track92.groupView g init j) + RhoFloor.Track92.toll P g q t
@RhoFloor.Track92.causal_history : ∀ {P : RhoFloor.Track85.Board} {α : Type} {B M : ℝ}
  (C : RhoFloor.Track92.Causal P B M α), RhoFloor.Track92.History P B M (C.entropy ∘ RhoFloor.Track92.collect C.labels)
```

</details>

### 1.2. Matching-state codes over arbitrary fields

For natural B,M and a field K take the Track 76 matching-state structure on the Track 85 port expansion. There are B scalar positions per item and M per edge. Each state space is an additive commutative group and K-module. Source, destination and two port evaluations are linear. Every matching state agrees on all source and destination evaluations. A linear lift matches the edges and reads out the prescribed input. Local spaces may be infinite dimensional.

Pass to the trace of all matching states on wire positions and sources. Among the subsets of wire positions that can be pinned to zero while retaining surjective message projection, choose an inclusion-maximal subset z. The lift witnesses feasibility at the empty set. An ambiguity with zero message and nonzero entry e would let us subtract a multiple of that ambiguity from every trace so that e vanishes too. This contradicts maximality. With every wire and message coordinate zero, the trace itself vanishes. This proves bijectivity on the pinned trace.

Invert the projection. Its wire map has the Routing splice property. Given one input per color and agreement of the adjacent colors on each wire coordinate, realize the corresponding traces by states. Take at each vertex the state of its color. The pasted tuple matches, retains the local zero pins, and agrees on item coordinates by soundness. Uniqueness of the reduced trace now supplies one global input with these observations. The construction permits nonunique local states and a change of ranks from the original trace.

For a set of labels, observe the corresponding coordinates and zero the rest. Silence identifies its kernel. Inclusion reverses kernel containment. The kernel for a union is the intersection, and the sum of two kernels lies in the kernel for the intersection. Rank-nullity gives score_poly. Projection onto selected messages is surjective, and projection onto one edge has rank at most M.

For the price argument give each color an independent copy of the input space. Let f take the tuple of local observations and d measure the differences of the prescribed cut observations across their two colors. The observation codomains are their ranges, so f is surjective. The cover in the private charge lemma assigns every crossing wire to at least one such observation and compatible pair of colors. Splicing gives ker d ⊆ ker f + im(diagonal). Rank-nullity bounds the sum of local ranks by kB plus the sum of the cut ranks. Take a single whole cut for the binary statement and individual crossing wires for a general coloring. This produces routing_history and hence linear_history. No uniform distribution on K is required.

<details>
<summary>Lean statements in Track92Linear, Track92Rank</summary>

```text
@RhoFloor.Track92.trace_reduction : ∀ {P : RhoFloor.Track85.Board} {B M : ℕ} {K : Type} [inst : Field K] {A : ℕ → Type}
  [inst_1 : (v : ℕ) → AddCommGroup (A v)] [inst_2 : (v : ℕ) → Module K (A v)] (C : (P.ports B M).LinearND A K),
  ∃ z, Function.Bijective ⇑(RhoFloor.Track92.readOut C z)
@RhoFloor.Track92.linear_routing : ∀ {P : RhoFloor.Track85.Board} {B M : ℕ} {K : Type} [inst : Field K] {A : ℕ → Type}
  [inst_1 : (v : ℕ) → AddCommGroup (A v)] [inst_2 : (v : ℕ) → Module K (A v)] (C : (P.ports B M).LinearND A K),
  Nonempty (RhoFloor.Track92.Routing P B M K)
@RhoFloor.Track92.silence : ∀ {K : Type} [inst : Field K] {P : RhoFloor.Track85.Board} {B M : ℕ}
  (R : RhoFloor.Track92.Routing P B M K) (s : Set (RhoFloor.Track92.Site P)) (x : RhoFloor.Track92.Input P B K),
  x ∈ (RhoFloor.Track92.observe R s).ker ↔
    (∀ (e : P.Wire × Fin M), Sum.inl e.1 ∈ s → R.edge x e = 0) ∧ ∀ (i : P.Item × Fin B), Sum.inr i.1 ∈ s → x i = 0
@RhoFloor.Track92.score_poly : ∀ {K : Type} [inst : Field K] {P : RhoFloor.Track85.Board} {B M : ℕ}
  (R : RhoFloor.Track92.Routing P B M K), RhoFloor.Track92.Poly (RhoFloor.Track92.score R)
@RhoFloor.Track92.routing_history : ∀ {K : Type} [inst : Field K] {P : RhoFloor.Track85.Board} {B M : ℕ}
  (R : RhoFloor.Track92.Routing P B M K), RhoFloor.Track92.History P (↑B) (↑M) (RhoFloor.Track92.score R)
@RhoFloor.Track92.linear_history : ∀ {K : Type} [inst : Field K] {P : RhoFloor.Track85.Board} {B M : ℕ} {A : ℕ → Type}
  [inst_1 : (v : ℕ) → AddCommGroup (A v)] [inst_2 : (v : ℕ) → Module K (A v)] (C : (P.ports B M).LinearND A K),
  ∃ h, RhoFloor.Track92.History P (↑B) (↑M) h
```

</details>

### 1.3. Residuals, conditioning and decomposition

Write x(S) = H − h(Z(S)). A singleton cut recovers each item incident to a chosen endpoint when the two terminals differ. Batch recovery proves that under this distinctness condition x(S) = H − h(T(S)). The OR of masks corresponds to the union of augmented views. Thus for any u,v and R the quantity

    J(R,u,v) = x(R) − x(R ∪ {u}) − x(R ∪ {v}) + x(R ∪ {u,v})

is nonnegative. In the transcript interpretation this is the conditional mutual information of the two endpoint views given the R view. For an independent family of named items touching both masks, their joint entropy lower bounds the mutual information of the two views. The masks may overlap.

Adaptive is a list of item and conditioning-mask pairs. It must cover every item having both endpoints outside S, with every listed R contained in S. Apply batch to the full message set with base Z(S). An outside item uv has conditional cost at most its cost conditioned on Z(R). The latter is bounded by J because the same item belongs to both augmented endpoint views. The result is (D), x(S) ≤ Σ J(R,u,v). Taking exactly one entry per outside item gives arbitrary independent choices of R. The proof never uses monotonicity of conditional mutual information itself.

<details>
<summary>Lean statements in Track92Residual</summary>

```text
@RhoFloor.Track92.endpoint : ∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : RhoFloor.Track92.Table P},
  RhoFloor.Track92.History P B M h →
    ∀ (i : P.Item),
      (P.pairs.get i).1 ≠ (P.pairs.get i).2 →
        ∀ (s : ℕ → Bool),
          RhoFloor.Track92.near s (P.pairs.get i) = true →
            h (RhoFloor.Track92.star P s ∪ {Sum.inr i}) ≤ h (RhoFloor.Track92.star P s)
@RhoFloor.Track92.view_residual : ∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : RhoFloor.Track92.Table P},
  RhoFloor.Track92.History P B M h →
    (∀ (i : P.Item), (P.pairs.get i).1 ≠ (P.pairs.get i).2) →
      ∀ (m : ℕ), RhoFloor.Track92.residual h m = h Set.univ - h (RhoFloor.Track92.view P m)
RhoFloor.Track92.seen_union : ∀ (P : RhoFloor.Track85.Board) (a b : ℕ),
  RhoFloor.Track92.seen P (a ||| b) = RhoFloor.Track92.seen P a ∪ RhoFloor.Track92.seen P b
@RhoFloor.Track92.common_named : ∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : RhoFloor.Track92.Table P},
  RhoFloor.Track92.History P B M h →
    ∀ (a b : ℕ) (p : P.Item → Prop) [inst : DecidablePred p],
      (∀ (i : P.Item),
          p i →
            RhoFloor.Track92.near a.testBit (P.pairs.get i) = true ∧
              RhoFloor.Track92.near b.testBit (P.pairs.get i) = true) →
        RhoFloor.Track92.residual h a + RhoFloor.Track92.residual h b - RhoFloor.Track92.residual h (a ||| b) +
            (↑(Fintype.card { i // p i }) - ↑P.pairs.length) * B ≤
          0
@RhoFloor.Track92.cmi_nonneg : ∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : RhoFloor.Track92.Table P},
  RhoFloor.Track92.History P B M h → ∀ (r u v : ℕ), 0 ≤ RhoFloor.Track92.J (RhoFloor.Track92.residual h) r u v
@RhoFloor.Track92.adaptive_decoder : ∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : RhoFloor.Track92.Table P},
  RhoFloor.Track92.History P B M h →
    ∀ (s : ℕ) (l : List (P.Item × ℕ)),
      RhoFloor.Track92.Adaptive P s l →
        RhoFloor.Track92.residual h s ≤ (List.map (RhoFloor.Track92.asks P (RhoFloor.Track92.residual h)) l).sum
```

</details>

An isolated mask C has every boundary wire touching the current mask S. Whenever the specified mask n has augmented view Z(S) ∪ Z(¬C), component_split yields x(S) = x(S ∪ C) + x(n). With no internal demand in C the second contribution is zero. Once every item touches the current mask the residual vanishes. Pieces records these conditions recursively with n = V XOR C at each step and the final item cover. In particular the components remaining after deleting touched edges provide these conditions, taking V to contain all endpoints and listing components outside S. Isolated vertices already in S have zero contribution. Under the distinct-terminal hypothesis, component_sum gives the transcript identity

    H − h(T(S)) = Σ_C [H − h(T(V ∖ C))].

The formal input is a list with the stated separation and cover witnesses. Connectivity or a particular graph traversal is unnecessary. For partition_price, Fits requires each tested label to touch its assigned color and the number of crossing edges to equal the supplied cost. Apply monotonicity, History.partition and the M bound. The price before replacing individual edge entropies by M is the History law proved above.

## 2. Heawood

Label the shores by 1 through 7 interpreted as three-bit words. Store them at indices 0 through 6 and 7 through 13. Even parity of the bitwise intersection selects the 21 edges, odd parity the 28 ordered nonflags. The coordinate order is lexicographic. A change packs six-bit entries for the vertex map, wire and item permutations and their inverses. The kernel checks 336 distinct vertex maps, compatibility with both lists and the inverse witnesses. For the 146 representatives it checks that the bitwise union and ordinary sum of their image bitsets both equal the full 16,384-bit mask and that each represents itself. Equality of sum and union excludes overlap. This is the explicit orbit partition used here. An independent permutation enumeration reconstructs the group in the verifier.

A Symmetry needs compatible endpoints and actual permutations on wires and items. Transport pulls the table back along the induced site permutation. For symmetrize take all distinct valid tables of the form h precomposed with a map on subsets of the finite site set. The family contains h. Precomposition by any symmetry preserves this family and is injective, hence permutes it. Summing gives an invariant History with both B and M scaled by the same positive cardinal. This avoids any assumption that the original code has a symmetry. For orbit_step the supplied index must be in range and the recorded relabeling must agree at every site of the specified masks.

<details>
<summary>Lean statements in Track92Geometry, Track92Symmetry, Track92Views</summary>

```text
RhoFloor.Track92.heawood_geometry : RhoFloor.Track92.heawood.edges.length = 21 ∧
  RhoFloor.Track92.heawood.pairs.length = 28 ∧
    RhoFloor.Track92.changes.length = 336 ∧
      RhoFloor.Track92.representatives.length = 146 ∧
        ((List.range 335).all fun i =>
              decide ((RhoFloor.Track92.lookupChange i).vert < (RhoFloor.Track92.lookupChange (i + 1)).vert)) =
            true ∧
          ((List.range 49).all fun i =>
              have x := i / 7 + 1;
              have y := i % 7 + 1;
              have z := x &&& y;
              have odd := (z % 2 + z / 2 % 2 + z / 4) % 2;
              (if odd = 1 then RhoFloor.Track92.heawood.pairs else RhoFloor.Track92.heawood.edges).contains
                (x - 1, y + 6)) =
            true
RhoFloor.Track92.automorphisms : (RhoFloor.Track92.changes.all fun c => decide (RhoFloor.Track92.validChange c)) = true
RhoFloor.Track92.orbit_partition : RhoFloor.Track92.family RhoFloor.Track92.representatives = 1 <<< 16384 - 1 ∧
  RhoFloor.Track92.cover RhoFloor.Track92.representatives = 1 <<< 16384 - 1 ∧
    (RhoFloor.Track92.representatives.all fun m => (RhoFloor.Track92.orbitBits m).testBit m) = true
@RhoFloor.Track92.transport : ∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : RhoFloor.Track92.Table P},
  RhoFloor.Track92.History P B M h →
    ∀ (σ : RhoFloor.Track92.Symmetry P), RhoFloor.Track92.History P B M (h ∘ RhoFloor.Track92.relabel σ)
@RhoFloor.Track92.symmetrize : ∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : RhoFloor.Track92.Table P},
  RhoFloor.Track92.History P B M h →
    ∃ c q, 0 < c ∧ RhoFloor.Track92.History P (c * B) (c * M) q ∧ RhoFloor.Track92.Invariant P q
@RhoFloor.Track92.split_views : ∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : RhoFloor.Track92.Table P},
  RhoFloor.Track92.History P B M h →
    ∀ (m c n : ℕ),
      RhoFloor.Track92.Isolated P m c →
        (∀ (j : RhoFloor.Track92.Site P),
            RhoFloor.Track92.near n.testBit (RhoFloor.Track92.ends P j) =
              (RhoFloor.Track92.near m.testBit (RhoFloor.Track92.ends P j) ||
                RhoFloor.Track92.near (fun i => !c.testBit i) (RhoFloor.Track92.ends P j))) →
          RhoFloor.Track92.residual h m = RhoFloor.Track92.residual h (m ||| c) + RhoFloor.Track92.residual h n
@RhoFloor.Track92.no_inside : ∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : RhoFloor.Track92.Table P},
  RhoFloor.Track92.History P B M h →
    ∀ (m : ℕ),
      (∀ (i : P.Item), RhoFloor.Track92.near m.testBit (P.pairs.get i) = true) → RhoFloor.Track92.residual h m = 0
@RhoFloor.Track92.drop_island : ∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : RhoFloor.Track92.Table P},
  RhoFloor.Track92.History P B M h →
    ∀ (m c n : ℕ),
      (RhoFloor.Track92.Isolated P m c ∧
          n = m ||| c ∧ ∀ (i : P.Item), RhoFloor.Track92.near (fun j => !c.testBit j) (P.pairs.get i) = true) →
        RhoFloor.Track92.residual h m = RhoFloor.Track92.residual h n
@RhoFloor.Track92.partition_price : ∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : RhoFloor.Track92.Table P},
  RhoFloor.Track92.History P B M h →
    ∀ (k : ℕ) (colors ms : List ℕ) (cost : ℕ),
      RhoFloor.Track92.Fits P k colors ms cost →
        ∑ j, h (RhoFloor.Track92.seen P (ms[↑j]?.getD 0)) ≤ h Set.univ + ↑cost * M
@RhoFloor.Track92.orbit_step : ∀ {h : RhoFloor.Track92.Table RhoFloor.Track92.heawood},
  RhoFloor.Track92.Invariant RhoFloor.Track92.heawood h →
    ∀ (m n j : ℕ), RhoFloor.Track92.sameMask m n j → RhoFloor.Track92.residual h n = RhoFloor.Track92.residual h m
```

</details>

### 2.1. The three old-point deficits

The 146 coordinates use units of 1/256. Entry zero stores B = 72 and the empty-view entropy is zero. The full mask has value 2016. The finite lookup list only serves the displayed tests. Each lookup has a certified change to its representative. The verifier also reconstructs each index independently.

* The two component colorings have no differently colored edge outside the respective touched sets of 455 and 9091. Whenever a demand's colors differ, cut out the color of its first endpoint and apply cut_recovery. Batching and intersecting the two recovered families gives 26 common demands and the lower bound 26B. Here 455 OR 9091 is 9159. The three recorded values give 1929 + 1929 − 2016 = 1842, below 26 × 72 = 1872. The Lean exclusion requires only these three measurements and the indicated B.
* The Ingleton test uses A = 1, B′ = 14, C = 1792 and D = 2048. The unconditional mutual information is 260. The two conditional terms and I(C,D) are 10, 129 and 112. The excess is 9. This is an explicit numerical violation at this point.
* Given bit zero, the residual is 1488. The 24 outside endpoint pairs each cost 44. Their sum is 1056, leaving 432. Taking R = S = 1 for every such item in (D) yields a separate contradiction from precisely those normalized measurements.

The numeric equalities are in the common integer units. The two exclusions use the normalized real values. The old LP's historical optimality and all of its original feasibility rows are outside these statements.

<details>
<summary>Lean statements in Track92Point</summary>

```text
RhoFloor.Track92.point_keys : RhoFloor.Track92.point.length = 146 ∧
  RhoFloor.Track92.point[0]? = some 72 ∧
    RhoFloor.Track92.entry 16383 = 2016 ∧
      (RhoFloor.Track92.samples.all fun x =>
          decide (x.2.1 < 146) && decide (x.2.2 < 336) &&
            RhoFloor.Track92.images (RhoFloor.Track92.lookupChange x.2.2).vert x.1 ==
              RhoFloor.Track92.representatives[x.2.1]?.getD 16384) =
        true
RhoFloor.Track92.overlap_gap : RhoFloor.Track92.cutsOff 455 4298399381928996118212737 = true ∧
  RhoFloor.Track92.cutsOff 9091 4293603228470242859593857 = true ∧
    455 &&& 9091 ≠ 0 ∧
      RhoFloor.Track92.overlap.length = 26 ∧
        RhoFloor.Track92.pointCMI 455 9091 0 = 1842 ∧
          RhoFloor.Track92.overlap.length * 72 = 1872 ∧
            RhoFloor.Track92.pointCMI 455 9091 0 < RhoFloor.Track92.overlap.length * 72
RhoFloor.Track92.ingleton_gap : RhoFloor.Track92.pointCMI 1 14 0 = 260 ∧
  RhoFloor.Track92.pointCMI 1 14 1792 = 10 ∧
    RhoFloor.Track92.pointCMI 1 14 2048 = 129 ∧
      RhoFloor.Track92.pointCMI 1792 2048 0 = 112 ∧
        RhoFloor.Track92.pointCMI 1 14 0 =
          RhoFloor.Track92.pointCMI 1 14 1792 + RhoFloor.Track92.pointCMI 1 14 2048 +
              RhoFloor.Track92.pointCMI 1792 2048 0 +
            9
RhoFloor.Track92.singleton_gap : have outside :=
  List.filter (fun d => !RhoFloor.Track92.near (Nat.testBit 1) d) RhoFloor.Track92.heawood.pairs;
have cmi := List.map (fun d => RhoFloor.Track92.pointCMI (2 ^ d.1) (2 ^ d.2) 1) outside;
outside.length = 24 ∧
  (cmi.all fun x => x == 44) = true ∧
    RhoFloor.Track92.entry 16383 - RhoFloor.Track92.entry 1 = 1488 ∧
      cmi.sum = 1056 ∧ RhoFloor.Track92.entry 16383 - RhoFloor.Track92.entry 1 = cmi.sum + 432
@RhoFloor.Track92.overlap_law : ∀ {B M : ℝ} {h : RhoFloor.Track92.Table RhoFloor.Track92.heawood},
  RhoFloor.Track92.History RhoFloor.Track92.heawood B M h →
    h (RhoFloor.Track92.seen RhoFloor.Track92.heawood 9159) + 26 * B ≤
      h (RhoFloor.Track92.seen RhoFloor.Track92.heawood 455) + h (RhoFloor.Track92.seen RhoFloor.Track92.heawood 9091)
@RhoFloor.Track92.overlap_exclusion : ∀ {M : ℝ} {h : RhoFloor.Track92.Table RhoFloor.Track92.heawood},
  RhoFloor.Track92.History RhoFloor.Track92.heawood (72 / 256) M h →
    (∀ m ∈ [455, 9091, 9159],
        h (RhoFloor.Track92.seen RhoFloor.Track92.heawood m) = ↑(RhoFloor.Track92.entry m) / 256) →
      False
@RhoFloor.Track92.singleton_exclusion : ∀ {B M : ℝ} {h : RhoFloor.Track92.Table RhoFloor.Track92.heawood},
  RhoFloor.Track92.History RhoFloor.Track92.heawood B M h →
    RhoFloor.Track92.residual h 1 = 1488 / 256 →
      (∀ (i : RhoFloor.Track92.heawood.Item),
          RhoFloor.Track92.near (Nat.testBit 1) (RhoFloor.Track92.heawood.pairs.get i) = false →
            RhoFloor.Track92.asks RhoFloor.Track92.heawood (RhoFloor.Track92.residual h) (i, 1) = 44 / 256) →
        False
```

</details>

### 2.2. Exact sum

On a History, emptyX gives x(∅) = 28B. Under invariance apply the 369 private mask identities in Track92Reduce. Each needed equality uses a checked symmetry, deletion of a demand-free island, or their composition. The 47 private rows in Track92Heawood all have left side at most zero. They are combined in eight chunks and then summed.

| Kind | Count | Left side |
|---|---:|---|
| s | 25 | −J(R,u,v) |
| d | 18 | x(S) minus the sum in (D), skipping items touching S in list order |
| c | 3 | x(A) + x(C) − x(A ∪ C) + (h − 28)B for h common named items |
| partition | 1 | 112B − Σ x(P) − 12M for P in 138, 273, 1540, 6208, 8224 |

The three selected common families are incident at both tested sets and coincide with the shared forced families on these rows. The table below lists each multiplier and all integer parameters. For d the parameters are S and the successive conditioning masks, for s they are R,u,v and for c the two masks.

| Index | Multiplier | Kind | Parameters |
|---:|---:|---|---|
| 0 | 76161708 | d | 1935, 1287, 1159, 1543 |
| 1 | 6809124 | s | 131, 10, 11 |
| 2 | 83209476 | s | 395, 9, 10 |
| 3 | 7308504 | d | 395, 259, 131, 264, 3, 257, 136, 3, 130, 3, 11 |
| 4 | 33428038 | s | 3, 9, 10 |
| 5 | 139199760 | partition | fixed partition above |
| 6 | 214956 | d | 1935, 771, 643, 774 |
| 7 | 7308504 | s | 30, 7, 8 |
| 8 | 36467046 | d | 139, 9, 3, 3, 9, 3, 9, 9, 136, 3, 130, 9, 3, 128 |
| 9 | 14617008 | s | 403, 10, 11 |
| 10 | 81957288 | s | 131, 8, 10 |
| 11 | 24504984 | s | 405, 10, 13 |
| 12 | 9565542 | d | 3871, 3599, 3607 |
| 13 | 14617008 | s | 158, 8, 9 |
| 14 | 3743894 | d | 1419, 1160, 1288, 1033, 1282, 1034, 1153, 0 |
| 15 | 3654252 | s | 389, 3, 5 |
| 16 | 7301952 | s | 907, 4, 5 |
| 17 | 1675002 | d | 921, 129, 144, 528, 513, 129, 144, 513, 528 |
| 18 | 5408172 | d | 387, 259, 131, 386, 386, 385, 384, 386, 259, 257, 385, 131, 130, 3, 0 |
| 19 | 11607624 | s | 149, 8, 10 |
| 20 | 262780560 | s | 141, 8, 10 |
| 21 | 100738344 | s | 411, 10, 11 |
| 22 | 262780560 | s | 11, 7, 12 |
| 23 | 92449560 | s | 139, 8, 10 |
| 24 | 3609816 | d | 387, 3, 3, 384, 384, 384, 384, 384, 3, 387, 384, 3, 387, 3, 256 |
| 25 | 18271260 | s | 1431, 11, 13 |
| 26 | 82650582 | s | 3871, 7, 13 |
| 27 | 24361680 | d | 1935, 1799, 1671, 1799 |
| 28 | 14617008 | s | 414, 9, 11 |
| 29 | 17348520 | s | 171, 8, 10 |
| 30 | 127503516 | c | 130, 8208 |
| 31 | 233546544 | s | 397, 9, 10 |
| 32 | 36542520 | d | 1951, 1431, 1815 |
| 33 | 1950480 | d | 11, 11, 11, 3, 3, 11, 9, 11, 9, 11, 10, 11, 10, 10, 9, 3, 0 |
| 34 | 6269354 | c | 1, 10256 |
| 35 | 157043 | d | 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 |
| 36 | 1411410 | d | 139, 11, 3, 131, 9, 11, 137, 11, 136, 11, 130, 9, 3, 0 |
| 37 | 1074780 | d | 409, 409, 129, 144, 145, 145, 409, 129, 144, 145, 145 |
| 38 | 6233724 | d | 1483, 1482, 1481, 1482, 1475, 1481, 1475 |
| 39 | 174833148 | s | 170, 8, 10 |
| 40 | 226828308 | c | 3, 8704 |
| 41 | 19131084 | s | 1439, 9, 11 |
| 42 | 5481378 | d | 1419, 1282, 1153, 1288, 385, 1160, 386, 1032 |
| 43 | 3654252 | s | 414, 10, 11 |
| 44 | 14812 | d | 1419, 1290, 1161, 1290, 387, 1161, 387, 1024 |
| 45 | 3654252 | s | 406, 10, 13 |
| 46 | 147244860 | s | 411, 9, 10 |

All nonempty residual coefficients cancel. The remaining coefficients are 6,199,283,832 for B and −1,670,397,120 for M, exactly 168 times the target pair. Apply this to the invariant table, cancel the positive scale, and divide only when M > 0. This gives B/M ≤ 9942840/36900499 < 9/32, a bound for every realization. Achievability is open here.

<details>
<summary>Lean statements in Track92Reduce, Track92Heawood</summary>

```text
@RhoFloor.Track92.emptyX : ∀ {B M : ℝ} {h : RhoFloor.Track92.Table RhoFloor.Track92.heawood},
  RhoFloor.Track92.History RhoFloor.Track92.heawood B M h → RhoFloor.Track92.residual h 0 = 28 * B
@RhoFloor.Track92.heawood_integer : ∀ {B M : ℝ} {h : RhoFloor.Track92.Table RhoFloor.Track92.heawood},
  RhoFloor.Track92.History RhoFloor.Track92.heawood B M h →
    RhoFloor.Track92.Invariant RhoFloor.Track92.heawood h → 168 * (36900499 * B - 9942840 * M) ≤ 0
@RhoFloor.Track92.heawood_ceiling : ∀ {B M : ℝ} {h : RhoFloor.Track92.Table RhoFloor.Track92.heawood},
  RhoFloor.Track92.History RhoFloor.Track92.heawood B M h → 36900499 * B ≤ 9942840 * M
@RhoFloor.Track92.heawood_rate : ∀ {h : RhoFloor.Track92.Table RhoFloor.Track92.heawood} {B M : ℝ},
  0 < M →
    RhoFloor.Track92.History RhoFloor.Track92.heawood B M h → B / M ≤ 9942840 / 36900499 ∧ 9942840 / 36900499 < 9 / 32
```

</details>

## 3. Tutte–Coxeter

### 3.1. Transcript operations

For this part pack wires first and items second. OR means union and the bit test sub is inclusion. Write h(Y | F) for the difference h(F ∪ Y) − h(F). From submodularity we get antitonicity in F and subadditivity over two, three or four arguments. If F ∪ A ⊆ Z and A ⊆ Y then

    h(Y | Z) ≤ h(Y | F) − h(A | F).

Pure specifies a mask with no wires and a stated item count. Cut checks exact boundary wires, absence of items in the wire mask, separated items in the other mask, and a wire count. Together these imply the conditional cut price by common recovery and the capacity bound. Island requires the known mask to contain the boundary and all touching messages of a shore, and each requested site to be known or touch the shore. Replay then recovers the requested mask. Stars requires every edge touching selected vertices to be known, with every item either known or incident to a selected vertex with unequal terminals. The endpoint argument gives full value.

<details>
<summary>Lean statements in Track92Masks</summary>

```text
RhoFloor.Track92.bag_join : ∀ (P : RhoFloor.Track85.Board) (a b : ℕ),
  RhoFloor.Track92.bag P (a ||| b) = RhoFloor.Track92.bag P a ∪ RhoFloor.Track92.bag P b
@RhoFloor.Track92.bag_le : ∀ {P : RhoFloor.Track85.Board} {a b : ℕ},
  RhoFloor.Track92.sub a b = true → RhoFloor.Track92.bag P a ⊆ RhoFloor.Track92.bag P b
@RhoFloor.Track92.mask_mono : ∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : RhoFloor.Track92.Table P},
  RhoFloor.Track92.History P B M h →
    ∀ {a b : ℕ}, RhoFloor.Track92.sub a b = true → RhoFloor.Track92.val h a ≤ RhoFloor.Track92.val h b
@RhoFloor.Track92.cost_weaken : ∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : RhoFloor.Track92.Table P},
  RhoFloor.Track92.History P B M h →
    ∀ (y f a z : ℕ),
      RhoFloor.Track92.sub (f ||| a) z = true →
        RhoFloor.Track92.sub a y = true →
          RhoFloor.Track92.cost h y z ≤ RhoFloor.Track92.cost h y f - RhoFloor.Track92.cost h a f
@RhoFloor.Track92.cost_antitone : ∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : RhoFloor.Track92.Table P},
  RhoFloor.Track92.History P B M h →
    ∀ (y f z : ℕ), RhoFloor.Track92.sub f z = true → RhoFloor.Track92.cost h y z ≤ RhoFloor.Track92.cost h y f
@RhoFloor.Track92.cost_two : ∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : RhoFloor.Track92.Table P},
  RhoFloor.Track92.History P B M h →
    ∀ (x y z : ℕ), RhoFloor.Track92.cost h (x ||| y) z ≤ RhoFloor.Track92.cost h x z + RhoFloor.Track92.cost h y z
@RhoFloor.Track92.cost_three : ∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : RhoFloor.Track92.Table P},
  RhoFloor.Track92.History P B M h →
    ∀ (a b c z : ℕ),
      RhoFloor.Track92.cost h (a ||| b ||| c) z ≤
        RhoFloor.Track92.cost h a z + RhoFloor.Track92.cost h b z + RhoFloor.Track92.cost h c z
@RhoFloor.Track92.cost_four : ∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : RhoFloor.Track92.Table P},
  RhoFloor.Track92.History P B M h →
    ∀ (a b c d z : ℕ),
      RhoFloor.Track92.cost h (a ||| b ||| c ||| d) z ≤
        RhoFloor.Track92.cost h a z + RhoFloor.Track92.cost h b z + RhoFloor.Track92.cost h c z +
          RhoFloor.Track92.cost h d z
@RhoFloor.Track92.pure_count : ∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : RhoFloor.Track92.Table P},
  RhoFloor.Track92.History P B M h → ∀ (m k : ℕ), RhoFloor.Track92.Pure P m k → RhoFloor.Track92.val h m = ↑k * B
@RhoFloor.Track92.cut_price : ∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : RhoFloor.Track92.Table P},
  RhoFloor.Track92.History P B M h →
    ∀ (s y f k l : ℕ),
      RhoFloor.Track92.Cut P s y f k → RhoFloor.Track92.Pure P f l → RhoFloor.Track92.cost h y f ≤ ↑k * M - ↑l * B
@RhoFloor.Track92.island_replay : ∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : RhoFloor.Track92.Table P},
  RhoFloor.Track92.History P B M h →
    ∀ (s a k : ℕ), RhoFloor.Track92.Island P s a k → RhoFloor.Track92.val h (a ||| k) ≤ RhoFloor.Track92.val h a
@RhoFloor.Track92.stars_total : ∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : RhoFloor.Track92.Table P},
  RhoFloor.Track92.History P B M h →
    ∀ (u a : ℕ), RhoFloor.Track92.Stars P u a → RhoFloor.Track92.val h a = ↑P.pairs.length * B
```

</details>

### 3.2. Board checks

Use the 15 duads of six symbols and 15 perfect matchings of these duads. Each matching has three duads whose union covers the six symbols. Incidence gives 45 edges. The 120 demands are intersecting duad pairs or disjoint matching pairs. The Lean tables have matching-major edge order and lexicographic pair order. Write Yᵢ for the nine boundary wires of chart i and Fᵢ for its 72 separated items. The verifier reconstructs the ten shores by trying six duads and placing each matching by majority. The kernel checks the listed cuts directly. Every edge is in two charts and every chart pair meets in a single edge eᵢⱼ.

Enumerating the 210 four-subsets gives exactly 30 special quartets Q with incomplete item coverage. For each, Z = ⋃ Fᵢ contains 116 items. Both the union and sum of missing masks give the full item mask. Thus the four-item complements partition the 120 items. Write K for the six pairwise overlaps and Aᵢ = Yᵢ ∩ K for each three-edge internal incidence.

For each quartet the predicate Good records the pure count for Z, four MemberCheck, six PairCheck and three Stars certificates. A member must be a valid cut with the above counts, Fᵢ ⊆ Z, Fᵢ ∪ Aᵢ ⊆ Z ∪ K, Aᵢ ⊆ Yᵢ and Aᵢ equal to the union of its three pair overlaps. Each pair has the Island witness given Z and its two cuts, plus the subset conditions for both orders of revealing the cuts. Stars is checked on the complete union with Z and on the two selected star covers with Z. In each of the 180 pair instances only one K edge is absent from the two cuts. The verifier independently finds its component after deletion and confirms it contains no free terminal. The kernel needs just the certified boundary and known-item properties.

For all sixteen endpoint choices per Q the star consists of twelve distinct edges covered by the quartet and disjoint from K. Exactly two choices have all four chart intersections in the internal incidence list. The 120 internal incidences are distinct. In the smallest indexed quartet the missing pairs are (1,5), (2,6), (3,7), (4,8), and one selects all the first or all the second endpoints.

<details>
<summary>Lean statements in Track92Incidence, Track92Quartets</summary>

```text
RhoFloor.Track92.incidence_geometry : RhoFloor.Track92.duads.length = 15 ∧
  RhoFloor.Track92.matchings.length = 15 ∧
    RhoFloor.Track92.duads.Nodup ∧
      RhoFloor.Track92.matchings.Nodup ∧
        (RhoFloor.Track92.duads.all fun m => (RhoFloor.Track92.membersOf 6 m).length == 2) = true ∧
          (RhoFloor.Track92.matchings.all fun m =>
                (RhoFloor.Track92.membersOf 15 m).length == 3 &&
                  RhoFloor.Track92.totalMask
                      (List.map (fun j => RhoFloor.Track92.duads[j]?.getD 0) (RhoFloor.Track92.membersOf 15 m)) ==
                    63) =
              true ∧
            RhoFloor.Track92.incidence = RhoFloor.Track92.tutte.edges ∧
              RhoFloor.Track92.tutte.edges.length = 45 ∧
                RhoFloor.Track92.pairLabels RhoFloor.Track92.duads 0 false ++
                      RhoFloor.Track92.pairLabels RhoFloor.Track92.matchings 15 true =
                    RhoFloor.Track92.tutte.pairs ∧
                  RhoFloor.Track92.tutte.pairs.length = 120
RhoFloor.Track92.special_quartets : RhoFloor.Track92.charts.length = 10 ∧
  RhoFloor.Track92.charts.Nodup ∧
    ((List.range 45).all fun e => List.countP (fun c => c.y.testBit e) RhoFloor.Track92.charts == 2) = true ∧
      (RhoFloor.Track92.charts.all fun a =>
            RhoFloor.Track92.charts.all fun b =>
              a == b || (RhoFloor.Track92.membersOf 45 (RhoFloor.Track92.shared a b)).length == 1) =
          true ∧
        RhoFloor.Track92.fourLists.length = 210 ∧
          RhoFloor.Track92.quartets.length = 30 ∧
            List.filter
                  (fun l => RhoFloor.Track92.totalMask (List.map RhoFloor.Track92.Chart.f l) != RhoFloor.Track92.whole)
                  RhoFloor.Track92.fourLists =
                List.map RhoFloor.Track92.Quartet.members RhoFloor.Track92.quartets ∧
              (RhoFloor.Track92.quartets.all fun q =>
                    (RhoFloor.Track92.membersOf 165 (RhoFloor.Track92.missing q)).length == 4 &&
                      (RhoFloor.Track92.membersOf 45 q.core).length == 6) =
                  true ∧
                RhoFloor.Track92.totalMask (List.map RhoFloor.Track92.missing RhoFloor.Track92.quartets) =
                    RhoFloor.Track92.whole ∧
                  (List.map RhoFloor.Track92.missing RhoFloor.Track92.quartets).sum = RhoFloor.Track92.whole
RhoFloor.Track92.endpoint_choices : RhoFloor.Track92.quartets.all RhoFloor.Track92.endpointCheck = true ∧
  (List.flatMap RhoFloor.Track92.inner RhoFloor.Track92.quartets).length = 120 ∧
    ((List.flatMap RhoFloor.Track92.inner RhoFloor.Track92.quartets).all fun p =>
          (RhoFloor.Track92.membersOf 45 p.2).length == 3) =
        true ∧
      (List.flatMap RhoFloor.Track92.inner RhoFloor.Track92.quartets).Nodup
RhoFloor.Track92.board_replay : (RhoFloor.Track92.quartets.all fun q => decide (RhoFloor.Track92.Good q)) = true
```

</details>

### 3.3. The inequalities

For fixed Q let Rᵢ = h(Yᵢ | Fᵢ), Lᵢ = h(Aᵢ | Fᵢ), Wᵢⱼ = h(eᵢⱼ | Fᵢ), κ_Q = h(K | Z) and Pᵢⱼ = h(Yᵢ ∪ Yⱼ | Z). Let R and L denote sums over the four members here, and W the sum over twelve ordered pairs. The ledger sums the indicated conditional values without dividing.

* Full star recovery gives h(Z ∪ ⋃ Yᵢ) = 120B, hence 4B ≤ R ≤ 4(9M − 72B). This alone yields 73B ≤ 9M.
* Each selected star costs at least 4B even charged as four separate triples conditioned only on their own Fᵢ. Sorting proves that the multiset of the resulting 240 incidences equals two copies of the 120 internal incidences. This is a List.Perm equality, so it applies to any table. Summing the 60 star lower bounds gives Σ_Q L ≥ 120B. Within Q subadditivity gives L ≤ W.
* Revealing K first saves at least Lᵢ on chart i. Thus 4B − κ_Q ≤ R − L.
* In each order of a pair, the second cut saves the shared edge. Adding the two orders gives 2Pᵢⱼ + Wᵢⱼ + Wⱼᵢ ≤ 2(Rᵢ + Rⱼ). Given Z, each pair recovers K. Applying submodularity to this pair and its complement with K adjoined gives 4B + κ_Q ≤ Pᵢⱼ + Pₖₗ. The three complementary splittings give 6(4B + κ_Q) + W ≤ 6R.

Equivalently write r and ℓ for the means per member, w for the mean per ordered pair and κ for the mean per quartet. Then ℓ ≥ B, 3w ≥ ℓ, 4B − κ ≤ 4(r − ℓ), and 2r − w ≥ κ + (4B − κ)/2. Adding the last two rearranged lower bounds on r yields r ≥ B + 7ℓ/12. The integer-scaled proof instead sums 7L ≤ 432M − 3504B and applies the 120B ledger bound. We conclude 883B ≤ 108M, hence B/M ≤ 108/883 < 11/89 for M > 0.

<details>
<summary>Lean statements in Track92Pairs, Track92Tutte</summary>

```text
RhoFloor.Track92.double_cover : (List.flatMap RhoFloor.Track92.outer RhoFloor.Track92.quartets).Perm
  (List.flatMap RhoFloor.Track92.inner RhoFloor.Track92.quartets ++
    List.flatMap RhoFloor.Track92.inner RhoFloor.Track92.quartets)
@RhoFloor.Track92.member_bounds : ∀ {B M : ℝ} {h : RhoFloor.Track92.Table RhoFloor.Track92.tutte},
  RhoFloor.Track92.History RhoFloor.Track92.tutte B M h →
    ∀ {z k : ℕ} {a b c d : RhoFloor.Track92.Chart},
      RhoFloor.Track92.MemberCheck z k a b c d →
        RhoFloor.Track92.R h a ≤ 9 * M - 72 * B ∧
          RhoFloor.Track92.cost h a.y (z ||| k) ≤ RhoFloor.Track92.R h a - RhoFloor.Track92.L h k a ∧
            RhoFloor.Track92.L h k a ≤ RhoFloor.Track92.W h a b + RhoFloor.Track92.W h a c + RhoFloor.Track92.W h a d
@RhoFloor.Track92.pair_bounds : ∀ {B M : ℝ} {h : RhoFloor.Track92.Table RhoFloor.Track92.tutte},
  RhoFloor.Track92.History RhoFloor.Track92.tutte B M h →
    ∀ {z k s : ℕ} {a b : RhoFloor.Track92.Chart},
      RhoFloor.Track92.PairCheck z k a b s →
        2 * RhoFloor.Track92.pairCost h z a b + RhoFloor.Track92.W h a b + RhoFloor.Track92.W h b a ≤
            2 * (RhoFloor.Track92.R h a + RhoFloor.Track92.R h b) ∧
          RhoFloor.Track92.val h (z ||| a.y ||| b.y ||| k) ≤ RhoFloor.Track92.val h (z ||| a.y ||| b.y)
@RhoFloor.Track92.pair_floor : ∀ {B M : ℝ} {h : RhoFloor.Track92.Table RhoFloor.Track92.tutte},
  RhoFloor.Track92.History RhoFloor.Track92.tutte B M h →
    ∀ {z k : ℕ} {a b c d : RhoFloor.Track92.Chart},
      RhoFloor.Track92.val h (z ||| a.y ||| b.y ||| k) ≤ RhoFloor.Track92.val h (z ||| a.y ||| b.y) →
        RhoFloor.Track92.val h (z ||| c.y ||| d.y ||| k) ≤ RhoFloor.Track92.val h (z ||| c.y ||| d.y) →
          RhoFloor.Track92.val h (z ||| (a.y ||| b.y ||| c.y ||| d.y)) = 120 * B →
            RhoFloor.Track92.val h z = 116 * B →
              4 * B + RhoFloor.Track92.cost h k z ≤
                RhoFloor.Track92.pairCost h z a b + RhoFloor.Track92.pairCost h z c d
@RhoFloor.Track92.star_charge : ∀ {B M : ℝ} {h : RhoFloor.Track92.Table RhoFloor.Track92.tutte},
  RhoFloor.Track92.History RhoFloor.Track92.tutte B M h →
    ∀ (q : RhoFloor.Track92.Quartet) (w u : ℕ),
      RhoFloor.Track92.Good q →
        RhoFloor.Track92.Stars RhoFloor.Track92.tutte u
            (q.z ||| (q.a.y &&& w ||| q.b.y &&& w ||| q.c.y &&& w ||| q.d.y &&& w)) →
          4 * B ≤ RhoFloor.Track92.ledger h (RhoFloor.Track92.triples q w)
@RhoFloor.Track92.both_stars : ∀ {B M : ℝ} {h : RhoFloor.Track92.Table RhoFloor.Track92.tutte},
  RhoFloor.Track92.History RhoFloor.Track92.tutte B M h →
    ∀ (q : RhoFloor.Track92.Quartet),
      RhoFloor.Track92.Good q → 8 * B ≤ RhoFloor.Track92.ledger h (RhoFloor.Track92.outer q)
@RhoFloor.Track92.quartet_estimates : ∀ {B M : ℝ} {h : RhoFloor.Track92.Table RhoFloor.Track92.tutte},
  RhoFloor.Track92.History RhoFloor.Track92.tutte B M h →
    ∀ (q : RhoFloor.Track92.Quartet),
      RhoFloor.Track92.Good q →
        RhoFloor.Track92.sumR h q ≤ 4 * (9 * M - 72 * B) ∧
          RhoFloor.Track92.ledger h (RhoFloor.Track92.inner q) ≤ RhoFloor.Track92.sumW h q ∧
            4 * B - RhoFloor.Track92.cost h q.core q.z ≤
                RhoFloor.Track92.sumR h q - RhoFloor.Track92.ledger h (RhoFloor.Track92.inner q) ∧
              6 * (4 * B + RhoFloor.Track92.cost h q.core q.z) + RhoFloor.Track92.sumW h q ≤
                  6 * RhoFloor.Track92.sumR h q ∧
                4 * B ≤ RhoFloor.Track92.sumR h q
@RhoFloor.Track92.tutte_first : ∀ {B M : ℝ} {h : RhoFloor.Track92.Table RhoFloor.Track92.tutte},
  RhoFloor.Track92.History RhoFloor.Track92.tutte B M h → 73 * B ≤ 9 * M
RhoFloor.Track92.ledger_flat : ∀ (h : RhoFloor.Track92.Table RhoFloor.Track92.tutte)
  (f : RhoFloor.Track92.Quartet → List (ℕ × ℕ)) (l : List RhoFloor.Track92.Quartet),
  (List.map (fun q => RhoFloor.Track92.ledger h (f q)) l).sum = RhoFloor.Track92.ledger h (List.flatMap f l)
@RhoFloor.Track92.triple_lower : ∀ {B M : ℝ} {h : RhoFloor.Track92.Table RhoFloor.Track92.tutte},
  RhoFloor.Track92.History RhoFloor.Track92.tutte B M h →
    120 * B ≤ RhoFloor.Track92.ledger h (List.flatMap RhoFloor.Track92.inner RhoFloor.Track92.quartets)
@RhoFloor.Track92.tutte_ceiling : ∀ {B M : ℝ} {h : RhoFloor.Track92.Table RhoFloor.Track92.tutte},
  RhoFloor.Track92.History RhoFloor.Track92.tutte B M h → 883 * B ≤ 108 * M
@RhoFloor.Track92.tutte_rate : ∀ {B M : ℝ} {h : RhoFloor.Track92.Table RhoFloor.Track92.tutte},
  RhoFloor.Track92.History RhoFloor.Track92.tutte B M h → 0 < M → B / M ≤ 108 / 883 ∧ 108 / 883 < 11 / 89
```

</details>

### 3.4. The two shores and operational corollaries

For the complete bipartite graph with shores {0,1} and {2,3,4}, take the four within-shore pairs. Each whole shore sees every wire. Joining the singleton views on the first shore charges the common item 01. On the other shore first join 2 and 3, then 4, charging one then two common items. Together the five singleton values are at least 2H + 4B = 12B. Partition price gives at most H + 6M = 4B + 6M. It follows that 4B ≤ 3M. The six direct specializations on the three boards apply causal_history or linear_history, with natural capacities cast to reals and back for the latter. None of these integer-scaled conclusions divides by M.

<details>
<summary>Lean statements in Track92Cages</summary>

```text
@RhoFloor.Track92.component_sum : ∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : RhoFloor.Track92.Table P},
  RhoFloor.Track92.History P B M h →
    (∀ (i : P.Item), (P.pairs.get i).1 ≠ (P.pairs.get i).2) →
      ∀ (v m : ℕ) (cs : List ℕ),
        RhoFloor.Track92.Pieces P v m cs →
          h Set.univ - h (RhoFloor.Track92.view P m) =
            (List.map (fun c => h Set.univ - h (RhoFloor.Track92.view P (v ^^^ c))) cs).sum
@RhoFloor.Track92.two_shores : ∀ {B M : ℝ} {h : RhoFloor.Track92.Table RhoFloor.Track92.biclique},
  RhoFloor.Track92.History RhoFloor.Track92.biclique B M h → 4 * B ≤ 3 * M
@RhoFloor.Track92.heawood_shannon : ∀ {B M : ℝ} {α : Type} (C : RhoFloor.Track92.Causal RhoFloor.Track92.heawood B M α),
  36900499 * B ≤ 9942840 * M
@RhoFloor.Track92.tutte_shannon : ∀ {B M : ℝ} {α : Type} (C : RhoFloor.Track92.Causal RhoFloor.Track92.tutte B M α),
  883 * B ≤ 108 * M
@RhoFloor.Track92.biclique_shannon : ∀ {B M : ℝ} {α : Type}
  (C : RhoFloor.Track92.Causal RhoFloor.Track92.biclique B M α), 4 * B ≤ 3 * M
@RhoFloor.Track92.heawood_linear : ∀ {b m : ℕ} {K : Type} [inst : Field K] {D : ℕ → Type}
  [inst_1 : (v : ℕ) → AddCommGroup (D v)] [inst_2 : (v : ℕ) → Module K (D v)]
  (C : (RhoFloor.Track92.heawood.ports b m).LinearND D K), 36900499 * b ≤ 9942840 * m
@RhoFloor.Track92.tutte_linear : ∀ {b m : ℕ} {K : Type} [inst : Field K] {D : ℕ → Type}
  [inst_1 : (v : ℕ) → AddCommGroup (D v)] [inst_2 : (v : ℕ) → Module K (D v)]
  (C : (RhoFloor.Track92.tutte.ports b m).LinearND D K), 883 * b ≤ 108 * m
@RhoFloor.Track92.biclique_linear : ∀ {b m : ℕ} {K : Type} [inst : Field K] {D : ℕ → Type}
  [inst_1 : (v : ℕ) → AddCommGroup (D v)] [inst_2 : (v : ℕ) → Module K (D v)]
  (C : (RhoFloor.Track92.biclique.ports b m).LinearND D K), 4 * b ≤ 3 * m
```

</details>

## 4. Directed common-field separation

### 4.1. The row-space contract

The two acyclic components F and N have separate independent source triples a,b,c. In each component the gateway to a splitter has capacity M per source. Other bottlenecks carry U,V,W,S, each of dimension at most M. Copies can be sent to each listed consumer on its own M-slot arc. Sources are the three coordinate subspaces A,B₀,C of (K^B)³. A row subspace describes the span of the packet's linear forms. A linear computation is exactly containment in the sum of the parent spaces, and a linear recovery is containment of the requested axis in the observations. One can transmit any basis of a row space of dimension at most M with zero padding. This is the reduced DAG representation used by BoardCode. Gateway capacity gives B ≤ M. Since all three inputs are available to S, it needs no additional parent restriction.

| Board | Additional parent conditions | Receiver observations and outputs |
|---|---|---|
| Both | U ⊆ A + B₀, V ⊆ A + C | S,W recover a. S,V recover b. S,U recover c. |
| F | W ⊆ U + V | W,c recover b. U,a recover b. V,a recover c. |
| N | W ⊆ B₀ + C | U,V,W together span all three sources. |

The space lemmas use finite-dimensional rank on the row space over any field K. Separate supports give the three coordinate omissions. In an arbitrary finite-dimensional module, D ⊆ S + P and D ∩ P = 0 imply dim(S ∩ (D + P)) ≥ dim D by modularity. Intersect the two subspaces of S supplied by the b and c decoders. Their intersection D, called middle, has dimension at least 2B − dim S. Each (a,b,c) there restricts to (a,b,0) in U and (a,0,c) in V.

<details>
<summary>Lean statements in Track92Spaces</summary>

```text
RhoFloor.Track92.axes : ∀ (K : Type) [inst : Field K] (B : ℕ),
  Module.finrank K ↥(RhoFloor.Track92.A K B) = B ∧
    Module.finrank K ↥(RhoFloor.Track92.B₀ K B) = B ∧
      Module.finrank K ↥(RhoFloor.Track92.C K B) = B ∧
        Module.finrank K (RhoFloor.Track92.Row K B) = 3 * B ∧
          RhoFloor.Track92.A K B ⊔ RhoFloor.Track92.B₀ K B ⊔ RhoFloor.Track92.C K B = ⊤
@RhoFloor.Track92.omit_c : ∀ {K : Type} [inst : Field K] {B : ℕ} {x : RhoFloor.Track92.Row K B},
  x ∈ RhoFloor.Track92.A K B ⊔ RhoFloor.Track92.B₀ K B → x.2.2 = 0
@RhoFloor.Track92.omit_b : ∀ {K : Type} [inst : Field K] {B : ℕ} {x : RhoFloor.Track92.Row K B},
  x ∈ RhoFloor.Track92.A K B ⊔ RhoFloor.Track92.C K B → x.2.1 = 0
@RhoFloor.Track92.omit_a : ∀ {K : Type} [inst : Field K] {B : ℕ} {x : RhoFloor.Track92.Row K B},
  x ∈ RhoFloor.Track92.B₀ K B ⊔ RhoFloor.Track92.C K B → x.1 = 0
@RhoFloor.Track92.decode_dimension : ∀ {K : Type} [inst : Field K] {X : Type} [inst_1 : AddCommGroup X]
  [inst_2 : Module K X] [FiniteDimensional K X] {D S P : Submodule K X},
  D ≤ S ⊔ P → Disjoint D P → Module.finrank K ↥D ≤ Module.finrank K ↥(S ⊓ (D ⊔ P))
@RhoFloor.Track92.middle_size : ∀ {K : Type} [inst : Field K] {B M : ℕ} (r : RhoFloor.Track92.BoardCode K B M),
  2 * B ≤ Module.finrank K ↥(RhoFloor.Track92.middle r) + Module.finrank K ↥r.S
@RhoFloor.Track92.restrictions : ∀ {K : Type} [inst : Field K] {B M : ℕ} (r : RhoFloor.Track92.BoardCode K B M),
  ∀ x ∈ RhoFloor.Track92.middle r, (x.1, x.2.1, 0) ∈ r.U ∧ (x.1, 0, x.2.2) ∈ r.V
```

</details>

### 4.2. Converse

Put t = M − B. All dimension estimates are written without negative natural-number subtractions.

On N intersect D with S ∩ (A + W). The a decoder and support of W supply at least B dimensions for this third subspace. Thus dim L ≥ B − 2t. Every vector of L has its third restriction (0,b,c) in W. The three restrictions give an injection into U × V × W. In characteristic two their sum vanishes. The sum map is surjective by the triple receiver. Rank-nullity gives 3B + dim L ≤ 3M, and therefore 6B ≤ 5M.

On F put W₀ = W ∩ (B₀ + C) and L = A ∩ (D + W₀). The side receiver given W,c implies dim W₀ ≥ B. We have D ⊆ S, W₀ ⊆ W, D ∩ W₀ ⊆ S ∩ W and A + D + W₀ ⊆ S + W by the a decoder. Twice applying modularity yields

    dim L ≥ B + dim D + dim W₀ − dim S − dim W ≥ B − 3t.

This version counts compatible pure a rows directly. For x = (a,0,0) in L, write x = (a,b,c) + (0,−b,−c) with the first summand in D and the second in W₀. Adding the first summand's two restrictions and the correction produces 2x in (U + V) ∩ A. Support forces this intersection to equal (U ∩ A) + (V ∩ A). When the characteristic is not two, including characteristic zero, multiplication by two is invertible. The remaining two side receivers bound each pure part by t. Hence B − 3t ≤ 2t, again giving 6B ≤ 5M.

The two cases cover every field for one common pair of boards with the same B and M. The bound even holds at B = 0. Attainability below uses B > 0.

<details>
<summary>Lean statements in Track92Characteristic</summary>

```text
@RhoFloor.Track92.nonfano_intersection : ∀ {K : Type} [inst : Field K] {B M : ℕ} (r : RhoFloor.Track92.NonFano K B M),
  B ≤ Module.finrank K ↥(RhoFloor.Track92.overlapN r) + 2 * (M - B)
@RhoFloor.Track92.nonfano_kernel : ∀ {K : Type} [inst : Field K] {B M : ℕ} [CharP K 2]
  (r : RhoFloor.Track92.NonFano K B M), 3 * B + Module.finrank K ↥(RhoFloor.Track92.overlapN r) ≤ 3 * M
@RhoFloor.Track92.nonfano_bound : ∀ {K : Type} [inst : Field K] {B M : ℕ} [CharP K 2]
  (r : RhoFloor.Track92.NonFano K B M), 6 * B ≤ 5 * M
@RhoFloor.Track92.fano_intersection : ∀ {K : Type} [inst : Field K] {B M : ℕ} (r : RhoFloor.Track92.Fano K B M),
  B ≤ Module.finrank K ↥(RhoFloor.Track92.overlapF r) + 3 * (M - B)
@RhoFloor.Track92.pure_intersection : ∀ {K : Type} [inst : Field K] {B M : ℕ} (r : RhoFloor.Track92.BoardCode K B M),
  (r.U ⊔ r.V) ⊓ RhoFloor.Track92.A K B = r.U ⊓ RhoFloor.Track92.A K B ⊔ r.V ⊓ RhoFloor.Track92.A K B
@RhoFloor.Track92.doubled : ∀ {K : Type} [inst : Field K] {B M : ℕ} (r : RhoFloor.Track92.Fano K B M),
  ∀ x ∈ RhoFloor.Track92.overlapF r, 2 • x ∈ (r.U ⊔ r.V) ⊓ RhoFloor.Track92.A K B
@RhoFloor.Track92.fano_bound : ∀ {K : Type} [inst : Field K] {B M : ℕ},
  ¬CharP K 2 → ∀ (r : RhoFloor.Track92.Fano K B M), 6 * B ≤ 5 * M
@RhoFloor.Track92.common_field : ∀ {K : Type} [inst : Field K] {B M : ℕ} (f : RhoFloor.Track92.Fano K B M)
  (n : RhoFloor.Track92.NonFano K B M), 6 * B ≤ 5 * M
```

</details>

### 4.3. Achievability and rank relaxation

For B ≤ M the ordinary rows are U = a + b, V = a + c, W = b + c, S = a + b + c. They give all common decoders by subtraction. On F over the binary field U + V computes W. On N over the ternary field U + V − W gives 2a, so all sources can be recovered. The proof of word_price bounds the range dimension by the word length.

Use five ordinary binary coordinates on F. For N take the ordinary rows on coordinates 1 through 3 and the following last three entries, using one-based subscripts.

| Link | Fourth | Fifth | Sixth |
|---|---|---|---|
| U | a₅ | b₅ | a₁ |
| V | a₄ | c₅ | a₂ |
| W | b₄ | c₄ | b₃ |
| S | a₄ + b₄ | a₅ + c₄ | b₅ + c₅ |

The slot maps take six coefficients to the corresponding row combination. Explicit coefficients reconstruct each pure source from its two observed links. The anchors in the sixth slots together with the first three pair sums and individual final coordinates give the full triple span. This witnesses B = 5 and M = 6. The common-field converse and B > 0 give IsGreatest for 5/6.

<details>
<summary>Lean statements in Track92Ordinary, Track92Binary</summary>

```text
@RhoFloor.Track92.word_price : ∀ {K : Type} [inst : Field K] {B M : ℕ}
  (f : RhoFloor.Track92.Word K B →ₗ[K] RhoFloor.Track92.Row K M), Module.finrank K ↥f.range ≤ B
RhoFloor.Track92.six_spans : RhoFloor.Track92.slotU.range ⊔ RhoFloor.Track92.slotV.range ⊔
    RhoFloor.Track92.slotW.range =
  ⊤
RhoFloor.Track92.vector_capacity : IsGreatest {r | RhoFloor.Track92.attainable r} (5 / 6)
```

</details>

A rank profile assigns to any finite selection the dimension of the sum of its subspaces. Modularity and containment of the common selection in both sums give rank_poly. Index the joint variables by a Boolean and one of A,B₀,C,U,V,W,S. Extend the binary F scalar assignment by zero spaces on N and the ternary N assignment by zero spaces on F. Add their two profiles pointwise. Each restriction is exactly its component rank table. The sum is a polymatroid with singleton values at most one and joint source value six, which forces independence and unit values on all six sources. The parent and receiver containments give all the indicated rank equalities, including the three separate output dependencies on the N triple.

For any real linear functional φ on the joint finite-set profile space, assume φ is nonnegative on every assignment of the fourteen variables to subspaces of any finite-dimensional module over any field. Apply that hypothesis separately to the two loop extensions and add by linearity. This covers every homogeneous field-independent inequality on these variables, including any valid grouped instances. No classification or separate validity proof of the named inequality families is needed. The joint rate-one witness and the strict common-field bound give scalar_separation.

<details>
<summary>Lean statements in Track92Scalar</summary>

```text
@RhoFloor.Track92.rank_poly : ∀ {ι K X : Type} [inst : DecidableEq ι] [inst_1 : Field K] [inst_2 : AddCommGroup X]
  [inst_3 : Module K X] [inst_4 : FiniteDimensional K X] (U : ι → Submodule K X),
  RhoFloor.Track92.Polymatroid (RhoFloor.Track92.ranks U)
RhoFloor.Track92.scalar_poly : RhoFloor.Track92.Polymatroid RhoFloor.Track92.scalar
RhoFloor.Track92.scalar_sides : RhoFloor.Track92.side RhoFloor.Track92.scalar false =
    RhoFloor.Track92.ranks (RhoFloor.Track92.columns RhoFloor.Track92.fScalar.toBoardCode) ∧
  RhoFloor.Track92.side RhoFloor.Track92.scalar true =
    RhoFloor.Track92.ranks (RhoFloor.Track92.columns RhoFloor.Track92.nScalar.toBoardCode)
RhoFloor.Track92.scalar_network : RhoFloor.Track92.RateOne RhoFloor.Track92.scalar
RhoFloor.Track92.universal_rows : ∀ (φ : RhoFloor.Track92.Profile RhoFloor.Track92.Joint →ₗ[ℝ] ℝ),
  RhoFloor.Track92.Universal φ → 0 ≤ φ RhoFloor.Track92.scalar
RhoFloor.Track92.scalar_separation : (∃ h,
    RhoFloor.Track92.RateOne h ∧
      ∀ (φ : RhoFloor.Track92.Profile RhoFloor.Track92.Joint →ₗ[ℝ] ℝ), RhoFloor.Track92.Universal φ → 0 ≤ φ h) ∧
  ¬RhoFloor.Track92.attainable 1
```

</details>

### 4.4. Nonlinear supremum

FreeCode uses an injective gateway from a nonempty input alphabet X to a link alphabet Y, maps U(a,b), V(a,c), S(a,b,c), W(a,b,c), and three exact common decoders. FreeF and FreeN additionally impose the stated W factorization and extra receiver functions. Given embeddings X → T → Y and an additive commutative group T, add the embedded inputs and encode their sums. Extend the inverses arbitrarily away from the images. On F one needs a + a = 0 throughout T. On N one needs a map sending every a + a to a. These are precisely the assumptions of the two packing lemmas.

For positive B choose the ternary word length t = clog₃(2ᴮ) = ⌈B/log₂ 3⌉. Then 2ᴮ ≤ 3ᵗ ≤ 2^(B+2). Finite cardinality supplies an embedding of the binary source words into ternary words and a second embedding into B + 2 bits. The binary F board uses binary sums and the composite output embedding. The N board uses ternary sums, with negation as the inverse to doubling. This yields B/(B+2) for each B. The gateway bounds every binary rate by one, and for any putative smaller upper bound r one can take B > 2/(1−r). The theorem is an IsLUB statement and need not supply a finite binary code at rate one.

<details>
<summary>Lean statements in Track92Packing</summary>

```text
@RhoFloor.Track92.pack_f : ∀ {X Y T : Type} [inst : Nonempty X] [inst_1 : AddCommGroup T] (e : X ↪ T) (p : T ↪ Y),
  (∀ (a : T), a + a = 0) → RhoFloor.Track92.FreeF (RhoFloor.Track92.packed e p)
@RhoFloor.Track92.pack_n : ∀ {X Y T : Type} [inst : Nonempty X] [inst_1 : AddCommGroup T] (e : X ↪ T) (p : T ↪ Y)
  (half : T → T), (∀ (a : T), half (a + a) = a) → RhoFloor.Track92.FreeN (RhoFloor.Track92.packed e p)
RhoFloor.Track92.exact_length : ∀ (B : ℕ), RhoFloor.Track92.trits B = ⌈↑B / Real.logb 2 3⌉₊
RhoFloor.Track92.packing_size : ∀ (B : ℕ),
  0 < B → 2 ^ B ≤ 3 ^ RhoFloor.Track92.trits B ∧ 3 ^ RhoFloor.Track92.trits B ≤ 2 ^ (B + 2)
RhoFloor.Track92.packing : ∀ (B : ℕ), 0 < B → RhoFloor.Track92.free_rate (↑B / (↑B + 2))
RhoFloor.Track92.nonlinear_capacity : IsLUB {r | RhoFloor.Track92.free_rate r} 1
```

</details>

## 5. Atlas obstructions

### 5.1. Ternary gains and the order control

Use demand 17 from 2 to 6. The route visits 2,21,14,15,9,26,8,20,12,17,11,25,6. Its twelve slots are distinct. The four unanchored charts are exactly 0,1,2,3. Their successive overlaps are the single edges 1,8,2,7, with empty diagonals. In the twisted case the gain on chart 0, slot 1 is −1. All other gains are one. A local lift chooses nonzero phases, fixes anchored phases to one and agrees on the supplied hop scales at every visible position. The kernel checks explicit choices for both decorations on all 45 pairs and 120 triples of the ten charts. The honest decoration also works on all charts.

The scale of each hop is nonzero and the ratio of consecutive scales transmits the next value. Every nonempty selection of the source and twelve scaled copies spans the field, giving the same full 8,192-entry rank table. With the four twisted equations, comparing each shared value forces −p₀ = p₁ = p₂ = p₃ = p₀. In the ternary field this implies p₀ = 0. The obstruction concerns the specified gains under nonzero phases. It does not preclude another realization of the same ranks.

For the precedence control, encode a < b, b < c, c < a by three bits. Every proper mask has a realization on Fin 3. The full set has none even on the naturals.

<details>
<summary>Lean statements in Track92Twist</summary>

```text
RhoFloor.Track92.route_geometry : RhoFloor.Track92.tutte.pairs[17]? = some (2, 6) ∧
  RhoFloor.Track92.hops.length = 12 ∧
    RhoFloor.Track92.hops.Nodup ∧
      RhoFloor.Track92.detour.Nodup ∧
        RhoFloor.Track92.detour.head? = some 2 ∧
          RhoFloor.Track92.detour.getLast? = some 6 ∧
            List.map (fun p => (min p.1 p.2, max p.1 p.2)) (RhoFloor.Track92.detour.zip RhoFloor.Track92.detour.tail) =
                List.map (fun e => RhoFloor.Track92.tutte.edges[e]?.getD (0, 0)) RhoFloor.Track92.hops ∧
              List.filter (fun i => !RhoFloor.Track92.anchors i) (List.range 10) = [0, 1, 2, 3] ∧
                RhoFloor.Track92.slotOverlap 0 1 = [1] ∧
                  RhoFloor.Track92.slotOverlap 1 2 = [8] ∧
                    RhoFloor.Track92.slotOverlap 2 3 = [2] ∧
                      RhoFloor.Track92.slotOverlap 3 0 = [7] ∧
                        RhoFloor.Track92.slotOverlap 0 2 = [] ∧ RhoFloor.Track92.slotOverlap 1 3 = []
RhoFloor.Track92.local_lifts : RhoFloor.Track92.chartPairs.length = 45 ∧
  RhoFloor.Track92.chartTriples.length = 120 ∧
    (∀ (t : Bool),
        (RhoFloor.Track92.chartPairs ++ RhoFloor.Track92.chartTriples).all (RhoFloor.Track92.localLift t) = true) ∧
      RhoFloor.Track92.localLift false (List.range 10) = true
RhoFloor.Track92.rescale_hop : ∀ (t : Bool) (s : List ℕ) (u v : ℕ) (x : ZMod 3),
  RhoFloor.Track92.scale t s u ≠ 0 ∧
    RhoFloor.Track92.scale t s v / RhoFloor.Track92.scale t s u * (RhoFloor.Track92.scale t s u * x) =
      RhoFloor.Track92.scale t s v * x
RhoFloor.Track92.scalar_profile : ∀ (t : Bool) (s : List ℕ) (a : Finset (Fin 13)),
  Module.finrank (ZMod 3) ↥(Submodule.span (ZMod 3) (RhoFloor.Track92.routeCoefficient t s '' ↑a)) =
    if a.Nonempty then 1 else 0
RhoFloor.Track92.no_return : ∀ (p z : ℕ → ZMod 3),
  (∀ i ∈ List.range 4,
      ∀ e ∈ RhoFloor.Track92.hops, RhoFloor.Track92.visible i e = true → RhoFloor.Track92.gain true i e * p i = z e) →
    p 0 = -p 0 ∧ p 0 = 0
RhoFloor.Track92.order_cycle : (∀ (s : Fin 8),
    (∃ a b c, ((↑s).testBit 0 = true → a < b) ∧ ((↑s).testBit 1 = true → b < c) ∧ ((↑s).testBit 2 = true → c < a)) ↔
      ↑s ≠ 7) ∧
  ¬∃ a b c, a < b ∧ b < c ∧ c < a
```

</details>

### 5.2. Pad windows

In the field of eleven elements set each step to one except that the honest version has step four at the last position of each period of eight. For a start i and offset n let the slope be the sum of the first n steps from i. The pad value is y + slope × x. The recurrence and division by the nonzero step recover x at each adjacent pair.

In any three-consecutive-chart window use the five columns (1,0) for x and (slope,1) at offsets 0,1,2,3. Each is nonzero and every two have nonzero determinant. Thus a selection has rank min(2, size) by the singleton formula and strict dimension growth on adjoining an independent column. The two rank tables therefore coincide.

Within either atlas and for any two starting positions the slope differences are constant on all common pad slots. The bijection (x,y) ↦ (x,y + d x) preserves x and identifies every common value simultaneously. This is equality of the marginals on the 121 equally weighted atoms, including windows that wrap around. No equality of differently decorated full joint laws is claimed.

The fake period has sum 8 and cannot close for x = 1 at any starting pad. The honest period has sum 7 + 4 = 0 in this field and closes for every x and starting pad. Iterating the equations around Fin 8 proves the stronger equivalence that global pads exist exactly for the honest system or for x = 0.

<details>
<summary>Lean statements in Track92Pad</summary>

```text
RhoFloor.Track92.eleven_prime : Fact (Nat.Prime 11)
RhoFloor.Track92.pad_adjacent : ∀ (t : Bool) (i n : ℕ) (x y : RhoFloor.Track92.Pad),
  RhoFloor.Track92.padValue t i (n + 1) x y =
      RhoFloor.Track92.padValue t i n x y + RhoFloor.Track92.step t (i + n) * x ∧
    (RhoFloor.Track92.padValue t i (n + 1) x y - RhoFloor.Track92.padValue t i n x y) /
        RhoFloor.Track92.step t (i + n) =
      x
RhoFloor.Track92.distinct_columns : ∀ (t : Bool) (i : Fin 8),
  (∀ (j : Fin 5), RhoFloor.Track92.column t i j ≠ 0) ∧
    ∀ (j k : Fin 5),
      j ≠ k →
        (RhoFloor.Track92.column t i j).1 * (RhoFloor.Track92.column t i k).2 ≠
          (RhoFloor.Track92.column t i j).2 * (RhoFloor.Track92.column t i k).1
RhoFloor.Track92.window_rank : ∀ (t : Bool) (i : Fin 8) (s : Finset (Fin 5)),
  Module.finrank RhoFloor.Track92.Pad ↥(Submodule.span RhoFloor.Track92.Pad (RhoFloor.Track92.column t i '' ↑s)) =
    min 2 s.card
RhoFloor.Track92.window_shift : ∀ (t : Bool) (i j : Fin 8),
  ∃ d,
    ∀ (k : Fin 8),
      RhoFloor.Track92.distance i k < 4 →
        RhoFloor.Track92.distance j k < 4 →
          RhoFloor.Track92.slope t (↑i) (RhoFloor.Track92.distance i k) =
            RhoFloor.Track92.slope t (↑j) (RhoFloor.Track92.distance j k) + d
RhoFloor.Track92.window_marginals : ∀ (t : Bool) (i j : Fin 8),
  ∃ e,
    ∀ (p : RhoFloor.Track92.Pad × RhoFloor.Track92.Pad),
      (e p).1 = p.1 ∧
        ∀ (k : Fin 8),
          RhoFloor.Track92.distance i k < 4 →
            RhoFloor.Track92.distance j k < 4 →
              RhoFloor.Track92.padValue t (↑i) (RhoFloor.Track92.distance i k) p.1 p.2 =
                RhoFloor.Track92.padValue t (↑j) (RhoFloor.Track92.distance j k) (e p).1 (e p).2
RhoFloor.Track92.pad_loop : ∀ (y : RhoFloor.Track92.Pad),
  RhoFloor.Track92.slope false 0 8 = 8 ∧
    RhoFloor.Track92.slope true 0 8 = 0 ∧
      RhoFloor.Track92.padValue false 0 8 1 y ≠ y ∧
        ∀ (x : RhoFloor.Track92.Pad), RhoFloor.Track92.padValue true 0 8 x y = y
RhoFloor.Track92.global_pad : ∀ (t : Bool) (x : RhoFloor.Track92.Pad),
  (∃ y, ∀ (i : Fin 8), y (i + 1) = y i + RhoFloor.Track92.step t ↑i * x) ↔ t = true ∨ x = 0
```

</details>

## 6. Capstone

The umbrella universally retains each displayed component's own parameters and hypotheses through its type. Its body pairs the 124 original proof constants in signature order. The full conjunction is printed in the brief. The library adds no root import. The separate audit checks each leaf against its own declaration and traverses the actual proof dependencies.
