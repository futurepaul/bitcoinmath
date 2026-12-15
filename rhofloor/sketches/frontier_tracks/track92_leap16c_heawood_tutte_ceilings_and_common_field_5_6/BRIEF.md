# Track 92 · The Echo Atlas

The two cage converses and the directed capacity result answer different questions.

| Network | Result | Scope |
|---|---|---|
| Heawood, 21 edges, 28 nonflags | 36,900,499 B ≤ 9,942,840 M | Both operational models, strictly below 9/32 at positive M |
| Tutte–Coxeter, 45 edges, 120 opposite pairs | 883 B ≤ 108 M | Both operational models, strictly below 11/89 at positive M |
| Complete bipartite graph on 2 and 3 vertices, four same-shore requests | 4 B ≤ 3 M | Both operational models |
| Fano and non-Fano repeated-demand DAGs used together | Maximum 5/6, achieved over the binary field at B = 5 and M = 6 | One field shared by both boards, arbitrary vector length |
| Same two DAGs with unrestricted maps | Supremum 1 | Independent binary words and a common bit budget, M = B + 2 in the construction |

## What the results assume

* The undirected graphs use the indexed edges and demands in `Track92Boards`. A physical edge has one total budget for its complete transcript in both directions. A message is one independent block of size B. Orientation can be reversed. Opposing independent parts can be grouped when the endpoint stores contain the complete block after decoding. The two direct specializations use the actual data types below.
* `Causal` is the Shannon formulation of fixed-order, deterministic, exact local computation. It uses a normalized monotone submodular entropy on sets of data labels, independent source accounting under every grouping, joint independence of all message subsets, a finite local gate and send history, both endpoint decodings, and the edge entropy budgets. A genuine Shannon execution supplies this data by recording local variables and decoded copies, with randomness fixed if applicable. No theorem about probability spaces, random schedules, or expected communication is used. The partition and binary cut prices are proved by induction on the history.
* `LinearND` is the matching-state model of Track 76 on the Track 85 port expansion, with B scalar coordinates per demand and M per edge. The field may be infinite. Local modules need no finite-dimensionality assumption. The converse fixes local zero positions to remove edge-trace ambiguity. It preserves message feasibility and can change ranks.
* Neither cage ceiling asserts achievability or optimality of a strengthened LP. The tests on the frozen 14B coordinates refute those measurements. They do not re-solve the earlier LP. The new 47-row dual rules out *every* realization at 9/32. Only the arithmetic of the explicit Ingleton test is needed here.
* The directed model uses row spaces on three independent B-dimensional coordinate blocks per board, with a gateway and four computed bottlenecks of dimension at most M. Copies travel on distinct splitter arcs. The two boards have no connecting links. This is a single-field separation for those repeated requests. It entails no conversion to undirected multiple unicast.
* The rate-one profile is a sum of two separate scalar rank tables, extended by zero spaces. It satisfies every real homogeneous linear functional nonnegative on **all** finite-dimensional subspace arrangements over **all** fields, on the 14 named variables. This quantifier covers any universally valid instance of a named rank family. It imposes no characteristic-specific test or common representation on that sum.
* Local atlas lifts can choose fresh realizers. The ternary rank profile covers the source and its twelve routed copies. The pad ranks cover the source and four consecutive pad slots. Equality of probability marginals is on intersections of windows **within** each atlas, with a free uniform starting pad. The two laws need not coincide across atlases. The loops obstruct prescribed charts, with no additional rate conclusion.
* All Lean field and vector types here live in `Type`. The complete index below includes the intermediate statements, with their precise predicate arguments. The proof draft expands the hypotheses and explains the finite witnesses.

## Signature reproduction

Import the umbrella explicitly. Existing root imports are unchanged. The following input and stdout were captured together with Lean 4.36.0. The last two printer settings reduce indentation and shorten names for the fully expanded conjunction. Each public component appears once as a direct proof constant. The top-level result is `RhoFloor.Track92.track92_master_capstone`.

```lean
import RhoFloor.Frontier.Track92
set_option format.width 100000
set_option pp.maxSteps 500000
set_option pp.deepTerms true
#check @RhoFloor.Track92.six_spans
#check @RhoFloor.Track92.vector_capacity
#check @RhoFloor.Track92.component_sum
#check @RhoFloor.Track92.two_shores
#check @RhoFloor.Track92.heawood_shannon
#check @RhoFloor.Track92.tutte_shannon
#check @RhoFloor.Track92.biclique_shannon
#check @RhoFloor.Track92.heawood_linear
#check @RhoFloor.Track92.tutte_linear
#check @RhoFloor.Track92.biclique_linear
#check @RhoFloor.Track92.collect_poly
#check @RhoFloor.Track92.binary_account
#check @RhoFloor.Track92.partition_account
#check @RhoFloor.Track92.causal_history
#check @RhoFloor.Track92.nonfano_intersection
#check @RhoFloor.Track92.nonfano_kernel
#check @RhoFloor.Track92.nonfano_bound
#check @RhoFloor.Track92.fano_intersection
#check @RhoFloor.Track92.pure_intersection
#check @RhoFloor.Track92.doubled
#check @RhoFloor.Track92.fano_bound
#check @RhoFloor.Track92.common_field
#check @RhoFloor.Track92.heawood_geometry
#check @RhoFloor.Track92.automorphisms
#check @RhoFloor.Track92.orbit_partition
#check @RhoFloor.Track92.heawood_integer
#check @RhoFloor.Track92.heawood_ceiling
#check @RhoFloor.Track92.heawood_rate
#check @RhoFloor.Track92.Poly.merge
#check @RhoFloor.Track92.Poly.weaken
#check @RhoFloor.Track92.Poly.attach
#check @RhoFloor.Track92.Poly.batch
#check @RhoFloor.Track92.cut_recovery
#check @RhoFloor.Track92.component_split
#check @RhoFloor.Track92.replay
#check @RhoFloor.Track92.incidence_geometry
#check @RhoFloor.Track92.special_quartets
#check @RhoFloor.Track92.endpoint_choices
#check @RhoFloor.Track92.trace_reduction
#check @RhoFloor.Track92.linear_routing
#check @RhoFloor.Track92.bag_join
#check @RhoFloor.Track92.bag_le
#check @RhoFloor.Track92.mask_mono
#check @RhoFloor.Track92.cost_weaken
#check @RhoFloor.Track92.cost_antitone
#check @RhoFloor.Track92.cost_two
#check @RhoFloor.Track92.cost_three
#check @RhoFloor.Track92.cost_four
#check @RhoFloor.Track92.pure_count
#check @RhoFloor.Track92.cut_price
#check @RhoFloor.Track92.island_replay
#check @RhoFloor.Track92.stars_total
#check @RhoFloor.Track92.word_price
#check @RhoFloor.Track92.pack_f
#check @RhoFloor.Track92.pack_n
#check @RhoFloor.Track92.exact_length
#check @RhoFloor.Track92.packing_size
#check @RhoFloor.Track92.packing
#check @RhoFloor.Track92.nonlinear_capacity
#check @RhoFloor.Track92.eleven_prime
#check @RhoFloor.Track92.pad_adjacent
#check @RhoFloor.Track92.distinct_columns
#check @RhoFloor.Track92.window_rank
#check @RhoFloor.Track92.window_shift
#check @RhoFloor.Track92.window_marginals
#check @RhoFloor.Track92.pad_loop
#check @RhoFloor.Track92.global_pad
#check @RhoFloor.Track92.double_cover
#check @RhoFloor.Track92.member_bounds
#check @RhoFloor.Track92.pair_bounds
#check @RhoFloor.Track92.pair_floor
#check @RhoFloor.Track92.star_charge
#check @RhoFloor.Track92.both_stars
#check @RhoFloor.Track92.point_keys
#check @RhoFloor.Track92.overlap_gap
#check @RhoFloor.Track92.ingleton_gap
#check @RhoFloor.Track92.singleton_gap
#check @RhoFloor.Track92.overlap_law
#check @RhoFloor.Track92.overlap_exclusion
#check @RhoFloor.Track92.singleton_exclusion
#check @RhoFloor.Track92.board_replay
#check @RhoFloor.Track92.silence
#check @RhoFloor.Track92.score_poly
#check @RhoFloor.Track92.routing_history
#check @RhoFloor.Track92.linear_history
#check @RhoFloor.Track92.emptyX
#check @RhoFloor.Track92.endpoint
#check @RhoFloor.Track92.view_residual
#check @RhoFloor.Track92.seen_union
#check @RhoFloor.Track92.common_named
#check @RhoFloor.Track92.cmi_nonneg
#check @RhoFloor.Track92.adaptive_decoder
#check @RhoFloor.Track92.rank_poly
#check @RhoFloor.Track92.scalar_poly
#check @RhoFloor.Track92.scalar_sides
#check @RhoFloor.Track92.scalar_network
#check @RhoFloor.Track92.universal_rows
#check @RhoFloor.Track92.scalar_separation
#check @RhoFloor.Track92.axes
#check @RhoFloor.Track92.omit_c
#check @RhoFloor.Track92.omit_b
#check @RhoFloor.Track92.omit_a
#check @RhoFloor.Track92.decode_dimension
#check @RhoFloor.Track92.middle_size
#check @RhoFloor.Track92.restrictions
#check @RhoFloor.Track92.transport
#check @RhoFloor.Track92.symmetrize
#check @RhoFloor.Track92.quartet_estimates
#check @RhoFloor.Track92.tutte_first
#check @RhoFloor.Track92.ledger_flat
#check @RhoFloor.Track92.triple_lower
#check @RhoFloor.Track92.tutte_ceiling
#check @RhoFloor.Track92.tutte_rate
#check @RhoFloor.Track92.route_geometry
#check @RhoFloor.Track92.local_lifts
#check @RhoFloor.Track92.rescale_hop
#check @RhoFloor.Track92.scalar_profile
#check @RhoFloor.Track92.no_return
#check @RhoFloor.Track92.order_cycle
#check @RhoFloor.Track92.split_views
#check @RhoFloor.Track92.no_inside
#check @RhoFloor.Track92.drop_island
#check @RhoFloor.Track92.partition_price
#check @RhoFloor.Track92.orbit_step
open RhoFloor.Track92
set_option format.indent 0
#check @RhoFloor.Track92.track92_master_capstone
```

### Verbatim stdout

```text
RhoFloor.Track92.six_spans : RhoFloor.Track92.slotU.range ⊔ RhoFloor.Track92.slotV.range ⊔
    RhoFloor.Track92.slotW.range =
  ⊤
RhoFloor.Track92.vector_capacity : IsGreatest {r | RhoFloor.Track92.attainable r} (5 / 6)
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
@RhoFloor.Track92.heawood_integer : ∀ {B M : ℝ} {h : RhoFloor.Track92.Table RhoFloor.Track92.heawood},
  RhoFloor.Track92.History RhoFloor.Track92.heawood B M h →
    RhoFloor.Track92.Invariant RhoFloor.Track92.heawood h → 168 * (36900499 * B - 9942840 * M) ≤ 0
@RhoFloor.Track92.heawood_ceiling : ∀ {B M : ℝ} {h : RhoFloor.Track92.Table RhoFloor.Track92.heawood},
  RhoFloor.Track92.History RhoFloor.Track92.heawood B M h → 36900499 * B ≤ 9942840 * M
@RhoFloor.Track92.heawood_rate : ∀ {h : RhoFloor.Track92.Table RhoFloor.Track92.heawood} {B M : ℝ},
  0 < M →
    RhoFloor.Track92.History RhoFloor.Track92.heawood B M h → B / M ≤ 9942840 / 36900499 ∧ 9942840 / 36900499 < 9 / 32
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
@RhoFloor.Track92.trace_reduction : ∀ {P : RhoFloor.Track85.Board} {B M : ℕ} {K : Type} [inst : Field K] {A : ℕ → Type}
  [inst_1 : (v : ℕ) → AddCommGroup (A v)] [inst_2 : (v : ℕ) → Module K (A v)] (C : (P.ports B M).LinearND A K),
  ∃ z, Function.Bijective ⇑(RhoFloor.Track92.readOut C z)
@RhoFloor.Track92.linear_routing : ∀ {P : RhoFloor.Track85.Board} {B M : ℕ} {K : Type} [inst : Field K] {A : ℕ → Type}
  [inst_1 : (v : ℕ) → AddCommGroup (A v)] [inst_2 : (v : ℕ) → Module K (A v)] (C : (P.ports B M).LinearND A K),
  Nonempty (RhoFloor.Track92.Routing P B M K)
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
@RhoFloor.Track92.word_price : ∀ {K : Type} [inst : Field K] {B M : ℕ}
  (f : RhoFloor.Track92.Word K B →ₗ[K] RhoFloor.Track92.Row K M), Module.finrank K ↥f.range ≤ B
@RhoFloor.Track92.pack_f : ∀ {X Y T : Type} [inst : Nonempty X] [inst_1 : AddCommGroup T] (e : X ↪ T) (p : T ↪ Y),
  (∀ (a : T), a + a = 0) → RhoFloor.Track92.FreeF (RhoFloor.Track92.packed e p)
@RhoFloor.Track92.pack_n : ∀ {X Y T : Type} [inst : Nonempty X] [inst_1 : AddCommGroup T] (e : X ↪ T) (p : T ↪ Y)
  (half : T → T), (∀ (a : T), half (a + a) = a) → RhoFloor.Track92.FreeN (RhoFloor.Track92.packed e p)
RhoFloor.Track92.exact_length : ∀ (B : ℕ), RhoFloor.Track92.trits B = ⌈↑B / Real.logb 2 3⌉₊
RhoFloor.Track92.packing_size : ∀ (B : ℕ),
  0 < B → 2 ^ B ≤ 3 ^ RhoFloor.Track92.trits B ∧ 3 ^ RhoFloor.Track92.trits B ≤ 2 ^ (B + 2)
RhoFloor.Track92.packing : ∀ (B : ℕ), 0 < B → RhoFloor.Track92.free_rate (↑B / (↑B + 2))
RhoFloor.Track92.nonlinear_capacity : IsLUB {r | RhoFloor.Track92.free_rate r} 1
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
RhoFloor.Track92.board_replay : (RhoFloor.Track92.quartets.all fun q => decide (RhoFloor.Track92.Good q)) = true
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
@RhoFloor.Track92.emptyX : ∀ {B M : ℝ} {h : RhoFloor.Track92.Table RhoFloor.Track92.heawood},
  RhoFloor.Track92.History RhoFloor.Track92.heawood B M h → RhoFloor.Track92.residual h 0 = 28 * B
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
@RhoFloor.Track92.transport : ∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : RhoFloor.Track92.Table P},
  RhoFloor.Track92.History P B M h →
    ∀ (σ : RhoFloor.Track92.Symmetry P), RhoFloor.Track92.History P B M (h ∘ RhoFloor.Track92.relabel σ)
@RhoFloor.Track92.symmetrize : ∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : RhoFloor.Track92.Table P},
  RhoFloor.Track92.History P B M h →
    ∃ c q, 0 < c ∧ RhoFloor.Track92.History P (c * B) (c * M) q ∧ RhoFloor.Track92.Invariant P q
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
track92_master_capstone : slotU.range ⊔ slotV.range ⊔ slotW.range = ⊤ ∧
IsGreatest {r | attainable r} (5 / 6) ∧
(∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : Table P},
History P B M h →
(∀ (i : P.Item), (P.pairs.get i).1 ≠ (P.pairs.get i).2) →
∀ (v m : ℕ) (cs : List ℕ),
Pieces P v m cs → h Set.univ - h (view P m) = (List.map (fun c => h Set.univ - h (view P (v ^^^ c))) cs).sum) ∧
(∀ {B M : ℝ} {h : Table biclique}, History biclique B M h → 4 * B ≤ 3 * M) ∧
(∀ {B M : ℝ} {α : Type} (C : Causal heawood B M α), 36900499 * B ≤ 9942840 * M) ∧
(∀ {B M : ℝ} {α : Type} (C : Causal tutte B M α), 883 * B ≤ 108 * M) ∧
(∀ {B M : ℝ} {α : Type} (C : Causal biclique B M α), 4 * B ≤ 3 * M) ∧
(∀ {b m : ℕ} {K : Type} [inst : Field K] {D : ℕ → Type} [inst_1 : (v : ℕ) → AddCommGroup (D v)]
[inst_2 : (v : ℕ) → Module K (D v)] (C : (heawood.ports b m).LinearND D K), 36900499 * b ≤ 9942840 * m) ∧
(∀ {b m : ℕ} {K : Type} [inst : Field K] {D : ℕ → Type} [inst_1 : (v : ℕ) → AddCommGroup (D v)]
[inst_2 : (v : ℕ) → Module K (D v)] (C : (tutte.ports b m).LinearND D K), 883 * b ≤ 108 * m) ∧
(∀ {b m : ℕ} {K : Type} [inst : Field K] {D : ℕ → Type} [inst_1 : (v : ℕ) → AddCommGroup (D v)]
[inst_2 : (v : ℕ) → Module K (D v)] (C : (biclique.ports b m).LinearND D K), 4 * b ≤ 3 * m) ∧
(∀ {P : RhoFloor.Track85.Board} {α : Type} {q : Set α → ℝ}, Poly q → ∀ (f : Site P → Set α), Poly (q ∘ collect f)) ∧
(∀ {P : RhoFloor.Track85.Board} {α : Type} {q : Set α → ℝ} {init k : ℕ → Set α} {t : P.Wire → Set α},
Poly q →
Run P q init k t →
∀ (s : ℕ → Bool),
(∀ (e : P.Wire), t e ⊆ k (P.edges.get e).1 ∧ t e ⊆ k (P.edges.get e).2) ∧
q (pool k s) + q (pool k fun i => !s i) ≤ q (pool init s) + q (pool init fun i => !s i) + q (spanCut P t s)) ∧
(∀ {P : RhoFloor.Track85.Board} {α : Type} {q : Set α → ℝ} {init k : ℕ → Set α} {t : P.Wire → Set α},
Poly q →
Run P q init k t → ∀ {n : ℕ} (g : ℕ → Fin n), ∑ j, q (groupView g k j) ≤ ∑ j, q (groupView g init j) + toll P g q t) ∧
(∀ {P : RhoFloor.Track85.Board} {α : Type} {B M : ℝ} (C : Causal P B M α),
History P B M (C.entropy ∘ collect C.labels)) ∧
(∀ {K : Type} [inst : Field K] {B M : ℕ} (r : NonFano K B M), B ≤ Module.finrank K ↥(overlapN r) + 2 * (M - B)) ∧
(∀ {K : Type} [inst : Field K] {B M : ℕ} [CharP K 2] (r : NonFano K B M),
3 * B + Module.finrank K ↥(overlapN r) ≤ 3 * M) ∧
(∀ {K : Type} [inst : Field K] {B M : ℕ} [CharP K 2] (r : NonFano K B M), 6 * B ≤ 5 * M) ∧
(∀ {K : Type} [inst : Field K] {B M : ℕ} (r : Fano K B M), B ≤ Module.finrank K ↥(overlapF r) + 3 * (M - B)) ∧
(∀ {K : Type} [inst : Field K] {B M : ℕ} (r : BoardCode K B M), (r.U ⊔ r.V) ⊓ A K B = r.U ⊓ A K B ⊔ r.V ⊓ A K B) ∧
(∀ {K : Type} [inst : Field K] {B M : ℕ} (r : Fano K B M), ∀ x ∈ overlapF r, 2 • x ∈ (r.U ⊔ r.V) ⊓ A K B) ∧
(∀ {K : Type} [inst : Field K] {B M : ℕ}, ¬CharP K 2 → ∀ (r : Fano K B M), 6 * B ≤ 5 * M) ∧
(∀ {K : Type} [inst : Field K] {B M : ℕ} (f : Fano K B M) (n : NonFano K B M), 6 * B ≤ 5 * M) ∧
(heawood.edges.length = 21 ∧
heawood.pairs.length = 28 ∧
changes.length = 336 ∧
representatives.length = 146 ∧
((List.range 335).all fun i => decide ((lookupChange i).vert < (lookupChange (i + 1)).vert)) = true ∧
((List.range 49).all fun i =>
have x := i / 7 + 1;
have y := i % 7 + 1;
have z := x &&& y;
have odd := (z % 2 + z / 2 % 2 + z / 4) % 2;
(if odd = 1 then heawood.pairs else heawood.edges).contains (x - 1, y + 6)) =
true) ∧
(changes.all fun c => decide (validChange c)) = true ∧
(family representatives = 1 <<< 16384 - 1 ∧
cover representatives = 1 <<< 16384 - 1 ∧ (representatives.all fun m => (orbitBits m).testBit m) = true) ∧
(∀ {B M : ℝ} {h : Table heawood},
History heawood B M h → Invariant heawood h → 168 * (36900499 * B - 9942840 * M) ≤ 0) ∧
(∀ {B M : ℝ} {h : Table heawood}, History heawood B M h → 36900499 * B ≤ 9942840 * M) ∧
(∀ {h : Table heawood} {B M : ℝ},
0 < M → History heawood B M h → B / M ≤ 9942840 / 36900499 ∧ 9942840 / 36900499 < 9 / 32) ∧
(∀ {α : Type} {q : Set α → ℝ}, Poly q → ∀ {a b u i : Set α}, u ⊆ a ∪ b → i ⊆ a → i ⊆ b → q u + q i ≤ q a + q b) ∧
(∀ {α : Type} {q : Set α → ℝ}, Poly q → ∀ {a b c d : Set α}, a ⊆ b → a ⊆ c → d ⊆ b ∪ c → q d - q c ≤ q b - q a) ∧
(∀ {α : Type} {q : Set α → ℝ}, Poly q → ∀ {a b c : Set α}, q (a ∪ b) ≤ q a → a ⊆ c → q (c ∪ b) ≤ q c) ∧
(∀ {α : Type} {q : Set α → ℝ},
Poly q →
∀ {ι : Type} (l : List ι) (a : Set α) (b : ι → Set α) (f : ι → ℝ) (s : Set α),
(∀ x ∈ s, x ∈ a ∨ ∃ i ∈ l, x ∈ b i) → (∀ i ∈ l, q (a ∪ b i) - q a ≤ f i) → q s - q a ≤ (List.map f l).sum) ∧
(∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : Table P},
History P B M h →
∀ (s : ℕ → Bool) {a : Set (Site P)},
border P s ⊆ a → ∀ {d : Set (Site P)}, d ⊆ zone P s → (d ⊆ zone P fun i => !s i) → h (a ∪ d) ≤ h a) ∧
(∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : Table P},
History P B M h →
∀ (s : ℕ → Bool) (a : Set (Site P)),
border P s ⊆ a → h (a ∪ zone P s) + h (a ∪ zone P fun i => !s i) = h Set.univ + h a) ∧
(∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : Table P},
History P B M h →
∀ (s : ℕ → Bool) {a : Set (Site P)},
border P s ⊆ a →
(∀ (i : P.Item), near s (P.pairs.get i) = true → Sum.inr i ∈ a) →
∀ {d : Set (Site P)}, d ⊆ zone P s → h (a ∪ d) ≤ h a) ∧
(duads.length = 15 ∧
matchings.length = 15 ∧
duads.Nodup ∧
matchings.Nodup ∧
(duads.all fun m => (membersOf 6 m).length == 2) = true ∧
(matchings.all fun m =>
(membersOf 15 m).length == 3 && totalMask (List.map (fun j => duads[j]?.getD 0) (membersOf 15 m)) == 63) =
true ∧
incidence = tutte.edges ∧
tutte.edges.length = 45 ∧
pairLabels duads 0 false ++ pairLabels matchings 15 true = tutte.pairs ∧ tutte.pairs.length = 120) ∧
(charts.length = 10 ∧
charts.Nodup ∧
((List.range 45).all fun e => List.countP (fun c => c.y.testBit e) charts == 2) = true ∧
(charts.all fun a => charts.all fun b => a == b || (membersOf 45 (shared a b)).length == 1) = true ∧
fourLists.length = 210 ∧
quartets.length = 30 ∧
List.filter (fun l => totalMask (List.map Chart.f l) != whole) fourLists = List.map Quartet.members quartets ∧
(quartets.all fun q => (membersOf 165 (missing q)).length == 4 && (membersOf 45 q.core).length == 6) = true ∧
totalMask (List.map missing quartets) = whole ∧ (List.map missing quartets).sum = whole) ∧
(quartets.all endpointCheck = true ∧
(List.flatMap RhoFloor.Track92.inner quartets).length = 120 ∧
((List.flatMap RhoFloor.Track92.inner quartets).all fun p => (membersOf 45 p.2).length == 3) = true ∧
(List.flatMap RhoFloor.Track92.inner quartets).Nodup) ∧
(∀ {P : RhoFloor.Track85.Board} {B M : ℕ} {K : Type} [inst : Field K] {A : ℕ → Type}
[inst_1 : (v : ℕ) → AddCommGroup (A v)] [inst_2 : (v : ℕ) → Module K (A v)] (C : (P.ports B M).LinearND A K),
∃ z, Function.Bijective ⇑(readOut C z)) ∧
(∀ {P : RhoFloor.Track85.Board} {B M : ℕ} {K : Type} [inst : Field K] {A : ℕ → Type}
[inst_1 : (v : ℕ) → AddCommGroup (A v)] [inst_2 : (v : ℕ) → Module K (A v)] (C : (P.ports B M).LinearND A K),
Nonempty (Routing P B M K)) ∧
(∀ (P : RhoFloor.Track85.Board) (a b : ℕ), bag P (a ||| b) = bag P a ∪ bag P b) ∧
(∀ {P : RhoFloor.Track85.Board} {a b : ℕ}, sub a b = true → bag P a ⊆ bag P b) ∧
(∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : Table P},
History P B M h → ∀ {a b : ℕ}, sub a b = true → val h a ≤ val h b) ∧
(∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : Table P},
History P B M h → ∀ (y f a z : ℕ), sub (f ||| a) z = true → sub a y = true → cost h y z ≤ cost h y f - cost h a f) ∧
(∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : Table P},
History P B M h → ∀ (y f z : ℕ), sub f z = true → cost h y z ≤ cost h y f) ∧
(∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : Table P},
History P B M h → ∀ (x y z : ℕ), cost h (x ||| y) z ≤ cost h x z + cost h y z) ∧
(∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : Table P},
History P B M h → ∀ (a b c z : ℕ), cost h (a ||| b ||| c) z ≤ cost h a z + cost h b z + cost h c z) ∧
(∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : Table P},
History P B M h →
∀ (a b c d z : ℕ), cost h (a ||| b ||| c ||| d) z ≤ cost h a z + cost h b z + cost h c z + cost h d z) ∧
(∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : Table P},
History P B M h → ∀ (m k : ℕ), RhoFloor.Track92.Pure P m k → val h m = ↑k * B) ∧
(∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : Table P},
History P B M h → ∀ (s y f k l : ℕ), Cut P s y f k → RhoFloor.Track92.Pure P f l → cost h y f ≤ ↑k * M - ↑l * B) ∧
(∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : Table P},
History P B M h → ∀ (s a k : ℕ), Island P s a k → val h (a ||| k) ≤ val h a) ∧
(∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : Table P},
History P B M h → ∀ (u a : ℕ), Stars P u a → val h a = ↑P.pairs.length * B) ∧
(∀ {K : Type} [inst : Field K] {B M : ℕ} (f : Word K B →ₗ[K] Row K M), Module.finrank K ↥f.range ≤ B) ∧
(∀ {X Y T : Type} [inst : Nonempty X] [inst_1 : AddCommGroup T] (e : X ↪ T) (p : T ↪ Y),
(∀ (a : T), a + a = 0) → FreeF (packed e p)) ∧
(∀ {X Y T : Type} [inst : Nonempty X] [inst_1 : AddCommGroup T] (e : X ↪ T) (p : T ↪ Y) (half : T → T),
(∀ (a : T), half (a + a) = a) → FreeN (packed e p)) ∧
(∀ (B : ℕ), trits B = ⌈↑B / Real.logb 2 3⌉₊) ∧
(∀ (B : ℕ), 0 < B → 2 ^ B ≤ 3 ^ trits B ∧ 3 ^ trits B ≤ 2 ^ (B + 2)) ∧
(∀ (B : ℕ), 0 < B → free_rate (↑B / (↑B + 2))) ∧
IsLUB {r | free_rate r} 1 ∧
Fact (Nat.Prime 11) ∧
(∀ (t : Bool) (i n : ℕ) (x y : Pad),
padValue t i (n + 1) x y = padValue t i n x y + step t (i + n) * x ∧
(padValue t i (n + 1) x y - padValue t i n x y) / step t (i + n) = x) ∧
(∀ (t : Bool) (i : Fin 8),
(∀ (j : Fin 5), column t i j ≠ 0) ∧
∀ (j k : Fin 5), j ≠ k → (column t i j).1 * (column t i k).2 ≠ (column t i j).2 * (column t i k).1) ∧
(∀ (t : Bool) (i : Fin 8) (s : Finset (Fin 5)),
Module.finrank Pad ↥(Submodule.span Pad (column t i '' ↑s)) = min 2 s.card) ∧
(∀ (t : Bool) (i j : Fin 8),
∃ d,
∀ (k : Fin 8), distance i k < 4 → distance j k < 4 → slope t (↑i) (distance i k) = slope t (↑j) (distance j k) + d) ∧
(∀ (t : Bool) (i j : Fin 8),
∃ e,
∀ (p : Pad × Pad),
(e p).1 = p.1 ∧
∀ (k : Fin 8),
distance i k < 4 →
distance j k < 4 → padValue t (↑i) (distance i k) p.1 p.2 = padValue t (↑j) (distance j k) (e p).1 (e p).2) ∧
(∀ (y : Pad),
slope false 0 8 = 8 ∧ slope true 0 8 = 0 ∧ padValue false 0 8 1 y ≠ y ∧ ∀ (x : Pad), padValue true 0 8 x y = y) ∧
(∀ (t : Bool) (x : Pad), (∃ y, ∀ (i : Fin 8), y (i + 1) = y i + step t ↑i * x) ↔ t = true ∨ x = 0) ∧
(List.flatMap outer quartets).Perm
(List.flatMap RhoFloor.Track92.inner quartets ++ List.flatMap RhoFloor.Track92.inner quartets) ∧
(∀ {B M : ℝ} {h : Table tutte},
History tutte B M h →
∀ {z k : ℕ} {a b c d : Chart},
MemberCheck z k a b c d →
R h a ≤ 9 * M - 72 * B ∧ cost h a.y (z ||| k) ≤ R h a - L h k a ∧ L h k a ≤ W h a b + W h a c + W h a d) ∧
(∀ {B M : ℝ} {h : Table tutte},
History tutte B M h →
∀ {z k s : ℕ} {a b : Chart},
PairCheck z k a b s →
2 * pairCost h z a b + W h a b + W h b a ≤ 2 * (R h a + R h b) ∧
val h (z ||| a.y ||| b.y ||| k) ≤ val h (z ||| a.y ||| b.y)) ∧
(∀ {B M : ℝ} {h : Table tutte},
History tutte B M h →
∀ {z k : ℕ} {a b c d : Chart},
val h (z ||| a.y ||| b.y ||| k) ≤ val h (z ||| a.y ||| b.y) →
val h (z ||| c.y ||| d.y ||| k) ≤ val h (z ||| c.y ||| d.y) →
val h (z ||| (a.y ||| b.y ||| c.y ||| d.y)) = 120 * B →
val h z = 116 * B → 4 * B + cost h k z ≤ pairCost h z a b + pairCost h z c d) ∧
(∀ {B M : ℝ} {h : Table tutte},
History tutte B M h →
∀ (q : Quartet) (w u : ℕ),
Good q →
Stars tutte u (q.z ||| (q.a.y &&& w ||| q.b.y &&& w ||| q.c.y &&& w ||| q.d.y &&& w)) →
4 * B ≤ ledger h (triples q w)) ∧
(∀ {B M : ℝ} {h : Table tutte}, History tutte B M h → ∀ (q : Quartet), Good q → 8 * B ≤ ledger h (outer q)) ∧
(point.length = 146 ∧
point[0]? = some 72 ∧
entry 16383 = 2016 ∧
(samples.all fun x =>
decide (x.2.1 < 146) && decide (x.2.2 < 336) &&
images (lookupChange x.2.2).vert x.1 == representatives[x.2.1]?.getD 16384) =
true) ∧
(cutsOff 455 4298399381928996118212737 = true ∧
cutsOff 9091 4293603228470242859593857 = true ∧
455 &&& 9091 ≠ 0 ∧
overlap.length = 26 ∧
pointCMI 455 9091 0 = 1842 ∧ overlap.length * 72 = 1872 ∧ pointCMI 455 9091 0 < overlap.length * 72) ∧
(pointCMI 1 14 0 = 260 ∧
pointCMI 1 14 1792 = 10 ∧
pointCMI 1 14 2048 = 129 ∧
pointCMI 1792 2048 0 = 112 ∧ pointCMI 1 14 0 = pointCMI 1 14 1792 + pointCMI 1 14 2048 + pointCMI 1792 2048 0 + 9) ∧
(have outside := List.filter (fun d => !near (Nat.testBit 1) d) heawood.pairs;
have cmi := List.map (fun d => pointCMI (2 ^ d.1) (2 ^ d.2) 1) outside;
outside.length = 24 ∧
(cmi.all fun x => x == 44) = true ∧
entry 16383 - entry 1 = 1488 ∧ cmi.sum = 1056 ∧ entry 16383 - entry 1 = cmi.sum + 432) ∧
(∀ {B M : ℝ} {h : Table heawood},
History heawood B M h → h (seen heawood 9159) + 26 * B ≤ h (seen heawood 455) + h (seen heawood 9091)) ∧
(∀ {M : ℝ} {h : Table heawood},
History heawood (72 / 256) M h → (∀ m ∈ [455, 9091, 9159], h (seen heawood m) = ↑(entry m) / 256) → False) ∧
(∀ {B M : ℝ} {h : Table heawood},
History heawood B M h →
RhoFloor.Track92.residual h 1 = 1488 / 256 →
(∀ (i : heawood.Item),
near (Nat.testBit 1) (heawood.pairs.get i) = false → asks heawood (RhoFloor.Track92.residual h) (i, 1) = 44 / 256) →
False) ∧
(quartets.all fun q => decide (Good q)) = true ∧
(∀ {K : Type} [inst : Field K] {P : RhoFloor.Track85.Board} {B M : ℕ} (R : Routing P B M K) (s : Set (Site P))
(x : Input P B K),
x ∈ (observe R s).ker ↔
(∀ (e : P.Wire × Fin M), Sum.inl e.1 ∈ s → R.edge x e = 0) ∧ ∀ (i : P.Item × Fin B), Sum.inr i.1 ∈ s → x i = 0) ∧
(∀ {K : Type} [inst : Field K] {P : RhoFloor.Track85.Board} {B M : ℕ} (R : Routing P B M K), Poly (score R)) ∧
(∀ {K : Type} [inst : Field K] {P : RhoFloor.Track85.Board} {B M : ℕ} (R : Routing P B M K),
History P (↑B) (↑M) (score R)) ∧
(∀ {K : Type} [inst : Field K] {P : RhoFloor.Track85.Board} {B M : ℕ} {A : ℕ → Type}
[inst_1 : (v : ℕ) → AddCommGroup (A v)] [inst_2 : (v : ℕ) → Module K (A v)] (C : (P.ports B M).LinearND A K),
∃ h, History P (↑B) (↑M) h) ∧
(∀ {B M : ℝ} {h : Table heawood}, History heawood B M h → RhoFloor.Track92.residual h 0 = 28 * B) ∧
(∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : Table P},
History P B M h →
∀ (i : P.Item),
(P.pairs.get i).1 ≠ (P.pairs.get i).2 →
∀ (s : ℕ → Bool),
near s (P.pairs.get i) = true → h (RhoFloor.Track92.star P s ∪ {Sum.inr i}) ≤ h (RhoFloor.Track92.star P s)) ∧
(∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : Table P},
History P B M h →
(∀ (i : P.Item), (P.pairs.get i).1 ≠ (P.pairs.get i).2) →
∀ (m : ℕ), RhoFloor.Track92.residual h m = h Set.univ - h (view P m)) ∧
(∀ (P : RhoFloor.Track85.Board) (a b : ℕ), seen P (a ||| b) = seen P a ∪ seen P b) ∧
(∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : Table P},
History P B M h →
∀ (a b : ℕ) (p : P.Item → Prop) [inst : DecidablePred p],
(∀ (i : P.Item), p i → near a.testBit (P.pairs.get i) = true ∧ near b.testBit (P.pairs.get i) = true) →
RhoFloor.Track92.residual h a + RhoFloor.Track92.residual h b - RhoFloor.Track92.residual h (a ||| b) +
(↑(Fintype.card { i // p i }) - ↑P.pairs.length) * B ≤
0) ∧
(∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : Table P},
History P B M h → ∀ (r u v : ℕ), 0 ≤ J (RhoFloor.Track92.residual h) r u v) ∧
(∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : Table P},
History P B M h →
∀ (s : ℕ) (l : List (P.Item × ℕ)),
Adaptive P s l → RhoFloor.Track92.residual h s ≤ (List.map (asks P (RhoFloor.Track92.residual h)) l).sum) ∧
(∀ {ι K X : Type} [inst : DecidableEq ι] [inst_1 : Field K] [inst_2 : AddCommGroup X] [inst_3 : Module K X]
[inst_4 : FiniteDimensional K X] (U : ι → Submodule K X), Polymatroid (ranks U)) ∧
Polymatroid scalar ∧
(side scalar false = ranks (columns fScalar.toBoardCode) ∧ side scalar true = ranks (columns nScalar.toBoardCode)) ∧
RateOne scalar ∧
(∀ (φ : Profile Joint →ₗ[ℝ] ℝ), Universal φ → 0 ≤ φ scalar) ∧
((∃ h, RateOne h ∧ ∀ (φ : Profile Joint →ₗ[ℝ] ℝ), Universal φ → 0 ≤ φ h) ∧ ¬attainable 1) ∧
(∀ (K : Type) [inst : Field K] (B : ℕ),
Module.finrank K ↥(A K B) = B ∧
Module.finrank K ↥(B₀ K B) = B ∧
Module.finrank K ↥(C K B) = B ∧ Module.finrank K (Row K B) = 3 * B ∧ A K B ⊔ B₀ K B ⊔ C K B = ⊤) ∧
(∀ {K : Type} [inst : Field K] {B : ℕ} {x : Row K B}, x ∈ A K B ⊔ B₀ K B → x.2.2 = 0) ∧
(∀ {K : Type} [inst : Field K] {B : ℕ} {x : Row K B}, x ∈ A K B ⊔ C K B → x.2.1 = 0) ∧
(∀ {K : Type} [inst : Field K] {B : ℕ} {x : Row K B}, x ∈ B₀ K B ⊔ C K B → x.1 = 0) ∧
(∀ {K : Type} [inst : Field K] {X : Type} [inst_1 : AddCommGroup X] [inst_2 : Module K X] [FiniteDimensional K X]
{D S P : Submodule K X}, D ≤ S ⊔ P → Disjoint D P → Module.finrank K ↥D ≤ Module.finrank K ↥(S ⊓ (D ⊔ P))) ∧
(∀ {K : Type} [inst : Field K] {B M : ℕ} (r : BoardCode K B M),
2 * B ≤ Module.finrank K ↥(middle r) + Module.finrank K ↥r.S) ∧
(∀ {K : Type} [inst : Field K] {B M : ℕ} (r : BoardCode K B M),
∀ x ∈ middle r, (x.1, x.2.1, 0) ∈ r.U ∧ (x.1, 0, x.2.2) ∈ r.V) ∧
(∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : Table P},
History P B M h → ∀ (σ : Symmetry P), History P B M (h ∘ relabel σ)) ∧
(∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : Table P},
History P B M h → ∃ c q, 0 < c ∧ History P (c * B) (c * M) q ∧ Invariant P q) ∧
(∀ {B M : ℝ} {h : Table tutte},
History tutte B M h →
∀ (q : Quartet),
Good q →
sumR h q ≤ 4 * (9 * M - 72 * B) ∧
ledger h (RhoFloor.Track92.inner q) ≤ sumW h q ∧
4 * B - cost h q.core q.z ≤ sumR h q - ledger h (RhoFloor.Track92.inner q) ∧
6 * (4 * B + cost h q.core q.z) + sumW h q ≤ 6 * sumR h q ∧ 4 * B ≤ sumR h q) ∧
(∀ {B M : ℝ} {h : Table tutte}, History tutte B M h → 73 * B ≤ 9 * M) ∧
(∀ (h : Table tutte) (f : Quartet → List (ℕ × ℕ)) (l : List Quartet),
(List.map (fun q => ledger h (f q)) l).sum = ledger h (List.flatMap f l)) ∧
(∀ {B M : ℝ} {h : Table tutte},
History tutte B M h → 120 * B ≤ ledger h (List.flatMap RhoFloor.Track92.inner quartets)) ∧
(∀ {B M : ℝ} {h : Table tutte}, History tutte B M h → 883 * B ≤ 108 * M) ∧
(∀ {B M : ℝ} {h : Table tutte}, History tutte B M h → 0 < M → B / M ≤ 108 / 883 ∧ 108 / 883 < 11 / 89) ∧
(tutte.pairs[17]? = some (2, 6) ∧
hops.length = 12 ∧
hops.Nodup ∧
detour.Nodup ∧
detour.head? = some 2 ∧
detour.getLast? = some 6 ∧
List.map (fun p => (min p.1 p.2, max p.1 p.2)) (detour.zip detour.tail) =
List.map (fun e => tutte.edges[e]?.getD (0, 0)) hops ∧
List.filter (fun i => !anchors i) (List.range 10) = [0, 1, 2, 3] ∧
slotOverlap 0 1 = [1] ∧
slotOverlap 1 2 = [8] ∧ slotOverlap 2 3 = [2] ∧ slotOverlap 3 0 = [7] ∧ slotOverlap 0 2 = [] ∧ slotOverlap 1 3 = []) ∧
(chartPairs.length = 45 ∧
chartTriples.length = 120 ∧
(∀ (t : Bool), (chartPairs ++ chartTriples).all (localLift t) = true) ∧ localLift false (List.range 10) = true) ∧
(∀ (t : Bool) (s : List ℕ) (u v : ℕ) (x : ZMod 3),
scale t s u ≠ 0 ∧ scale t s v / scale t s u * (scale t s u * x) = scale t s v * x) ∧
(∀ (t : Bool) (s : List ℕ) (a : Finset (Fin 13)),
Module.finrank (ZMod 3) ↥(Submodule.span (ZMod 3) (routeCoefficient t s '' ↑a)) = if a.Nonempty then 1 else 0) ∧
(∀ (p z : ℕ → ZMod 3),
(∀ i ∈ List.range 4, ∀ e ∈ hops, visible i e = true → gain true i e * p i = z e) → p 0 = -p 0 ∧ p 0 = 0) ∧
((∀ (s : Fin 8),
(∃ a b c, ((↑s).testBit 0 = true → a < b) ∧ ((↑s).testBit 1 = true → b < c) ∧ ((↑s).testBit 2 = true → c < a)) ↔
↑s ≠ 7) ∧
¬∃ a b c, a < b ∧ b < c ∧ c < a) ∧
(∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : Table P},
History P B M h →
∀ (m c n : ℕ),
Isolated P m c →
(∀ (j : Site P), near n.testBit (ends P j) = (near m.testBit (ends P j) || near (fun i => !c.testBit i) (ends P j))) →
RhoFloor.Track92.residual h m = RhoFloor.Track92.residual h (m ||| c) + RhoFloor.Track92.residual h n) ∧
(∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : Table P},
History P B M h →
∀ (m : ℕ), (∀ (i : P.Item), near m.testBit (P.pairs.get i) = true) → RhoFloor.Track92.residual h m = 0) ∧
(∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : Table P},
History P B M h →
∀ (m c n : ℕ),
(Isolated P m c ∧ n = m ||| c ∧ ∀ (i : P.Item), near (fun j => !c.testBit j) (P.pairs.get i) = true) →
RhoFloor.Track92.residual h m = RhoFloor.Track92.residual h n) ∧
(∀ {P : RhoFloor.Track85.Board} {B M : ℝ} {h : Table P},
History P B M h →
∀ (k : ℕ) (colors ms : List ℕ) (cost : ℕ),
Fits P k colors ms cost → ∑ j, h (seen P (ms[↑j]?.getD 0)) ≤ h Set.univ + ↑cost * M) ∧
∀ {h : Table heawood},
Invariant heawood h → ∀ (m n j : ℕ), sameMask m n j → RhoFloor.Track92.residual h n = RhoFloor.Track92.residual h m
```
