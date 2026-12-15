# Track 76 · Proofs and certificate boundaries

All declaration names below are relative to `RhoFloor.Track76`. The exact conjunction in `track76_master_capstone` uses the types and proof constants of the component theorems. The quantitative conclusions below distinguish general Lean implications, finite certificates checked by reduction, and their graph interpretations.

## 1. Shortest latency and sub-wraparound (9B-2C, 10A-1A/B)

### Metric data and causality

Use a finite vertex type V, a finite index I of independent messages and a field F. Work in one connected component with finite source distances. Components with demands can be treated separately. For `G : Geometry V I g`, adjacency is symmetric. For each source, distance is zero exactly there, changes by one across every adjacency, and every positive distance descends along a neighbor. For deletion of u, `avoid u i v` vanishes at the surviving source and increases by at most one along surviving directed steps. The last field is

```lean
girth : ∀ i {z u v}, adj z u → adj v u → z ≠ v →
  dist i z + 1 = dist i u → g ≤ dist i u + avoid u i v + 1
```

For ordinary graph distances choose punctured shortest paths, using g for an unreachable vertex. The shortest approach through z and an approach through v avoiding u until arrival contain a cycle through u. Removing common portions can only shorten it. This explains the local hypothesis. The Lean development uses the displayed certificate directly, without a conversion theorem from a graph library's girth definition.

A packet p is a single linear functional on the B coordinates of every i. It has positive time at most T on an oriented adjacency. The causal and decoding clauses in `Code` use the kernel criterion. A nonzero output requires a nonzero local input or an earlier nonzero received symbol. This is exactly the zero-kernel condition for a linear map to factor through the observation map. For each edge, `Code.Budget` identifies the two endpoints and bounds the number of assigned packets in both directions combined by M c(e). Repeating a source or a vertex does not identify the independent message coordinates.

### Propagation

1. `Code.trace` traces a nonzero observation to a source within the time horizon. `Code.punctured` does the same with vertex u deleted if u has seen nothing through that horizon. Both arguments induct on time. `Code.mask_agree` applies this to a difference of inputs.
2. For depth j the frontier on z→u contains the sources at distances j−1 and j respectively. `Geometry.near` bounds the punctured distance on the nearer side by ordinary distance. `Geometry.unique` excludes two geodesic predecessors when twice the distance is less than g.
3. A vector is silent at depth j if every packet by time j+s vanishes after masking to its own frontier. For 0 < j and j+j+s < g, `Code.quiet_branch` proves no observation at u from an input masked to one incoming branch. Take the first nonzero arrival. Entry through its own branch contradicts silence. Otherwise punctured tracing gives an approach through a different port short enough to contradict the girth certificate.
4. In `Code.quiet_shell` the shell input is the sum of its disjoint incoming branches. `Code.advance` keeps precisely the branches other than the next edge, propagating silence to depth j+1. For the last shell, `Code.finish` either uses this argument again or, if s ≤ 1, uses parity and the ordinary light cone directly. The latter handles multiple shortest approaches at girth exactly 2d. Finally `Code.direct_sum` shows the only silent vector is zero.

### Counting

Assume `1 ≤ j ≤ d`, exact demand distances `(len : ∀ i, G.dist i (G.dst i) = d)`, the stopping condition `(stop : T ≤ d + s)`, and the girth disjunction `(hg : (s ≤ 1 ∧ 2*d ≤ g) ∨ 2*d + s < g)`. Under these hypotheses, `Code.hops` constructs the linear map of a masked input to its active packets and uses injectivity to obtain `|I| B ≤` the number of active packets at each depth `1 ≤ j ≤ d`. An active packet has time in [j,j+s], a nonempty frontier and a nonzero masked functional. `Code.Separate s` means

```lean
∀ p j k, C.active s j p → C.active s k p → j % 2 = k % 2
```

By `Code.separate`, s = 0 or `OneSide G` suffices. The latter is `∀ i i' v, G.dist i v % 2 = G.dist i' v % 2`. For fixed p, map j to ⌊(time(p)−j)/2⌋. This is injective on active depths by parity. `Code.overlap`, `Code.congestion` and `Code.Budget.total` therefore give

B d |I| ≤ (⌊s/2⌋+1) |P| ≤ (⌊s/2⌋+1) M ∑ c(e).

With finite V,I,P,E, `C : Code G P F B T`, `H : C.Budget c M`, `(_hd : 2 ≤ d)` and `(len : ∀ i, G.dist i (G.dst i) = d)`, the specializations are as follows.

* `Code.shortest_path` takes `(hg : 2*d ≤ g)` and `(stop : T ≤ d)`.
* `Code.parity_protected` takes `(hg : 2*d ≤ g)`, `(stop : T ≤ d+1)` and `(side : OneSide G)`.
* `Code.sub_wraparound` takes `(ht : d ≤ T)`, `(hg : 2*d + 2*((T-d)/2) + 2 ≤ g)` and `(side : OneSide G)`. Put s = T−d. The proof needs 2d+s < g, including the odd excess case.

Integer counts require no division. Interpret R = B/M for B,M ≥ 1 and divide by d |I| for nonempty I. This uses the total-budget normalization of 10A. Multiplying the budget by the message dimension instead would cancel the desired rate.

### Boundary examples

In `Butterfly.rounds` the sides are {0,1,2} and {3,4,5}. Sources 0 and 3 demand delivery at 1 and 4. In round one 3 sends y to 0 and 1 while 0 sends x to 5. In round two 0 sends x+y to 4 while 5 forwards x to 2. In round three 4 forwards the sum to 1 and 2 forwards x to 4. The cycle 3–0–4–1–3 has length four, and both demands have distance two. `Butterfly.geometry` checks the seven-edge layout. `Butterfly.phase_collision` checks binary decoding and the two nonzero projections of the same bridge use. `Butterfly.mux_zero` shows each of 16 one-bit summaries identifies two data inputs distinguished by some selector. `Butterfly.linear_eight` constructs a working summary for every linear function of the three bits.

## 2. Cages, spectra and finite routing

`Cages.heawood_geometry` and `Cages.tutte_geometry` check the cubic adjacency lists, bipartition, distinct endpoints through radius d−1 and three nonbacktracking walks to each far vertex at d. There are respectively 14·4/2 and 30·8/2 unordered far pairs. Both orientations of all such paths give six copies per pair. `Cages.heawood_load` and `Cages.tutte_load` check the packed edge sums at loads 24 and 64. Even before division by capacity, each edge can appear at most 2d·2^(d−1) times by extending both ends at each position. This is below the encoding base 128. The verifier separately counts ordinary edge traversals with rational weights. `Cages.cage_rates` matches uniform distance upper bounds.

* `Cages.heawood_latency` uses `Geometry V I 6`, `(size : card I = 28)`, `(unit : ∑ e, c e = 21)`, exact distance 3, `OneSide G` and T ≤ 4. It gives 4B ≤ M.
* `Cages.tutte_latency` uses `Geometry V I 8`, `(size : card I = 120)`, `(unit : ∑ e, c e = 45)`, exact distance 4 and `(time : T ≤ 4 ∨ T ≤ 5 ∧ C.Separate 1)`. It gives 32B ≤ 3M. With `(size : card I = 60)`, `OneSide G` and T ≤ 5, `Cages.tutte_one_part` gives 16B ≤ 3M. The full instance uses both parts. Arbitrary mixed five-round codes are outside the proof.

The graph checks and the parametric latency applications are independent Lean declarations. The verifier constructs both incidence graphs from their definitions and checks the punctured inequalities. On Heawood, `Fano.fano_min` minimizes 3·supply−demand per line for each of the 128 point masks. `Fano.fano_cut` sums the resulting lower bounds for any choice of line bits. `Fano.fano_tight` gives the cut with 6 supply and 18 demand edges.

For Tutte–Coxeter, write A for incidence adjacency. `Cages.tutte_cube` checks A³ = 4A + J_cross, `Cages.tutte_demand` checks the opposite-pair Laplacian 6I + A² − J_side, and `Cages.tutte_extremizer` supplies a nonzero side-centered +2 eigenvector. The following is the spectral argument.

1. Subtract both side means α, β to get y. On that subspace A is self-adjoint and A³ = 4A. Hence ‖A²y‖² = 4‖Ay‖². Expand ‖A²y−4y‖² and ‖Ay−2y‖² to get ‖Ay‖² ≤ 4‖y‖² and ⟨Ay,y⟩ ≤ 2‖y‖².
2. The supply energy is 45(α−β)² + 3‖y‖² − ⟨Ay,y⟩ ≥ ‖y‖². Demand energy is 6‖y‖² + ‖Ay‖² ≤ 10‖y‖². The normalized +2 vector attains both centered extrema. The other nonconstant side mode has supply eigenvalue 6 and demand eigenvalue 0.
3. Thus λ₂ = 1, the maximal demand eigenvalue is 10, and cut ≥ 1/10 > 3/32. `Spectral.centered`, `Spectral.exact_spectrum` and `Spectral.tutte_cut` prove the inner-product statements given self-adjointness, the centered cubic relation and, for equality, a unit eigenvector. The identification of this abstract space with centered incidence vectors is the calculation above.

`Spectral.projective` proves for real q ≥ 2 that (q+1)/(3q²) < 1/(q+√q) = (q+1−√q)/(q²+√q). It uses (√q)²=q and √q<q. `Spectral.order_nine` checks 20/243 < 1/12 exactly. The interpretation as a spectral cut comparison presupposes the plane incidence parameters.

For Petersen, `Finite.petersen_primal` packs 26 units per demand in 16 slots. `Finite.petersen_dual` checks integral edge prices and distance potentials. `Rates.metric_bound` multiplies each commodity conservation identity by its potential and sums both directions against each unit edge budget. `Rates.petersen_upper` instantiates it with total price 13 and total demand distance 8. `Finite.petersen_cut` checks all 512 masks modulo complementation, with equality at mask 134. Demand order is (2,5), (1,3), (7,8).

## 3. Linear AFKL and algebraic cuts (9B-1A, 9B-2A)

`Fourier.Pairing` requires a symmetric, additive-to-multiplicative, separating pairing with χ(0,b)=1. Translate the sum of a nontrivial character by a point where its value differs from one. `Fourier.orthogonal` then forces zero. Multiplying the row-negated transform by a diagonal character and the original transform gives |I| times the shift matrix by `Fourier.glue_identity`. `Fourier.inverse` and `Fourier.dft_shift` use `(hn : (card I : F) ≠ 0)`. The cyclic pairing takes `[NeZero n]` and `(h : IsPrimitiveRoot ω n)`. The Walsh pairing uses binary dot products with `(h : (2:F) ≠ 0)`. Every binary index equals its own negative, yielding `Fourier.hadamard_shift`.

A circuit gate is a linear functional with zero output if all local inputs and predecessor values vanish. The two copies use the same circuit and the same ports. Only the bridge multipliers depend on the shift. `Fourier.Circuit.acyclic` orders the second copy after the first, `Fourier.Circuit.local_gate` proves local dependence and `Fourier.Circuit.scalar_shifts` computes the scaled output at −(c+a) for input c. `Fourier.transitive` proves uniqueness of the translating parameter. This is the scalar reduction. No unconditional circuit lower bound or characteristic-two multiplier complexity estimate follows from it alone.

For square terminal transfer and an ordered finite edge type, `KM.schur` assumes `(dag : ∀ e f, e ≤ f → D e f = 0)`. The block determinant with rows (I−D,B) and (−A,0) is det(A(I−D)⁻¹B) because the first diagonal block has determinant one. `KM.reverse` transposes the transfer. `KM.principal` restricts identity transfer along any injection. To recover a directed cut, take just the crossing demand indices. A nonzero permutation term must match columns for inside edge heads and crossing sources into rows for inside heads or departing edges. The local support conditions on A,B,D rule out all other matches. Cancel the inside-head count to obtain `KM.algebraic_cut`.

`Obstruction.all_directed` checks all 32 cuts for order 0<1<2<3<4. `Obstruction.twisted`, `Obstruction.twisted_transfer` and `Obstruction.determinant` exhibit a swap of indices 0 and 2 with determinant −1. `Obstruction.Wiring` includes both wire inputs at each gate, including local side information at vertex 2. Testing the first two basis vectors forces two nonzero factors in the forbidden cross entry. `Obstruction.no_identity` and `Obstruction.obstruction` prove the contradiction over every field.

## 4. Reversal and the mixer correction (9B-2B)

For k ≥ 2, route weight 1/k along sᵢ–a–b–tᵢ. For every j ≠ i, route weight 1/(2k) on each of sᵢ–cⱼ–tⱼ–b–tᵢ and sᵢ–a–sⱼ–cᵢ–tᵢ. `Reversal.Node.reversals` checks adjacency. `Reversal.isolated` gives total delivery 1, bridge and entry/exit loads 1, bypass load 1/k, and mixer output load (k−1)/k.

**Why unit delivery is not the unrestricted optimum for k ≥ 3.** For each triple of distinct indices i,j,l add sᵢ–cⱼ–sₗ–cᵢ–tᵢ with weight 1/[k(k−1)(k−2)]. There are (k−1)(k−2) such routes per terminal and 3(k−2) uses of a fixed bypass. `Reversal.Node.extra`, `Reversal.partners_size`, `Reversal.third_size`, `Reversal.double_count`, `Reversal.terminal_load` and `Reversal.bypass_load` verify the paths and multiplicities. Delivery becomes 1+1/k. Each mixer output is saturated and each bypass has load 1/k+3/[k(k−1)] ≤ 1. `Reversal.Node.mixer_cut` identifies exactly the bridge and k mixer outputs as crossing the cut containing all sources, a and all mixers. `Reversal.mixer_upper` uses `(hk : 0 < k)` and `(cut : k * R ≤ k+1)`. At k = 2, `Reversal.pair_cut` separates both demands on exactly two links. These are local path, load and cut certificates, with the standard cut inequality applied to obtain optimality.

For the cascade, `Reversal.localStep` tracks spine mass W, reversed mass Q and shared load Λ. It sends them to (3W/4+1/4, 3Q/4+1/4, Λ+(W−Q)/4−Q/4+1/4). The subtraction accounts for immediate traversal cancellation. From (1,0,0), `Reversal.cascade` gives (1,1−(3/4)ᴸ,2(1−(3/4)ᴸ)). `Reversal.third`, `Reversal.overload` and `Reversal.cascade_limit` give 37/32, the strict threshold L ≥ 3 and the limit 2.

At each square (p,a,q,t), commodity 2 goes from p to q in two halves via a and t. The lateral commodity goes from s through a to t in two halves via p and q. `Reversal.square` checks telescoping on both routes. `Reversal.zigzag` checks the segment budget and zero shared load. `Reversal.join_squares` telescopes the continuing route through L squares. For L = 1 the cut {s₁,c₂,t₂} has two crossing pairs and edges. For L ≥ 2 use {a₁,b₁,s₂,t₁,t₃}, separating three pairs on three edges. `Reversal.ladder_upper` takes the corresponding cut inequality as input. The full graph assembly and local update interpretation are described here. Lean treats the mass recurrence and the stage certificates directly. The verifier builds all global routes and checks the cuts up to L = 32.

## 5. Vertex gluing, cuts and subdivision (10A-3A, 10A-3C, 10A-2A)

`Ports.Relation` specifies complete local accepting states with matching edge values and soundness for every matching assignment. Splice two accepting configurations across S whenever their crossing edge labels agree. Every local view remains valid. Soundness identifies all separated message coordinates. `Ports.Relation.hybrid` needs no cardinality assumptions. `Ports.Relation.hybrid_cut` counts an injection from crossing messages to crossing slots for finite I,E,Q with `(hq : 1 < card Q)`. For arbitrary fields, `Ports.LinearND.linear_cut` injects the crossing coordinate space linearly by extending by zero and restricting a linear lift.

In `Ports.LinearND`, each vertex has a vector space of local accepting states, linear source, sink and edge observations, soundness and a linear section of the global message projection. Such a section can be chosen for a surjective linear projection. The map `glue` subtracts the two edge observations in each scalar slot. Its kernel W consists of accepting assignments. `U v` is the image of W in local edge observations, of rank equal to that of the corresponding family of functionals. It factors through the local space. With finite V,E and finite-dimensional local spaces, rank-nullity yields `Ports.LinearND.vertex_gluing`

∑ dim Uᵥ ≤ ∑ dim Aᵥ = dim W + rank glue ≤ dim W + |E|.

For finite I,E assume `(supply : ∀ e, side (G.l e) ≠ side (G.r e))`, `(intra : ∀ i, side (G.s i) = side (G.t i))` and `(sep : ∀ i, G.s i ≠ G.t i)`. There is a shorter proof of the doubled bound. Take independent x,y. Use the lift of x on the first color, zero on the other, and perturb each source vertex by the lift of just its y coordinates. If the edges match, soundness and the equal-color condition force y = 0. Each edge then has zero value on the lifted side. A singleton splice forces x = 0. Thus glue after this test map is injective on two message spaces. See `Ports.LinearND.zero_edges`, `Ports.LinearND.test_injective` and `Ports.LinearND.intra_part`.

`Rates.nd_rates` substitutes the slot counts (4B,6M), (6B,8M) and (6B,9M). `Finite.k23_flow`, `Finite.missing_flow` and `Finite.full_flow` give exact primal routings and cuts. `Routing.private_slots` checks two-hop schedules at (B,M) = (6,8), (4,6), (3,4). `Routing.forwarding` constructs a linear accepting relation over any field for an arbitrary two-hop plan, with an equality constraint on each private slot. `Routing.attainable` supplies the code on its slot graph. The rates are 3/4, 2/3 and 3/4, below cuts 1, 3/4 and 1.

`Transcript.polymatroid` checks all elementary monotonicity and diminishing-return rows of the 1024-entry integer rank table. `Transcript.cut_markov` checks all 32 cut-mask determinations and conditional independences. `Transcript.source_budget` checks independent source coordinates of rank 22 and edge ranks 26. `Transcript.violation` evaluates (58+58+52+52+52−88)/26 = 92/13 at rate 11/13. This is a witness for the tested inequalities. No universal Ingleton claim for arbitrary tuples is needed.

`Cuts.mediant` multiplies r dⱼ ≤ cⱼ by nonnegative weights and divides by the positive weighted denominator. `Cuts.cut_cone_min` places all weight on a generator k satisfying 0 < dₖ and cₖ = r dₖ. Specialize the index type to cuts, with c and d their crossing totals. Zero-demand generators do not cause division by zero.

`Subdivision.avoids_leaves` uses the second distinct incident cycle edge at a visited vertex. `Subdivision.padding` assumes positive padding only on leaf edges and ∑ len < b, giving doubled cycle length < 2b. `Subdivision.whole_path` propagates equal membership across every degree-two internal vertex of a private replacement path. `Subdivision.scale_minimum` scales an attained minimum on a fixed path or cycle family. `Subdivision.ratio` cancels a positive uniform length multiplier with b > 0. The private path correspondence applies to cycles and paths joining original terminals.

## 6. Copy extensions, Matúš and Vamós (9A-2A, 9A-3A)

Use finite bit masks and real ranks. `Poly` requires zero at the empty mask, monotonicity under union and every conditional mutual information nonnegative. `Matus.Copies h` fixes the ABCD marginal on masks below 16, an available initial extension Z=C and fresh polymatroid extensions for the two copy operations. Odd steps preserve ABZ and impose I(Z,CD | AB)=0. Even steps preserve BCZ and impose I(Z,AD | BC)=0. Existence of such extensions is the copy hypothesis.

`Matus.odd_master` and `Matus.even_master` are exact linear identities in the 32 entropy coordinates with integer coefficients, proved by ring normalization over the reals. Their right sides each contain two special CMIs and the eight terms of `Matus.common`. `Matus.odd_sub` and `Matus.even_sub` are the two companion identities. The verifier compares coefficient vectors over the integers. The chain rule and nonnegativity remove the smaller copy error terms. In `Matus.odd_copy` and `Matus.even_copy` this gives the two transition inequalities.

Write Σ = I(B,C | A)+I(A,B | C), and Ing = I(A,B | C)+I(A,B | D)+I(C,D)−I(A,B). With commas denoting mutual information arguments, define Mₛ = s Ing + I(A,C | B) + s(s+1)Σ/2. At s = 0 the boundary term is I(A,C | B) and the current auxiliary sum is Σ. `Matus.alternating` inductively bounds the next boundary CMI by Mₛ and the auxiliary sum available for the next transition by (s+1)Σ. The disjunction records which copy to use. `Matus.all_s` drops the nonnegative boundary CMI to prove 0 ≤ Mₛ for every natural s.

`Matus.Vamos h R U` has exactly these rows. Singletons A,B,C are ≥ 2R. Pairs AB, BC, AD, BD are ≤ 3 and AC ≤ U. CD, ABC, ABD are ≥ 4R. `Matus.vamos_rows` bounds Ing by U+12−16R, I(A,C | B) by 6−6R, and Σ by 2U+6−12R. `Matus.vamos_dual` substitutes these into one inequality `(m : 0 ≤ value h s)`. `Matus.symmetric_upper` sets U = 3 and `Matus.asymmetric_upper` sets U = 6R−3. The resulting bounds are (6s²+21s+6)/(6s²+22s+6) and (9s+6)/(10s+6). `Matus.ingleton_limits` gives 15/16 and 9/10 under nonnegative Ing.

For s ≥ 1, `Matus.attains_v1` and `Matus.attains_v3` produce four-variable polymatroids in which the pair and singleton rows are tight, the reference ordering attains equality (`value h s = 0`), and every singleton ordering satisfies `0 ≤ Mₛ`. `Matus.ray_poly` and `Matus.ray_orders` check three integral endpoints. `Matus.mix_poly` interpolates them, and `Matus.order_minimum` shows the reference order is weakest in value by combining three comparisons with nonnegative coefficients. `Matus.tight_test` evaluates the reference expression. These are relaxation witnesses, with no entropic realization asserted. `Matus.v1_sharp`, `Matus.v3_decreasing`, `Matus.v1_limit` and `Matus.v3_limit` establish the unique positive-integer minimum 33/34 for V1, strict decrease for V3 and respective limits 1 and 9/10.

## 7. Bidirectional cuts and Shannon certificates (9A-1A/B/D)

`Cuts.bcs_iff` uses arbitrary finite vertices, edges and demands, with `(hc : ∀ e, 0 ≤ c e)` and `(hd : ∀ i, 0 ≤ d i)`. The latter already includes the proposed rate. `Cuts.cut_necessary` adds the complementary inequalities. For sufficiency set b to the demand divergence. Its sum is zero. Every cut has −c(∂S) ≤ b(S). `Cuts.hoffman` minimizes the squared divergence residual on the compact box [−c,c]. An exchange along one edge shows every edge crossing the positive-residual set is saturated toward that set. `Cuts.flux` gives a contradiction unless the positive set is empty. Zero total residual now gives divergence exactly b. The two capacities (c+w)/2 and (c−w)/2 satisfy every directional constraint at once. This supplies the simultaneous existence argument missing from a pairwise slack check.

On the planar instance the supply graph omits (2,3) and the three demands are (0,1), (4,5), (2,3). `Finite.planar_flow` checks the 8/7 routing and unit metric as well as the 4/3 cut. In `Shannon.nine_terms`, assume `Poly h`, `(cl : ∀ m, h m = h (close m))`, `(source : h 4 = R)` and `(joint : h 7 = 3*R)`. In bit order X₀,X₁,X₂,O₂,I₂,O₃,I₃,M_AB,M_BA the residual of six marginal entropies minus the six CMIs is

h64 − h68 + h136 − h140 + h304 + h204 + h4 + 3h0 = 7R.

The three capacity rows h8+h16 ≤ 2, h32+h64 ≤ 2 and h128+h256 ≤ 4 therefore give `Shannon.directional` with all nine dual weights 1/7. The matching rate comes from the routing certificate.

`Shannon.peel` proves that after deleting descending arcs a remaining source cannot reach the sink of a descending pair whose source has minimum remaining level. `Shannon.pde_rows` checks six potential rows in the fixed edge order. `Shannon.planar_pde` combines them with weights (2,1,1,1,2,1)/20 and the nonnegative two-direction unit budgets. `Shannon.pde_feasible` checks capacities (10,0,5,5,6,4,4,6,0,10,5,5,4,6,10,0)/10 against all 4096 four-level assignments. With three peeled demands four levels suffice by assigning each vertex the first peeled sink it can reach, with a final level for none. Remaining arcs cannot decrease that level. This argument identifies the finite potential formulation with progressive peeling.

For Heawood, edges have point-minus-line offsets 0,1,3 modulo seven. Demand offsets 2,4 go point to line, 5,6 in reverse. At shift k use point 4+k and line 5+k for the two stars. Give the point star, residual cycle and line star levels (2,1,0) and (0,2,1). `Fano.flag_audit` checks the orientation count and 14 selected demands per potential. `Fano.edge_audit` checks that after weights 1 and 3 every directed edge has coefficient six. This avoids assuming the cyclic action is edge-transitive. `Fano.balanced` takes each of the fourteen resulting inequalities and xᵢ+yᵢ ≤ 1 on each of 21 edges, so 392R ≤ 126 and R ≤ 9/28 < 1/3.
