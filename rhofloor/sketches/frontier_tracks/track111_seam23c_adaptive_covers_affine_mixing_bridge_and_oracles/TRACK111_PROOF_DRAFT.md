# Track 111 proof draft · Seam 23C

This document follows the [original argument](../../blueprints/seam_23c_escaping_ordered_covers_and_5n_oracles/SEAM_REPORT.md). The [signature ledger](TRACK111_BRIEF.md) is the precise Lean contract. The formalization treats cells, functions, linear maps, finite languages and wire counts directly. Machine implementation and the translation from raw netlists to semantic data are discussed separately below.

### Revision pins and probe clarification

The two relative report links in the frozen Seam 23C report do not resolve at base `11fe92c0`. Both reports are present on `main` and resolve there upon integration. The following pins identify the versions used for this track.

| Seam | Paper revision | Integration revision on main |
|---|---|---|
| 22A | [36810bc](https://github.com/futurepaul/bitcoinmath/blob/36810bcc3ff791da828eeaf4a3894f0b7593167f/rhofloor/sketches/blueprints/seam_22a_dual_fourier_past_1p185_and_paired_3n/SEAM_REPORT.md) | [Track 108 at 3b12190](https://github.com/futurepaul/bitcoinmath/blob/3b12190343a0d296d578a3efcecde0d046d40133/rhofloor/sketches/frontier_tracks/track108_seam22a_dual_fourier_past_1p185_and_paired_3n/PROOF_DRAFT.md) |
| 22B | [91b79b9](https://github.com/futurepaul/bitcoinmath/blob/91b79b9a7fc393378fa187d0b7212c5652b6fe2f/rhofloor/sketches/blueprints/seam_22b_explicit_short_list_enp_charged_screening/SEAM_REPORT.md) | [Track 107 at 4955aec](https://github.com/futurepaul/bitcoinmath/blob/4955aec8e7e064d1562d019cc6550845e9fadc98/rhofloor/sketches/frontier_tracks/track107_seam22b_explicit_short_list_enp_charged_screening/PROOF_DRAFT.md) |

The comment at `probe_seam23c.py:211` calls the second adaptive sample deterministic. The loop at line 149 retains both hidden coins. On all zeros, `adaptive_graph(12, 6, 0)` has **two** accepting boundary paths after parallel labels are collapsed. The independent fixed-coin replay has one and checks uniqueness on every accepted word. Both variants choose locations adaptively. Both frozen inputs are unchanged.

## 1. Uniform projections

Use s = 5N or ⌈N^(11/10)⌉, a = ⌈log₂(s+N+2)⌉, b = (2s+1)a+4s, d = ⌈log₂(2b)⌉, M = 2^d. Padding and the convention that even disconnected records must be legal are important for the degree example.

In `Spectrum`, the input to `spectral_edges` consists of the nonconstant Fourier coordinates of the two indicators, their squared norm bounds, the diagonal expression for the centered edge mass, and the eigenvalue bound. Taking absolute values and applying Cauchy–Schwarz gives

    e ≤ pq + (δ/2)√(pq).

The linear emission on edge (u,i) is the column functional applied to the sum of its endpoint labels. At a nonzero row dependence, each touched vertex sees a nonzero vector in the local kernel. If all such vectors weigh more than δh, counting incidences on each side gives pδ,qδ ≤ e. Substituting gives e ≤ (e/δ)² + e/2, hence e ≥ δ²/2. With δ = 2⁻²⁰, any dependence supported within θM rows, θ = δ²/4 = 2⁻⁴², is impossible. In `uniform_projection` the incidence reduction is the explicit `touch` input for a dual kernel element. Injectivity of the dual map yields surjectivity. Translation by a lift of the difference of targets gives an equivalence of fibers. This works for each selected set without choosing an order.

### Cost and existence

For h = 2^(48+⌈log₂(d²)⌉), R = M/h and k ≤ h/4096, the label dimension is at most M/2048. For high and low minterm counts A and B, packet size L and packet count J, the charged bounds are

    G = 2(A+B)+v+JL2^L+kA(J+1)
    G× = 2(A+B)+kA
    E = 2h+d+(v+k)h+v+3k+1.

The last XORs over packets are free of nonlinear products but charged in G. `lookup_split` uses JL ≤ B+L. The leading term costs at most 2kAB/L, while the remaining terms have a polynomial times 2^(3d/4) envelope. `packet_scale` uses d ≤ 10L and M ≤ 16sd. For a vanishing k/h, `lookup_little` proves o(s) given a negligible remainder. At the fixed rate the same calculation gives a constant fraction, not o(s). The nonlinear bill is o(N/a) by `nonlinear_little` with the 7d/8 lower exponent. At the power budget log₂(N/a) = (10/11)d−O(log d) and at the linear budget it is d−O(log d). These estimates explain the envelope inputs.

The probabilistic search for the shift multiset and local matrix remains a paper construction. The bad-event bounds are 2(R−1) exp(−hδ²/8) and 2^(−k)(e/δ)^(δh), with Euler's e here. They go to zero with the paper's fixed and shrinking parameters. The code checks sufficient integer inequalities at the six large scales. Lean starts at the spectral, incidence and growth hypotheses. It does not formalize the random search or synthesize a netlist from it.

## 2. Adaptive order, history, and small seeds

For any reachable trimmed vertex, fix one accepting suffix. Every prefix can be spliced to this suffix and must contribute its exact complement. Thus the visited set is fixed and a boundary pair determines its set difference. In `cartesian_paths` each choice of one realizable label per pair must concatenate to a legal complete word. Projecting the resulting word recovers every choice, giving an injection. This premise rules out a filter that consults a free record to reject a splice.

For a trajectory let Lᵢ denote its piece label counts, qᵢ its lengths, and E the set of possible pairs over all graphs and stages. Under saving Δ, 2^Δ ∏Lᵢ ≤ 2^M. If |E|^T < 2^Δ some Lᵢ|E| < 2^qᵢ. Each such event has probability below 1/|E| on the whole source by flatness, even if the trajectory is selected adaptively. Their union cannot cover. `adaptive_bound` gives the exact integer version and `saving_log` yields

    Δ ≤ T(2W + log₂(H₀T)).

This applies with unequal lengths summing to M. For first-crossing cuts, space the thresholds at most t apart and assume the overshoot is at most Q with Q ≤ t. Each piece starts at or beyond its first threshold and ends at most Q past the next, so its length is at most t + Q ≤ 2t by `overshoot`. Width per exact size gains a factor Q+1. At early acceptance, suffixes avoid the union of all incoming visited sets. Dummy choices fill each missing difference and all remaining sink positions. The edge identity, vacuous dummy constraint and sum of chain lengths in `Paths` are the local completion argument. Trimming and expansion into graph vertices are paper steps.

For a single hash the sum of floor-half fiber sizes gives disjoint collisions. Partition each side of a pair of hashes into 16 equal parts. A largest cell has at least M/256 edges. At K divisible by 16 and M ≥ 64K this supplies q = K/4 edges whose endpoint labels use at most K/8 dimensions. The order can vary with the hash.

### Free-history boundary

Rank the next 64-bit block among blocks of the same weight by decreasing frequency in the current prefix fiber, breaking ties by value. The codeword is the block at this rank in a fixed enumeration of that weight. Equal-weight words differ by a coordinate permutation. The actual prefix can be decoded from prior emitted values recursively. The next permutation can therefore depend on information absent from the charged state.

An exceptional rank ≥ 2^48 forces a loss of a factor at least 2^48 by summing the frequencies ahead of it. `conditional_rank` and `mass_telescope` give 48e ≤ 32T for e exceptional blocks when the initial fiber is at most 2^(32T) and the final fiber is positive. Ordinary codes have at most 65·2^48 possibilities, in fact fewer since weight zero has only one choice. This is below 2^55. With e ≤ 2T/3, each exceptional mask gives at most 2^(64e+55(T−e)) ≤ 2^(61T) words. Even counting 2^T masks, `small_history_machine` gives 2^(62T), saving 2T = M/32. A block counter plus a fixed-size block register uses O(log M) charged bits. This counts the possible codes. Choosing ranks and decoding the history are unrestricted computations in this countermodel.

### Bias

For Zᵢ = ⟨a′,(b′)^i⟩ a mask sums to a polynomial evaluation under the dot product. A nonzero evaluation pairs signs by translation. A nonzero degree-<D polynomial has at most D roots. Over 2^m elements this bounds the absolute bias by D/2^m < 2^(−2q) with m = 2q+⌈log₂(D+1)⌉. The point-indicator expansion gives an upper atom 2^(−q)+2^(−2q). With H₀T2^(2W+3) ≤ 2^loss and loss = ηq rounded conservatively, `bias_union` gives the strict union bound H₀T2^(2W−loss)(1+2^(−q)) < 1. Field construction, degree and nonzero mask conditions, nondegeneracy and indicator expansion are stated inputs or paper steps. The replay enumerates the entire 8-bit field example.

## 3. Indexed affine mixing

Ordinary records cost (3a+4)g+6(v₀+g). Raw mode sends the r retained births, the v₀ retention flags and Q output bits. Since r ≤ w ≤ g and (3a+10)(g−w) ≥ Q, this costs at most the ordinary allowance. The sum of birth counts is at most s and the sum of incoming counts is at most w(P−1). Including the header gives

    D₀ = (3a+10)s + 6w(P−1) + (2a+1)P.

Expanding the products bilinearly puts the outputs in the span of public products and extra columns. Adding unit vectors for exceptional blocks costs at most Q⌊P/4⌋ extra dimensions. There are at most 2^P choices of exceptional set. The sufficient initial mass test for a union with additional mass U is

    2^(B₀N+1+⌈log₂H₀⌉) (2^D₀ + 2^(P+⌊M/2⌋+Q⌊P/4⌋)) + U < 2^M.

Counts include multiplicities. Path filtering in the original bit order and restriction of basis coefficients produce additive counts. The deterministic walk chooses the smaller child with ties going to zero. At depth M its integer mass vanishes. The abstract walk uses total additive masses, which can be extended past the leaves by putting all mass in one child. A complete unrolling adds at most 16^(2^D−1)(d+2)^(2^D) trees. Lean proves the payload, dimension, walk and tree recurrences. Honest serialization, decoding and the time to compute those masses are interface obligations.

### Functional strictness

Use the empty library to include the old class. For the easy linear space use high minterms on one side and low minterms times column bits on the other. Including ones gives dimension at most 2(A+1)(Bk+1). Doubling the factoring cost by at most 2kA preserves the nonlinear bound. All crossing nonlinear gates can be charged globally. `affine_separation` uses this inclusion of V in the larger class, a flat source, fixed-label splicing, and an old per-graph limit 2^D₀. It returns an actual word of V outside the old class. With each fixed width constant, the state term is O(N), negligible against M. `eventual_separation` makes the gap explicit with D₀ ≤ 4M/5 and fixed T.

For the concrete example take N = Q = 16384, s = 81920, a = 17, d = 23, P = 512, w = 1. Lean groups the even and odd coordinates into two 11-vectors and leaves one coordinate unused. The output is their dot product. Its second difference is the paired bilinear form. Evaluating against each unit vector proves that the map from the 22 active coordinates to the dual is injective. Restricting the inputs loses at most nine dimensions on each side, by rank-nullity and the dual annihilator. The resulting rank is at least 22−18 = 4 on every affine block. A function of two affine readings has their common kernel in its radical, so it has rank at most two.

The output must remain active across all cuts. If a different parent is retained twice it shares a cut with the output, violating width one. Even two parents leave at least 510 blocks on which the output only sees two affine readings. `width_one_separation` excludes every such decomposition. For the larger class split the first seven pairs from the last four. The nine high address bits determine the latter sum Y. The former sum Z is private to each block. Dictionaries (1,Y) and (1,Z) suffice. Compute seven products, six XORs, eight gates for a nine-literal selector and one binary gate with Y hardwired in its truth code. Combine blocks with 511 XORs. Only affine readout needs to cross a cut. The cost is 512(7+6+8+1)+511 = 11775. `finite_features` and `indexed_quadratic` prove the high address factorization and identity. The verifier checks every output bit and a dimension-14 subspace attaining rank four.

### The three tests

The cost for a total weight t is

    P[2(Q/L+L)+r+Σ_{i=1}^j (i−1) binom(L,i)+2Q/L] + 2⌊t/j⌋ + 3(P−1).

The packet count uses at most one residual group per high row plus one group per j selected entries. Independent private circuits and a balanced selector suffice, with at most three crossing gates per selector level. The asymptotic choice L near 256r, j near r/64 and t ≤ M/2^18 is also tested at the six finite scales. Encoding arbitrary assignments on a fixed support and reading them back gives 2^|support| different words. The pivot solution uses at most the rank many positions, also when a consistent system is the final transcript of adaptive choices. Finally the zero-mass singleton misses every word with a counted certificate. All three tests refer to the enlarged structured image. Hardness against unrestricted B_N does not follow.

## 4. Counting bridge

The hierarchy checker pays a guess plus the sum of the call times. If G+J max Tᵢ ≤ 2^(e+p) and e+p ≤ m−⌈log₂m⌉+K, the clock fits with factor 2^K. At m ≤ d, m > 4, a b-bit guess with M ≤ 4b already costs more than 2^m/m. The ratio 1.0000019 lies strictly below 524288/524287. A direct transfer still needs an invertible schedule, the uniform honest filling list and the checker contradiction at arbitrarily late YES lengths. The last of these is the interface to the hierarchy and projected PCP argument. `direct_list_transfer` preserves the schedule and honest-list hypotheses.

For chunks, multiply cᵢ₊₁2^qᵢ ≤ cᵢ2^ℓᵢ. The final count is zero when Σℓᵢ < M−b. The exact path 2^(b−i) truncated to one after step b shows equality permits one survivor. For minimum estimated children the additive and relative factors are r = 1/2+ε and r = (1+ξ)/2. The proved endpoint is

    c_M ≤ 2^b r^M + τ(1−r^M)/(1−r).

Below one it forces zero. With b−h+1 steps at r = 1/2, count error η2^b is acceptable for 4η2^b ≤ 2^h. At most 2^h survivors cannot occupy all 2^(h+1) injected completions when more than h bits remain. A density at most η allows zero as every subsequent answer. This last observation concerns the information in the estimate.

### Correct triangular threshold

For u ≤ 2t the second exponent (2287t−766u)/2000 is at least 755t/2000. The same lower bound on the minimum holds **if and only if** u ≥ 755t/2000. At t = 1 and u = 0 the minimum is zero. The frozen paper states the bound for the second exponent. The stronger unqualified minimum inequality in the formalization request is false. Both `triangular` and `minimum_counterexample` are included.

### Literal comparator and reductions

Reserve a constant-one output. Vary first operand pointers and keep second operands legal. The predicate on these fields is a product of thresholds mᵢ = d+2+i. There are at least ⌊s/2⌋ odd counts. On each selected a-bit field the top ANF coefficient is the parity of mᵢ. Multiplication across disjoint groups factors the parity sum. In `Degree`, `Vanish S d` means that the evaluation sum of any product of fewer than d distinct available wires vanishes. The base case pairs inputs using a nonzero vector in the kernel of the selected affine readings. Adding a sum preserves this property, and adding a product costs one level. Idempotence accounts for repeated wires. The recurrence permits arbitrary reuse. A final affine output plus a function of u linear forms has zero top parity on more than max(1,u) variables. Hence the restriction forces both t+1 and max(1,u) to be at least a⌊s/2⌋. The lower bound applies to this exact predicate and encoding.

`aggregate_screen` uses all-first-i existential queries and sentinels 0,D+1. The answer tape argument gives at most 2^k candidates for k answers. An error at the half budget could be corrected by the sparse construction and an XOR, contradicting hardness. The inversion dichotomies produce a missing image or a root. The doubling and stretch-one gate budgets are d(g+3u) and du(g+3), respectively. Inverting the doubling tree takes at most (2^d−1)(u+1) additional NP calls. For stretch one, inverting the final chain adds at most u(u+1) calls, giving a combined bound of (2^d−1+u)(u+1) beyond screening (22B §2.2). The simulation of a successful root by multiplexers is explicit as a cost hypothesis. A generator gated by a zero prefix preserves a hit while the mass of a particular one-bit event can fall to 2^(−N). Comparing against all list words recognizes the complementary range in O(M(D+1)) gates.

## 5. Normalized clocks

If some completion admits an accepting witness, `force_query` freezes that witness’s cells to their values in the chosen completion. The YES answer then persists on every remaining completion. Otherwise the NO answer already holds on every completion and requires no additional constraints. In `simultaneous_storage`, a stage first obtains the forced output tables and the set of already touched prefixes. The embedding into the remaining slots is chosen only then. An increasing sequence of partial oracles has a total completion by taking every cell ever fixed to true and setting the rest false.

The erased explicit-query convention charges each newly touched long cell at least r(n) written symbols. With Jₙ ≤ √n and the corresponding bound on the sum of time constants, the finite geometric sum gives

    Rₙ+Jₙ ≤ 3·2^((1+c)n)/√n < 2^(r(n)−n)

eventually when r(n) ≥ (2+c)n−K. The polynomial saving absorbs the fixed 2^K even at equality of exponents. Thus 5n includes c = 3. `all_clocks_schedule` constructs an eventually increasing minorant and an unbounded schedule below a superlinear effective cap. Padding to a different verifying oracle for each language changes the clock convention. The inequality in `padded_clock` allows polynomial degree depending on the simulated exponent.

For 1 ≤ C < 2+c choose an integer D > C+3, k = ⌈log₂(Dn)⌉. Distribute candidates by index modulo 2^(n−k). Each block gets at most 1+⌊N₀/2^(n−k)⌋ candidates where N₀ counts all permitted prefixes, including optional complements. The quotient is at most 8Dn·2^((C−2)n). The equivalent paper bound before complement doubling is 1+2^((C′−2)n+k+1) with C < C′ < 2+c. There are 2^(2^k) possible restrictions. `literal_failure` proves the holes and per-block clock together for every polynomial overhead. Below C = 1 there is no room for the suffix. This establishes the literal layout threshold at the level of forced storage and diagonal tables.

For general restrictions, an earlier point rules out at most one setting for each next subcube. The greedy induction in `disjoint_tests` maintains all previous assigned values. The finite menu ledger counts gate headers, wire symbols, selected IDs and the wide pointers. With B designated gates and O(n/log n) wide wires it is linear. The least frequent k sources have at most Ck occurrences at total multiplicity Cn. This handles any fixed number of arbitrary signed projection gates by designating them. The geometric descendant bound also works for F^D = O(n/log² n). A bounded ratio on a subsequence gives one diagonalizer for the fixed linear bound. The converse uses the increasing superlinear schedule. The criterion for projection-only collapse across all clocks is min(s,f)/n → ∞. The Lean theorem `projection_criterion` expresses the subsequence equivalence. The machine interpretation uses the coding and time arguments just given.

## 6. Mixed circuits and the recursive consequence

Let s₀ be the cost of a circuit computing the test word. If s₀ > 2n then 3s₀ > 6n ≥ 5n−5 by arithmetic (`above_budget`). Hence assume s₀ ≤ 2n. Trimming dead gates leaves cost s ≤ s₀. Each oracle gate pays its arity, so every such arity is at most s ≤ 2n and falls within the range of the Test 2 menu.

Set h = ⌊log₂(n/8)⌋ and k = ⌈log₂(4n)⌉. `universal_tests` takes axis embeddings and sufficient room for disjoint allocation. Its request type lists a separate subcube for every prescribed small truth table and one for each large menu hole. One can use the same number of outside settings for all requests by restricting the outside choices to 2^(n−k). Take no small labels outside the desired dimensions. The menu has at most

    4(2n+1) 2^(2n) (1+4nk)^(k+1) < 2^(2^k)

elements eventually. The factors cover the postprocessing map, arity, constants, and signed variable placements. The total allocated points are bounded by 2^(n/8+O(log² n)). Sorting the restrictions and scanning for gaps costs 2^(2n+o(n)), which fits any fixed c > 2 in this model.

### From a trimmed network to the Lean flow

Count every occurrence, including repeated pins. Each raw source has one virtual incoming mark. At each vertex use j incoming marks, u other incoming wires, c units carried along marked paths, f outgoing occurrences and o in {0,1} indicating an oracle gate. The output alone has f = 0. A single mark continues exactly when f = 1. A merger ends all j ≥ 2 marks. The carried side cost u+c continues only on a forwarded mark.

After removing dead vertices, summing arities counts all outgoing occurrences plus constant pins. Summing virtual and real inputs gives the charge identity in `mixed_lower_bound`. A raw source contributes 1, a binary gate contributes 2, and an oracle gate of arity a contributes a+1 after adding o. Thus the sum is |V|+s. Every forwarded mark and carried unit has a unique destination. These are the incidence equalities in the Lean theorem. They imply the exact excess r+g+n = s+1, where r is the sum of positive fan-out excesses plus constant pins.

The two local flow inequalities charge one missing mark at a branch or at the sink and count all credits spent at a merger. A fork pays for f wires with 2(f−1) credits. Constants are prepaid. A nonbranching unmarked gate with no incoming mark must consume an ordinary wire. A nonbranching merger may produce one extra. Summing gives n ≤ r+1+Σjᵢ and Σbᵢ ≤ 2r+m.

Each marked path has no other outgoing wire before the merger. Thus every unmarked side pin entering one of these paths or the merger is independent of the j marked variables. Fixing outside inputs gives unary preprocessing on the paths and unary postprocessing after the merger, including reconvergence. This is the semantic cut interface of `universal_mixed`. The AND and XOR restrictions contradict the kernel enumeration of all 16 binary operations and all unary choices. Hence m ≤ g.

If a merger received at least k marks, keep k of their variables free and pin all other inputs. The oracle then receives constants and at most k signed variable pins. Its arity is at most 2n, so every resulting restriction, including unary postprocessing, belongs to the menu. This contradicts the hole required by Test 2 on these k variables.

For ℓ = min(j,h), fixing b side bits and j−ℓ additional marks gives at most 2^(b+j−ℓ+1)+2 restrictions by `side_decoder`, including both constant postprocessings. Test 1 requires 2^(2^ℓ). Consequently b ≥ 2^ℓ−1−(j−ℓ). For j ≤ h use 4j ≤ 4+2^j and otherwise use 5k ≤ 2^h. In either case 4j ≤ 5+b. Finally

    4n ≤ 4r+4+5m+Σbᵢ ≤ 6r+6g+4,
    3s₀ ≥ 3s ≥ 5n−5.

This argument uses no computational hardness conjecture. The kernel proof covers the finite universal tests and the implication for the marked-flow and cut representation. It does not define a graph parser or extract those data automatically from arbitrary Boolean netlists. The independent DAG replay checks the translation on sampled networks with sharing, repeated inputs, unary gates and constants.

### What universal collapse would entail

The first failing advice string is canonical. If a uniform indexed table search fits the class, containment for this one selected language precludes infinitely many bad slices. Applying this at n = ⌊N/D⌋ separately for each D yields o(N) on padded unary slices. The complexity-class closure reasoning is an input to `first_failure`.

Using m = ⌊n/(2C)⌋, description bits have common width

    u = (2C−1)m + 2C + ⌈log₂(2C)⌉ + ⌈log₂((m+2)^4)⌉ + K.

A padded oracle lookup uses Cm+1 bits. The description width increases strictly. The overhead is eventually at most m/2 and both widths are bounded by αn with α = 1−1/(4C). A polynomial interpreter with copies of the two auxiliary circuits gives the recurrence captured by `Simulation`. Under this recurrence and the ordinary truth-table leaf bound, `fixed_depth` proves an eventual exponent α^j+ε for every fixed j and positive ε. It pulls eventual statements back along both width maps separately. The polynomial overhead is absorbed at each fixed step. Then `subexponential` first fixes the requested exponent and chooses j large enough. No threshold uniform across languages is assumed.

The AVOID implication requires the compiler, accessibility of the selected hole and a purported polynomial-time NP-oracle selector. The small-cap test is conditional on the network hypotheses of Tomar Theorem 8.1(b) as cited in the frozen report. Replacing accessible oracle gates by their truth functions and folding constants costs at most 2Cn wires. Under the cited lower bound this excludes the eventual cap f(n) ≤ ε₂꜀n. None of those hypotheses enter the mixed price proof. The unrestricted mixed 5n question remains open.
