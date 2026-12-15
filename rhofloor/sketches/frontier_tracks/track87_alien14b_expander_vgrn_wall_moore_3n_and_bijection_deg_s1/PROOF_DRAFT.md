# Proof guide for Track 87

The statements in [BRIEF.md](BRIEF.md) fix the quantifiers, including all finite type instances. Natural subtraction in Lean truncates at zero. The estimates below use ordinary subtraction when the hypotheses ensure nonnegativity. No claim of uniqueness of an optimizing point, algorithmic running time, or experimental priority is needed.

## 1. Cuts, covers and the Heawood certificate

### Counting with labels

A `Pairs V E` has two unequal endpoints for each index. Multiplicity is by index. In cut arguments the order of the two endpoints is immaterial. Write c for any real number satisfying `CutBound G D c`, which quantifies over **every** vertex set. This permits substitution of the minimum cut ratio when it exists. Empty-demand cuts then satisfy the inequality automatically.

Delete the edges touching S. The profile of a vertex consists of all sets containing it that are constant along the surviving edges. Different profiles are equivalent to a separating cut of this kind. Complement the cut if the differing coordinate is oriented backwards. This implements connected-component labels without choosing representatives. Vertices of S are isolated, as witnessed by singleton cuts.

For every finite label map, the sum of cut sizes of its fibers is twice the number of differently labeled pairs. Apply this equality to both G and D, then divide the summed cut inequalities by two. With profile labels the edge count is exactly touch(S) and the demand count is forced(S). With identity labels the result is c|I| ≤ |E|. These are `touch_exact`, `subset_bound` and `normalization`.

Let m = |E| > 0, T = Σ touch(Cᵢ), a = Σ forced(Cᵢ) − |I|, k = T/m, η = c|I|/m. The real ratio is (T−m)/a. All ratio conclusions require a > 0. The infinite-value convention for nonpositive a is outside this real definition. Summing the subset inequalities gives ca ≤ T−c|I|. For k > 1 the latter right side is positive, so cross multiplication gives

    c(k−1)/(k−η) ≤ (T−m)/a.

For c ≥ 0 and k ≥ 2 one has 2(k−1) ≥ k−η, giving the half-cut floor. Every family indexed by centers with v ∈ Cᵥ includes each loopless edge at both endpoints. This covers all radii and girths. No growth or disjointness hypothesis enters the proof.

For a partition by finite labels, T−m is the number of edges joining distinct labels. Assume d > 0 bounds all singleton degrees, φ ≥ 0 bounds edge expansion from below for sets of size at most half, and c ≥ 0. Every small block C satisfies

    φ c forced(C) ≤ φ touch(C) ≤ φ d |C| ≤ d cut(C).

At most one block is larger. Its excess over the right side is at most φc|I|. Summation and double counting give φca ≤ 2d(T−m). The result covers empty label fibers and irregular graphs under the stated bounds. There is no spectral theorem hypothesis hidden in the argument.

### Causality and the distinction between two covers

`Protocol` fixes ordered transmissions before a natural horizon, source and destination vertices on each physical edge, and a deterministic send function of the complete source vector. Its locality rule compares vectors agreeing on the sender's own sources and all earlier incoming packets. Decoding is the analogous implication at the receiver after the last packet. Every source vector is allowed. `Information` supplies a real-valued function on pairs of source and packet sets. It charges each source subset exactly its cardinality times B, is monotone under deterministic dependence, is submodular, and bounds the joint entropy of all packets on a physical edge by one. This is a Shannon model with one directed source per demand index. Packet schedules may be interactive and nonlinear.

If vectors x,y agree on the observed packets touching S, splice them by a cut separating a forced demand. Use x for the sources inside the cut and y for those outside. Every crossing transmission touches S. Induction on transmission time shows that on the spliced vector each receiver sees the packets of its own side. The outside decoder must recover both the inside value and its value under y. This proves `rectangle` pointwise. Dependence gives the forced-message lower bound, and deterministic encoding gives equality at the full vertex set. Apply submodularity to both packet sets augmented with the same common forced sources. Discard the other intersection variables by monotonicity. This yields the common-information row of `entropy_shannon`. Taking no added sources and using the inclusion of packet intersections gives vertex submodularity.

The upper bound on a sum of cluster entropies requires care. The induction in Stage 1, Theorem 1B part (1), uses the reverse of Shannon submodularity. For the partition proof, instead augment each block's observed packets with its own originating sources. At time t write δ for the entropy gained on that edge since its previous prefix. If the sender is in the block, locality makes the gain of the augmented view zero. A receiver-only block gains at most δ by submodularity, since its previous view contains the previous history of the edge. A packet entirely outside adds nothing. For a partition, at most one receiver-only block occurs, and then the edge crosses. Telescoping gives `partition_capacity`, even if the two directions on an edge are correlated.

For an overlapping **vertex** cover there is a stronger accounting proof. Let paid(S,t) be the sum of the individual edge-prefix entropies for touched edges. Initially assign vertex v weight minus B times its originating demand count. At each transmission increase only the sender's weight by δ. The same one-step argument proves `deficit`

    view(S,t) + Σ_{v∈S} wᵥ ≤ paid(S,t),
    Σ_v wᵥ = paid(V,t) − |I|B.

At the final time every complement of a singleton touches every edge. Its observed entropy is |I|B. Subtracting the displayed relations shows each final weight is nonnegative. A vertex cover counts every weight at least once. It also counts every nonnegative unused edge budget at least once. Adding both estimates gives Σ h(Cᵢ)−h(V) ≤ T−m, whence `vertex_rate` for a > 0.

Covering just the edges is insufficient. Take a four-leaf star with center 4 and demands 0→2 and 1→3. The two paths are edge-disjoint and a singleton cut attains one. Use clusters {0,1}, {2,3}, {0}. They touch every edge, T = 5, a = 3, η = 1/2. The ratio 1/3 equals the general floor and lies below half the cut. `star_cut` and `star_example` prove these numerical claims. Routing the two independent symbols through the center achieves rate one, so the ratio cannot upper-bound protocols for this edge cover. The routing interpretation here is elementary and separate from the two Lean statements.

### Heawood graph, dual and primal

Number points and lines by nonzero three-bit vectors in increasing order, with vertices 0 through 6 and 7 through 13 respectively. Incidence means even parity of their bitwise intersection. The complement across the two parts gives 28 demands. Each has a length-three path, and a shorter path is ruled out by nonincidence and bipartiteness. The two endpoint tables are checked against the generated incidence lists. The 32 cut bands each check 512 masks by kernel reduction. `heawood_cut` assembles them using quotient and remainder. Mask 1419 has six crossing edges and eighteen crossing demands, proving the minimum 1/3 in `tight_cut`.

Average h over all vertex permutations lifting to permutations of the two pair sets up to endpoint swaps. The identity gives positive cardinality. Right multiplication by each such permutation is injective and therefore bijective on the finite indexing set. Transporting surviving cuts and reindexing demands preserves common forced mass. Pulling a partition back by the inverse preserves the crossing count. Consequently the averaged functional satisfies the same submodular, common-information, total and partition constraints. The proof needs no assumption about the order of this group.

The label certificates pack permutations and their left inverses in five-bit fields. Each equality checks the inverse, both endpoint relations and image membership. The seven submodular diamonds below give intersection, first set, second set and union masks respectively.

    158    414   8350   8606
    1438  1950   9630  10142
    30     158    286    414
    414   1438   8606   9630
    1950  3998  10142  12190
    8350  8606  10398  10654
    128    130    136    138

Pairs of masks (138,8212) and (128,85) each touch four common demands. Nonnegative B lets us retain just those four. For each of masks 213 and 3935 the proof checks a separating cut for every demand. The total row is equality. The five-block partition consists of masks 136, 1281, 2066, 4672 and 8228, with twelve crossing edges. The singleton partition has 21 crossing edges. These give the fourteen hypotheses of `heawood_dual` in `heawood_rate`, with no generic LP feasibility assumption on the protocol.

In row order the weights are 1/16, 3/64, five copies of 1/32, 5/224, 1/48, three copies of 1/64, 1/96 and 1/672. The coefficient of B becomes one and every entropy coefficient vanishes. The right side is 12/48+21/672 = 9/32 < 1/3.

Separately, `feasible` is the literal 6,074-row finite LP. Each row uses four 13-bit fields with index in the low eight bits and coefficient magnitude in the next five. The first two are positive, the last two negative. The high bits store the integer right side. Slot 0 is B. Empty-set entropy is omitted. The remaining slots follow increasing least orbit representatives. A candidate point is stored in 12-bit fields in units of 1/256. The kernel checks every integer row, and `primal_feasible` transports the inequalities to the reals. Applying the same dual to fourteen rows of this LP proves `IsGreatest` for its rate projection, including the five reported coordinates of this candidate.

The independent Python check constructs the 336 incidence symmetries from bases and interchange of the two parts, labels the 146 orbits and regenerates the constraints from component searches. It checks equality of row sets, all finite rational inequalities, the separated common-information row and the dual combination. The link from this particular packed LP to that enumeration is checked in Python. The direct Lean protocol bound does not need the enumeration. No entropic realizability, exhaustive non-Shannon optimality or network-capacity equality follows.

## 2. Separation, cubic detection and uniform construction

### Counting and circuit ceilings

Write U = 2ⁿ and b(n,k) = k(2n+k+1)+n+k+1. Track 72 descriptions bound the number of k-cheap scalar functions by 2^b(n,k). Track 67 program power and the Track 61 product lemma put these functions in the degree k+1 Reed–Muller space. For a nonconstant function choose a nonzero difference. Its support is contained in two translates of the original support. Induction on degree gives weight at least U/2^(k+1). Apply this to the complement too. Constants are omitted from the output pool.

For a fixed output-pool function g of weight w, all size-w supports occur under precomposition by permutations. Choose one permutation per support. Map a bad permutation F and a support with representative e to the bad word g∘F and the permutation e⁻¹F. The pair reconstructs g∘e, hence the support, then F. This gives `orbit_bound` by finite cardinality. Union over the output pool and unimodality of binomial coefficients yield the sufficient test

    k+1 ≤ n,    2^(b(n,k)+b(n,j)) < choose(U, 2^(n−k−1)).

The result is a permutation satisfying `Separated F j k` and Tclean ≥ n+j+k. For k = 0 the central coefficient is at least 2^U/(U+1). Since U+1 < 2^(n+1) for n ≥ 1, the integer criterion in `balanced_lower` suffices. The numerical cases are kernel checked. Testing j+1 in Python only locates the limit of this count.

For at least two selected points, start a coordinate decision tree with a coordinate distinguishing two of them. It gives their selector with no AND gate. Insert each remaining point by splitting the leaf that currently represents it. Its old representative and the point differ at some coordinate. Multiplying the old leaf indicator by the corresponding bit test uses one new AND. This maintains a map g onto the selected points fixing those points, preserves the first split coordinate, and makes every f∘g available. Testing equality of the other n−1 coordinates costs n−2 ANDs. The total is n+|S|−4 for n ≥ 2.

For blocks of sizes a and b, compute all truth tables on each block. A compact program has dimension increase equal to its gate count, giving costs at most 2^a−a−1 and 2^b−b−1. Select the appropriate second-block truth table with 2^a parallel products. With a = ⌊n/2⌋ this proves the split-table ceiling. The indicator of k+1 zero output bits costs k on the output side and has support size 2^(n−k−1). For k+2 ≤ n both input ceilings apply and separation forces strict inequalities. For larger k, lower the budget to n−2 by monotonicity. The special case k = n−3 uses the stronger Track 82 plane obstruction when j ≥ n−3. Smaller j already gives the claimed bound.

For n ≥ 10, j = 2^⌊n/2⌋−(n+1) passes the balanced test and is at least 2^⌊n/2⌋/2. Every allowable j is less than 4·2^⌊n/2⌋. This establishes the order of the maximum over k and permutations. It does not assert that every k has the same scaling.

### Cubic characters

A nonzero combination of degree-three squarefree monomials is nonconstant by summation on a three-coordinate face isolating a nonzero coefficient. Its two level sets both have size at least U/8. There are 2^choose(n,3) coefficient vectors. The character sum over them is nonnegative on each support, by translation or triviality. Blind supports attain the full sum.

For weight w use p = w/U and q = 1−p. Expand the signed Bernoulli sum over a slice. Removing two points of opposite signs cancels both single-selection terms. The remaining terms have absolute weights q² and p². Repeat U/8 times. The adjacent-binomial ratio proves w is a mode, so its probability is at least 1/(U+1). When w and U−w are both at least 8b, the paired factor satisfies (q²+p²)^(U/8) ≤ exp(−b). This proves `slice_decay` and, after isolating the zero character, `fourier_count`.

With b = 2^(n−k−4), `detects_three` assumes k+5 ≤ n, b(n,k)+2 ≤ choose(n,3) and 3(b(n,k)+n+3) ≤ 4b. Here b(n,k) denotes the description length above. Use 2⁴ ≤ exp(1)³ to make each part of the union estimate at most one quarter. The surviving permutation meets Track 67's `Layout.Detects F 3 k`, giving Tclean ≥ 2n+k−5. For n ≥ 32 the integer bounds hold with k = n−2⌈log₂ n⌉−6. The resulting lower-bound ratio tends to three. This is an existence result only.

At n = 28 take k = 14. At n = 128 take k = 109. These give 65 and 360. For k = 118 the exponent b is just 64, so the Fourier estimate is vacuous. The arithmetic would give 369. This is a failure of that sufficient test, leaving existence at 118 open here.

### The explicit family specification

For n ≥ 262144 put q = ⌊n/512⌋, r = 3q, k = 13q, ℓ = ⌈log₂ n⌉ and m = ℓ+10. Track 67's logarithmic estimate gives 8192ℓ ≤ n, hence 10ℓ+119 ≤ q and m ≥ 28.

* Vandermonde convolution keeps the designated term when adjoining blocks. The tenth powers of choose(4096,24) and choose(512,3) dominate 2^2088 and 2^244. Combining ⌊q/8⌋ large blocks and q modulo eight small ones covers 2^(26q+ℓ) rows.
* Apply `ball_bound` with parameter 38 and extend to 512(q+1) coordinates. Kernel integer comparisons give (38^13·39^512)^20 ≤ 2^1749·38^10240 and 38·39^512 ≤ 2^25·38^512. Thus the radius k+1 ball has cardinality at most 2^(⌊1749q/20⌋+26).
* Set b = ⌊(⌊2269q/20⌋+m+18)/m⌋+1, L = ⌈35b/19⌉ and w = ⌈11m/5⌉. Then mb suffices for all row, column and three-way tag choices. The estimates 760(L−b)(⌊w/8⌋+1) ≥ 176mb and 589Lw ≤ 2415mb+1242m give strict distance above 2(k+1) and Lw+45q+5 ≤ n. The latter uses 31w ≤ 69m for m ≥ 28. Track 82's `gv_eight` supplies the inner code inequality.

These are the obligations to `Track82.allocate`. Its plan gives detection, an inverse and even sign. The clean cost bound follows directly from `moment_bound`. The Plan definition uses mathematical choice. This formalizes the uniform parameter rule and does not certify an implementation's resource usage or an optimum over all codes.

## 3. Inverse degree, rank and bias

### Two proofs of the degree bound

`inputs n ^ d` is the subspace of products of affine words up to degree d, including their sums. Over the two-element field expand the equality indicator as the product of yᵢ+(1+xᵢ). Summing against a word f gives the coefficient at t as the parity of f(x) times the product of 1+xᵢ over the complement of t.

For an inverse coordinate change variables by the permutation. The coordinate becomes xᵢ. The remaining factors are affine combinations of computed outputs. A forward program of cost at most s places their product in degree at most s+n−|t|. For |t| > s+1 the complete product has degree below n, so its sum vanishes by Track 67's parity lemma. This proves `inverse_degree` for arbitrary width and s, including zero.

Independently `affine_tree` gives an elimination principle for a joint depth-s affine decision tree. On each old cell replace both operands by affine words. Split on the first. Their product is then zero or the second operand on each child. Every prior wire retains its affine representative there. Each depth-j mask is a product of j affine tests. For `cell_push`, replace the forward coordinates on that cell by their affine representatives in the parity argument. The mask costs at most s in degree, an affine input word costs one, and the complement costs n−|t|. Summing the two child contributions reconstructs the parent. `tree_push` proves the inverse pullback bound for every affine word under an exact-length program.

`FeistelChain s` has width 2s+1. For i from one to s it adds the product of input coordinates 2i−2 and 2i−1 to coordinate 2i. All products are parallel and triangularity gives injectivity. On the output face fixing the positive even coordinates to zero, inverse coordinate 2s becomes the product of s+1 free bits. Its parity is one, impossible at degree s. Together with the upper theorem this also forces exact forward cost s.

### Linear directions and method bounds

Pull a shortest forward program back by the inverse. It starts with the inverse affine space and contains the ordinary inputs. Each gate adds at most one dimension, so the joint dimension is at most n+1+s. Since input affines belong to degree one, the quotient of the linear output span by its intersection with degree d−1 has rank at most s when d ≥ 2. For 2 ≤ d ≤ s+1 this caps the Boyar–Find expression at 2s−1.

`Flat K f` says the difference along each v in K is constant in x. Start with the full space. For each gate restrict to the kernel of each operand's constant difference, losing at most two dimensions. The product is then invariant. On the final K, v ↦ F(v)−F(0) is linear and injective by bijectivity. Its range supplies common flat directions for all inverse affine outputs. Thus n−dim K ≤ 2s for the resulting inverse space, independently of any matrix for the linear part.

For d ≥ 2 and f in the Track 58 degree-d space, `alternating_floor` lower-bounds bias by 2^(-max(0,n+2−dim K−d)). At d = 2, directions in K contribute one and the rest contribute nonnegatively. In the induction, v outside K makes the difference flat on K plus the span of v. This uses translation invariance of the difference in direction v over the binary field. The increase in dimension compensates exactly for the decrease in degree. Directions inside K again contribute one.

For `inverse_middle`, let s ≥ 1, 2 ≤ d ≤ s+1, A ≥ 1 and let O be a nonzero subspace of inverse affine outputs with `Gap d A O`. No nonzero member can be affine, so the joint dimension bound gives dim O ≤ s. A nonzero member and the bias floor force A+d ≤ 2s+2. Writing r = dim O, the integer expression is r+d−3+⌈A/d⌉. The inequality d(s+3−d) ≥ 2s+2 yields the cap 2s−1. The theorem also applies the actual Track 61 lower bound to each Track 58 circuit whose final wires contain O.

The relaxed arithmetic uses A+d ≤ 3s+1 and d(s+4−d) ≥ 3s+1 for d ≥ 3. At d = 2 it separately assumes A ≤ 2s, already available from the proved kernel estimate. A relaxed variable count alone would be insufficient. For example, s = r = 5, d = 2 and A = 14 give 11 > 10. These are ceilings on certificate values.

### Additional tree and matching checks

For a function assembled from affine leaves by depth-s affine tests, `piece_degree` gives degree at most s+1. Multiplication by its root test preserves this bound by idempotence, as formalized in `root_blade` with depth indexed as s+1. A nonconstant root is needed to interpret this as a nontrivial linear blade. The explicit four-cube matching covers every vertex once, differs in one bit per edge and has no nonzero closed linear mask. Python checks the degree-four wedge and contraction ranks in the 30 specified random assignments. Fourteen pass both tests. This sample calculation is separate from the Lean matching theorem and does not produce a bijection counterexample.

The formal claims concern the displayed algebraic, combinatorial, Shannon and coding theorems. Stage 1's other simulations, spectral estimates, numerical coding optimizations and empirical search counts are outside the capstone.
