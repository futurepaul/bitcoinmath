# Proof guide for Track 85

All references below are in `RhoFloor.Track85` unless a track number is given. The accompanying brief prints the complete theorem signatures in conjunction order. The finite checks in the proofs use kernel reduction. The Python replay is independent of the Lean build.

## 1. What a cluster observes

`Track76.Ports.LinearND` has arbitrary vertex modules over a field, linear end readings, a linear lift of any vector of independent messages to a matching state, and agreement of demand readings on **every** matching state. The vertex type need not be finite. Track 76 calls the kernel of the edge difference map `C.W`. Project it to the common edge coordinates and the source readings. This gives `Trace C`, finite-dimensional for finite edge and message index types. Even unused state coordinates in infinite-dimensional modules cause no problem. For any two-coloring, hybridize a realizing state with zero. If its crossing coordinates vanish, soundness makes all separated messages vanish. This is `trace_cut`.

Let `g` label clusters. Retain a set of edge slots containing all crossing slots. The view of label `k` projects the trace onto its retained incident slots and pads the rest with zeros. Take the product of the **ranges** of these maps, then subtract its two readings on each crossing slot. The resulting `defect` vanishes on `pack`, the joint observation of one trace. Conversely choose a realizing state for each component view. At vertex `v` use the local state from the realization indexed by `g v`. Internal edges agree within one realization. All other edges were retained and agree by the zero defect. The assembled state realizes the given views. This proves `splice`, including partitions with empty classes.

For finite slot, demand and label sets, rank-nullity now gives
\[
\sum_k \dim U_k = \operatorname{rank}(\mathrm{pack})+\operatorname{rank}(\mathrm{defect}).
\]
The second term is at most the crossing slot count. The first is at most the trace dimension and, for finite-dimensional `C.W`, at most its dimension. With all slots kept and each demand joining distinct vertices, `full_rank` proves that `pack` is injective on the trace. Its zero edge readings force every message to vanish by a cut separating its endpoints.

`Markov` groups slots crossing between fixed pairs of cluster labels. Give every cluster a separate global trace. The map `distribute` to its view is jointly onto. Project the difference of the two corresponding traces onto each group, using a consistent order of the two labels. The kernel agrees with that of `defect ∘ distribute` because reversing a slot changes at most its sign. Applying rank-nullity to both maps proves `bundle_identity`. For finitely many groups the rank is at most the sum of the group ranks. For two labels and one group the entire crossing image is reached by putting a realizing trace on one side and zero on the other. This gives `cut_markov` even with omitted internal slots. The common term is the rank of the retained joint view.

These arguments hold on the whole matching space. They neither replace global witnesses by independent choices at each edge nor require the lift to span that space. In particular, no inequality assumes local consistency on a tree always extends globally. The results apply to any BH26 instance satisfying the same linear model. The numerical construction of that separate instance is outside these theorems.

## 2. Rank certificates

A `Board` lists edges and demand pairs. Its vertex names are natural numbers, so unused vertices do not affect a reading. Edges occur with multiplicity. The slot types are the product of a list index with `Fin M` or `Fin B`. A bit mask selects entire edge bundles by tag and demand bundles by index plus offset. Define \(Q_a\) to be the subspace of traces with the selected entries zero, and \(h(a)=\dim T-\dim Q_a\) for \(T=\mathrm{Trace}\ C\).

* `entails a b p` checks that every edge in `b` and every edge whose endpoint labels in `p` differ belongs to `a`. Each demanded entry of `b` was already in `a` or has different labels. A binary cut isolating the first endpoint's label and `trace_cut` give \(Q_a\le Q_b\), hence \(h(b)\le h(a)\).
* If the union of `a,b` entails `u` and each individually entails `i`, then \(Q_a\cap Q_b\le Q_u\) and \(Q_a+Q_b\le Q_i\). The dimension formula gives \(h(u)+h(i)\le h(a)+h(b)\). For any `k` selected demand indices, projection onto their `k B` entries is onto by the code lift. Thus a common consequence containing those demands earns at least `k B`. An edge-only mask with `k` selected edges costs at most `k M`.
* For a partition, a local mask may use any subset of retained incident edges and no demands. The kernel of the cluster view is contained in the corresponding quiet space. The quiet space of the joint mask is contained in the kernel of `pack`. This gives `Board.partition` with the joint score plus `M` times the number of crossing edge occurrences on the right. The retained mask can also contain messages.

`Board.rows` proves these rules simultaneously for the actual score of **each** code. The concrete arithmetic lemmas apply the rules with explicit masks, partitions and separating labels. Thus no feasibility assumption on a candidate linear program enters an upper bound. The independent replay reconstructs components after deleting selected edges, checks each labeling as well, and adds the resulting signed inequalities.

### 2.1 Heawood

Points and lines are indexed modulo seven on opposite shores. The differences for incidence are `{0,1,3}`. Demands are all 28 nonflags. Write \(T(S)\) for the mask of edges touching \(S\) and \(H=h(E)\). For a vertex \(a\), let \(A\) be its four opposite nonneighbors, \(v=T(\{a\})\), \(b=T(A)\), \(s=b\cup v\), \(u=E\setminus v\).

Each neighbor of \(a\) has two other neighbors. Center a three-vertex star at each of these two vertices with leaves in \(A\). The two touching masks have four common forced demands. Their unions, one per neighbor of \(a\), share \(b\) and together cover \(u\). The masks \(b,v\) also force four demands in common. Three applications of the four-demand bound, two ordinary merges, and **twice** the bound for \(b,v\) yield
\[
  2h(s)+h(u)+20B\le 2h(v)+\sum_{\text{six stars}}h(T(\text{star})).
\]
For the seven listed incidence flags pairing all vertices, the corresponding two `s` masks cover all edges and each forces all demands. Use the common-demand inequality twice per flag. Pair the fourteen `u` masks by a different, nonincident matching and use it once per pair. Together these give \(21H+868B\) as a lower bound on the score sum of 28 singletons and 84 stars, counting multiplicity.

The 20 explicit packings give an upper bound \(20H+(16\cdot12+4\cdot15)M\). Sixteen have four stars and a two-vertex edge, and four have five singletons and three stars. Eight merges of paired two-vertex views give the required eight additional stars and eight singletons. The exact mask multiset cancels. Finally \(H\ge28B\), hence \(896B\le252M\) or \(32B\le9M\).

### 2.2 Two shores of a cluster partition

For the next three boards keep exactly the intercluster edges `z`. The clusters themselves have a bipartition, so the local masks from either shore cover `z`. Successively merge each shore's masks, counting common separated demands at every merge. If the gains total `a` and `b`, the local rank sum is at least \(2h(z)+(a+b)B\) and at most \(h(z)+|z|M\). The final separation certifies \(h(z)\ge k B\).

| Board | Cluster count | Crossing edges | First gain | Second gain | k | Result |
|---|---:|---:|---:|---:|---:|---:|
| `planar` | 6 | 8 | 2 | 2 | 3 | \(7B\le8M\) |
| `plane` | 8 | 34 | 30 | 30 | 111 | \(171B\le34M\) |
| `tutte` | 7 | 22 | 35 | 29 | 114 | \(178B\le22M\) |

`planar` uses `Track76.Finite.miss` and `triple`. For the plane the incidence differences are `{0,1,3,9}` modulo thirteen. For Tutte–Coxeter the points are two-element subsets of six symbols, the lines are perfect matchings, and membership gives incidence. Two points demand each other if they intersect. Two lines do so if they share no point. In both planes the Python check constructs homogeneous coordinates over the prime field from the orbit of \((1,0,0)\) under \((x,y,z)\mapsto(z,x+z,y)\). It checks every line against the kernels of nonzero forms up to scaling. It separately checks distances and girths on the actual lists. The Lean claims refer directly to the lists.

### 2.3 Petersen and its quotient

The full graph has outer cycle, inner pentagram, spokes and ordered demands `(5,9),(3,6),(8,7)`. The permutation `[2,3,8,6,1,7,4,5,9,0]` takes the Track 76 instance to this one up to ordering and reversing pairs. `Track76.Rates.petersen_upper` concerns flows. Here the coding upper bound is independent of it.

Use cluster labels `[0,0,0,1,1,4,3,5,6,2]`. Equivalently shrink edges `(0,1),(1,2),(3,4)`. This produces two copies of `(0,1)` and ten other edges, with demands `(2,4),(1,3),(5,6)` up to reversal. The contraction proposed in 12B with `(0,4)` and `(2,7)` instead has no doubled edge. Both Lean proofs directly use the correct edge lists and partitions. The three suppressed internal edges of the full graph share unused tag 63. The parallel edges share bit zero and count twice toward the cost.

In both files the first row charges `12 M`. Six entailments add forced demand bits. The extra supply row charges `M` for mask 512. Five independent-demand rows charge \(1+1+1+2+3=8\) copies of `B`. Nine merges and two final entailments complete the cancellation. Adding the 24 rows with unit coefficients leaves \(8B+2h(0)\le13M\). Nonnegativity suffices. Thus the same \(13/8\) bound holds on both instances, strictly below \(48/29\) and \(5/3\).

### 2.4 Three colors and attainable codes

For finite edge and demand index sets suppose every supply crosses colors, every demand stays within a color, and its two endpoint vertices differ. Use two copies of the field coordinates and the three matrices \(0,I,\left(\begin{smallmatrix}0&-1\\1&1\end{smallmatrix}\right)\). All differences are invertible even in characteristic two. At each vertex take the code lift of the color transform of a double message `x`, plus a double perturbation `y` restricted to coordinates sourced there. More precisely the perturbation is applied **before** the lift. Measure both families of edge disagreements. If they vanish, soundness and equal endpoint colors force every perturbation to vanish. On every edge the two copies of the edge functional then vanish on `x` by invertibility of the color difference. Track 76's zero-edge lemma gives `x = 0`. Injectivity from \(4|I|\) to \(2|E|\) dimensions proves the bound. Applying it to the three parts of `tripartite` gives \(2B\le3M\).

`Routing` assigns to each slot a demand and symbol index. Every vertex holds a vector indexed by all independent symbols. Its lift copies the vector everywhere. Edge endpoints read the assigned coordinate and demand endpoints read their own coordinate. For each demanded symbol a list of hops checks undirected incidence, the chosen slot name and the final vertex. Induction along the list proves soundness on every matching state. The four tables use \((B,M)=(6,4),(16,14),(26,16),(26,16)\) for tripartite, planar, full and contracted Petersen respectively. They witness equality over each field. The Python check additionally verifies that the paths never reuse a slot.

## 3. Minimum cuts

`Cuts.minimum P p q` consists of \(pD\le qE\) for every Boolean coloring of the natural vertex names, plus one coloring with \(D>0\) and equality. Here `D` and `E` count crossing demands and supply occurrences. This includes all unbalanced cuts. Each witness is a concrete natural-number bit mask. The four smaller instances use exhaustive cases on the six, ten, seven or nine relevant Boolean values.

For either projective plane, complement and interchange the two shores so the marked counts satisfy \(x\le y\) and \(x+y\le n\). Each shore has `n` vertices, degree `d`. The stars centered on the second shore partition the edges and the cliques on their leaves partition the first shore's pairs. List permutations check both assertions and their reversals. A star with `k` marked leaves has \(w=k(d-k)\) separated pairs in its clique and \(e=k\) or \(d-k\) separated edges according to center bit `t`. For \(d=3,4\) the finite lemma `moment_step` checks
\[
 dt\le e+k,\quad w+dt\le e+(d-2)k+2t,\quad
 w+2dt\le 2e+(d-3)k+6t .
\]
Summing gives these inequalities with \(t,e,k,w\) replaced by \(y,E,dx,x(n-x)\). There is also an integer `z` with \(E+2z=d(x+y)\), by counting marked-marked incidences. Together with \(E+D+2xy=n(x+y)\), the finitely many possible counts give \(D\le3E\) for \((n,d)=(7,3)\) and \(16D\le69E\) for \((13,4)\). Parity matters in the latter calculation.

For either side of Tutte–Coxeter complement if necessary to have \(x\le7\). The cliques on the 15 neighbor triples partition the distance-two pairs. Every separated triple costs at least one crossing supply edge and contributes two separated pairs. The remaining pairs form six disjoint **edge sets** of five-vertex cliques, each vertex occurring twice. With `u` separated demand pairs on this side,
\[
 x(15-x)\le 2E+u,\qquad u\le\min(8x,4x+12,36).
\]
The second bound sums \(k(5-k)\le\min(4k,2k+2,6)\) on those six cliques. The eight possible values of `x` give \(u\le4E\). Adding both sides gives \(D\le8E\). The Python verifier instead computes both demand profiles and enumerates affordable flips from the minimum-cost majority coloring of each opposite shore. For the plane it minimizes the linear expression \(69E-16D\) one line at a time for fixed points.

## 4. Inequality walls

### Kinser

Use a join semilattice, real evaluations `r`, a hub `a` and a path \(x_0,\ldots,x_m\) given by a sequence on the naturals. For \(n=m+2\ge4\) the positive sum consists of the \(m+1\) hub pairs and `m` successive path pairs. The negative sum consists of the hub, the internal singletons, the endpoint pair and all consecutive triples with the hub. The implementation writes the internal singleton sum as \(\sum_{i<m}r(x_i)-r(x_0)\), which specifies the convention even when `m` is zero.

Write \(I(b,c)=r(b)+r(c)-r(b\vee c)\) and \(J(a,b,c)=r(a\vee b)+r(b\vee c)-r(b)-r(a\vee b\vee c)\). Expansion gives
\[
 P-N=\sum_{i<m}J(a,x_i,x_{i+1})+I(x_0,x_m)-I(a,x_m).
\]
For subspaces of a finite-dimensional vector space put \(t=a\cap x_m\). The dimension formula on \(a+b,t+b+c\), whose intersection contains \(t+b\), and on \(t+c,b+c\), whose intersection contains \(c\), gives
\[
 I(t,c)-I(t,b)\le J(a,b,c).
\]
Sum along the path. The left side telescopes, \(I(t,x_m)=I(a,x_m)\) and \(I(t,x_0)\le I(x_0,x_m)\) by inclusion of intersections. This proves \(N\le P\) over every field. The proof uses a common subspace, with no general entropy copy principle.

For `Kinser.Shannon` assume nonnegativity, monotonicity, and nonnegative `I` and `J`. Normalized monotone submodular functions on a lattice with bottom have these properties by `polymatroid`. The expansion gives \(N-P\le I(a,x_m)\le r(a)\). The hub terms alone give \(P\ge(m+1)r(a)\). Thus \((m+1)N\le(m+2)P\). Divide only for \(P>0\). The bound tends to one by writing it as \(1+1/(m+1)\). These are one-inequality ratio estimates. No claim of optimality of this Kinser estimate is needed. The separate finite replay checks the five-element witness for submodularity, every nonempty subset Ingleton and \(P-N=-1\).

### Matúš

Use Track 76 `Rank 4`, with indices bit masks, and \(t=s(s+1)/2\). Define
\[
 P=s(h_3+h_5+h_6+h_9+h_{10})+h_3+h_6+t(h_3+2h_5+h_6),
\]
\[
 N=s(h_1+h_2+h_7+h_{11}+h_{12})+h_2+h_7+t(h_1+h_4+2h_7).
\]
For natural `s` the difference is Track 76's `test` at \(1,2,4,8\). It also equals the five-bit `value` when the restriction agrees on every mask. These equalities require no polymatroid hypothesis.

Put \(U=6s^2+22s+6,\ L=6s^2+21s+6\). For \(h_0=0\), `fourteen` expands \(2UP-2LN\) as the following sum. A triple \((a,b,c)\) denotes `cmi h a b c` and a singleton `j` denotes \(h_{15}-h_j\). The right column gives coefficients of \(1,s,s^2,s^3,s^4\).

| Row | Coefficients |
|---|---|
| (1,2,4) | 0,10,41,31,6 |
| (2,4,1) | 0,10,39,31,6 |
| (1,2,12) | 0,8,28,8,0 |
| (1,2,8) | 0,4,14,4,0 |
| (4,8,0) | 0,4,14,4,0 |
| (4,8,1) | 0,4,20,6,0 |
| (4,8,2) | 0,6,19,5,0 |
| (1,4,2) | 12,46,24,4,0 |
| (1,8,2) | 0,2,11,3,0 |
| (2,8,1) | 0,4,10,2,0 |
| 7 | 0,0,4,0,0 |
| 11 | 0,2,7,3,0 |
| 13 | 0,4,8,2,0 |
| 14 | 0,2,9,3,0 |

For `Poly h` each row is nonnegative, as is each polynomial for real \(s\ge0\). This yields \(LN\le UP\), and \(L>0\). For \(P>0\) divide to obtain \(N/P\le U/L\). The identity \(34L-33U=6(s-1)^2\) gives the ceiling. The Track 76 mixture `mix 1 1 0` has \(P=L,N=U\) identically. This witnesses sharpness on the polymatroid cone. The limit over natural parameters follows by reciprocating the nonzero limiting ratio in Track 76. Nothing here requires entropic realizability of the sharp ray.

## 5. Width and AND

For a finite site set and real projection `f`, assign threshold `t` to the oriented subset \(S=\{i:f(i)<t\}\). For nonempty proper `S` its fiber is \((\max_S f,\min_{S^c} f]\), empty if the endpoints are reversed. For any nonempty hyperedge `A`, the fibers of cuts meeting both sides of `A` are disjoint and have union \((\min_A f,\max_A f]\). Taking lengths proves `threshold`, including ties and singleton hyperedges.

Use \(f_g(i)=\langle p_i,g\rangle\) on a finite-dimensional real inner product space with a Borel measurable structure, under its standard Gaussian. The coordinate maps are integrable by Gaussian integrability. Induction gives integrability of finite nonempty extrema, hence of the positive parts of the endpoint differences. Integrate the finite sum and multiply by \(\sqrt{2\pi}/2\). This yields the same nonnegative weights for all hyperedges. Trivial cuts never split an edge. `pricing` interchanges two finite sums and uses the assumed cut inequality for every subset, with arbitrary real coefficients. It allows equalities and zero weights. For instance identical placements give zero widths. In a rectangle the convex hulls of the opposite corners meet, so no affine threshold separates those two diagonals. The Lean rectangle identity uses the specified coefficients and costs as scalars. It does not derive flattening ranks from tensors.

For a linear map over `ZMod 2`, AND is coordinatewise product. In a nonzero output row choose a singleton input with nonzero reading, using expansion in the coordinate basis. Multiply any vector by that singleton. Commutation and linearity allow cancellation of the nonzero reading, so the row selects its coordinate. The zero row and all selections work. The selections are unique, and bijectivity excludes missing or repeated coordinates. The resulting equivalences give \((d+1)^d\) maps and \(d!\) bijections. Two different basis vectors both giving one in a row contradict commutation directly. This applies to a row of \(I+D\) with two ones when \(d\ge2\).

For arbitrary Boolean maps use finite supports and intersection. For each output index, the family producing one is empty or has a minimum-cardinality member. Intersecting that member with any other leaves it unchanged. Upward closure follows from meet preservation. The row therefore tests containment of one fixed support. Conversely those tests and constant false preserve meets. For a bijection, the empty set maps to the empty set. Singleton images are nonempty and pairwise disjoint, giving a permutation by choosing one bit from each and using finiteness. Intersecting with singletons proves that permutation determines the entire map. Counting via this equivalence also handles dimension zero.

## 6. Acyclic product demands

### Directed versus undirected

`Bottleneck.Link` lists feeds \(x_i\to z\), a neck \(z\to z'\), fans \(z'\to y_j\), and sides \(x_i\to y_j\) for \(i\ne j\). The four layers strictly increase. Every directed path from an input to an output is a direct side or a feed, neck and fan. `Directed` records the nonnegative mass of each form, requires equal pair rates, excludes a direct diagonal and bounds side and neck loads by one. Feed and fan loads are subsums of the nonnegative neck load. Every diagonal pays its whole rate at the neck, so \(nr\le1\). Sending only diagonals through the neck and the others directly realizes \(r=1/n\) for \(n\ge3\).

On independent bits \(x_{ij}\), a feed carries \((x_{ii},0)\), the neck and fans carry \((\sum_i x_{ii},0)\), and a side carries \((x_{ij},x_{ii})\). The output reads off-diagonals immediately. Subtracting the received second coordinates from the fan recovers the missing diagonal. `one_pass` and `recover` check this on the actual code for every input. Each pair sends one bit per two-bit packet. The ratio against the best directed routing is \(n/2\).

For \(n\ge3\) use
\[
 r=\frac{n(n-1)+3}{n(n+2)},\qquad t=\frac{n-1}{n(n+2)(n-2)}.
\]
Route each off-diagonal at `r` on its side. For diagonal `i` put \(1/n\) through the neck and `t` on each walk \(x_i,y_j,x_k,y_i\) with three distinct indices. There are \((n-1)(n-2)\) such walks. A fixed side occurs in each of three positions with \(n-2\) choices, including traversal backwards in the middle. Its total is \(r+3(n-2)t=1\), and the diagonal amount is \(1/n+(n-1)(n-2)t=r\). `Flow` builds the graph as two copies of `Option (Fin n)`, with the two `none` vertices representing the internal nodes. It verifies the actual Track 71 list of weighted walks, their traversal counts on unordered edges, and capacity by permuting the three finite sums. The normalized rate \(nr>n/2\) is an undirected lower bound. This family has high degree and uses edge packets. It does not decide Track 77's bounded-degree node-broadcast hypothesis.

For a Track 77 `ProductProtocol`, `column_only` follows because the decoder at output `j` maps an `n`-bit word onto every `n`-bit column. Surjectivity between equal finite types gives injectivity, so equal columns imply equal output words.

### Deletion and MAIS

`Deletion.Protocol` allows arbitrary vertex and edge types, natural times increasing strictly along edges, and deterministic local dependence on source rows and incoming words. Equality of these inputs must force equality of all transmitted words and requested output entries at the vertex. No linearity is used. Fix any finite set of deleted edges. For receiver `j` give the decoder the transcript on deleted edges and all rows whose sources can still reach its output, allowing a zero-length path. For two inputs with this same information, well-founded induction on time shows equality of all incoming words at every surviving ancestor. A deleted incoming word is given. For a surviving edge use the local rule at its earlier tail. This proves `deletion_index`.

For a general index sender satisfying `recovers`, a selected set of message positions is acyclic if it has a time strictly increasing from each selected position to every selected position in a **known** row of its column. The loop condition automatically removes known targets. Fix unselected coordinates to zero. If two such inputs have equal transmissions, take a latest selected disagreement. All known rows there agree, contradicting recovery. Comparing powers of two gives \(|U|B\le |E|M\) for any acyclic `U` and a finite transcript index type `E`. Maximizing and using the deleted-edge subtype yields `deletion_mais`. Randomized correctness with a positive error probability is outside this argument.

A permutation gives an acyclic set by selecting precisely the rows earlier than all known rows for each column. Conversely sort rows by the minimum time of a selected position in that row, giving empty rows key infinity. For any selected position its row minimum precedes every known row minimum. Thus the acyclic set is contained in one such prefix set. This proves equality of the two maxima. For a row outside a neighborhood `S`, swapping indices shows that all \(|S|+1\) members of its union with the row are equally often earliest. Summing gives
\[
 \sum_j \frac{n-|N_j|}{|N_j|+1}\le\mathrm{MAIS}.
\]
The Python cycle examples independently evaluate the row formula.

### Five-cycle correction

Take known rows `j` and `j+1` modulo five for receiver `j`. The identity ordering has prefix contributions `0,1,2,3,0`. The order `0,2,1,3,4` proposed in 12B has contributions `0,1,1,3,0`. In particular the lower bound six follows from the identity order.

Here is a rank-six binary code matching that bound. The rows and columns of each table are indexed by source and destination respectively. Each decimal entry represents a six-coordinate vector with the low bit first. The first table specifies the column of the encoder multiplying that independent message. The second specifies the linear functional for its receiver.

```text
encoder                 decoder
 0   1  32  16   0       0   3  36  24   0
 0   0   2  62   1       0   0   6   8  49
 2   0   0   4  35       3   0   0  12  48
56   4   0   0   8      33   6   0   0  24
16  47   8   0   0      49   2  12   0   0
```

All six unit vectors appear as encoder columns. Hence the linear map `transmit` has rank six. Equivalently, its three nonzero columns in row `i` at offsets one, two and three are `a_i, b_i, a_(i−1)`, where `a_i` are the first five unit vectors, `b_0` is the sixth, and `b_(i+2) = b_i + a_i + a_(i+1)` over the binary field. The recurrence closes because each `a_i` occurs twice.

For each unknown target `(i,j)`, `dot_check` verifies that the decoder applied to any encoder column from a row unknown at `j` is one on the target and zero on all others. Linearity and exchange of finite sums recover the target when known rows vanish. Apply this to the difference of inputs agreeing on their transmitted bits and their known rows to obtain `binary_six`. Applying the general index lower bound to this sender also shows MAIS is at most six. Thus `cycle_exact` proves exact MAIS and minimum binary length. In particular a lower bound of seven over every field is false. The two pivot blocks proposed in 12B need not be complementary. One cannot infer that all encoding rows on the remaining columns are spanned by those pivots.

### Conditional circuit bound

`Window.atSize n α` restricts Track 77 `ProductLiLi` to one terminal count, so the positive rational loss can vary with `n`. It still quantifies over finite decidable vertex types, a degree-at-most-four undirected graph, injective input and output lists, and a one-pass product protocol. The conclusion is a Track 71 flow of rate \((1/\alpha)/n\). The global premise supplies this instance.

For a Track 71 fan-in-two Boolean circuit computing cyclic shift with any control encoding, use the balanced graph and Track 77 `circuitProduct`. Output injectivity follows from correctness. Input injectivity follows from the node construction. When \(4\cdot3^d\le n\), the product distance bound gives \(n^2(d+1)\le2L\) for total clipped distance `L`. Flow capacity and the balanced edge count give \(L/(\alpha n)\le4\,\mathrm{size}\). Therefore \(n(d+1)\le8\alpha\,\mathrm{size}\).

Take \(d=\lfloor\log_3\lfloor n/4\rfloor\rfloor\) for \(n\ge4\). The next power bounds `n` above by \(4\cdot3^{d+1}\). Thus \(\log n\le(\log4+\log3)(d+1)\). Under \(\alpha\le K(\log n)^c\) divide by the positive log power. This gives the brief's explicit bound with \(0<1-c<1/2\). An asymptotic conclusion needs the premises along the family, with common `K` and `c`. No such network premise is proved unconditionally.

Finally `flat γ b ≤ 1/2` follows from \(\gamma^2\le b,\gamma>0,b>1\) by taking logs. Big-Theta growth alone does not imply that pointwise hypothesis. With \(N,E>0\), any real `b` and \(r+1\) stages, the expression \(N^{r+1}((r+1)b)/((r+1)N^rE)\) cancels to \(Nb/E\). This calculation assumes the displayed counts and proves no universal statement about arbitrary compositions.
