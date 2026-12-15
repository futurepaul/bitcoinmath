# Track 71 · Proof draft

The [source notes](../../blueprints/alien_hunter_8b/NETWORK_TFNP_PROOFS_8B.md)
supply the targets. The arguments below give the precise finite statements
and explain the choices of representation in Lean.

## 8B-1A · The butterfly

[Butterfly](../../../RhoFloor/Frontier/Track71Butterfly.lean) has separate
constructors for source, entrance, exit and sink. A bypass from $s_i$ ends
at $t_j$ with $j\ne i$, where there is no outgoing arc. Case analysis on
directed paths leaves exactly $s_i,a,b,t_i$. Consequently one may combine all
fractional pieces for a commodity on its single path. The bridge carries
$kr$ and every other arc carries at most $r$. The converse assigns $r$ to
each path, giving the exact optimum $1/k$ for $k>0$.

Send every source bit to the entrance and to all sinks except its own. Send
their XOR across the bridge, then copy it to the sinks. Removing the $j$th
summand of the sum in $\mathbb Z/2$ proves `butterfly_recover` for all $k,j$.

In the undirected graph, label the sources $0,1$, the bridge $2,3$ and the
sinks $4,5$. Assign half a unit to each of the following walks.

| Demand | First walk | Second walk |
| --- | --- | --- |
| $0\to4$ | $0,2,1,4$ | $0,5,3,4$ |
| $1\to5$ | $1,2,0,5$ | $1,4,3,5$ |

Every outer edge has load one. The central edge is unused. The bank
$\{0,5\}$ separates both demands and has only two boundary edges. Walk
induction and nonnegative weights give $2r\le2$ in `butterfly_optimum`.

## 8B-1B · The coding-to-circuit implication

### Balls and lengths

[Graph](../../../RhoFloor/Frontier/Track71Graph.lean) packages decidable
simple graphs and uses Mathlib walks and unordered edges. The degree sum is
twice the edge count. Radius zero contains the root. Expand a ball by all
its neighbors at each step. The two walk lemmas show that this construction
has the usual bounded-walk interpretation.

Shell $r$ means $B_{r+1}\setminus B_r$. The first shell has size at most
$\Delta$. Each member of shell $r$ has a predecessor in $B_r$, leaving
at most $\Delta-1$ eligible neighbors for the next shell. Every member of
that next shell has some such predecessor in shell $r$. A union bound gives

$$
|\mathrm{shell}_r|\le\Delta(\Delta-1)^r,\qquad
|B_r|\le1+\Delta\sum_{t<r}(\Delta-1)^t.
$$

The cardinal recurrence gives $2\cdot3^r-1$ at degree four and
$3\cdot2^r-2$ at degree three. All arithmetic here is in the naturals.

[Flow](../../../RhoFloor/Frontier/Track71Flow.lean) takes the least radius
containing the destination, with $d+1$ always available. This clips
disconnected pairs too. For fixed input $i$, injectivity of the outputs
bounds the number inside its radius-$d$ ball by $2\cdot3^d-1$. When
$4\cdot3^d\le n$, at least half the outputs contribute $d+1$. Reindex each
row by the bijection $k\mapsto i-k$ and interchange the sums. Some $k$ has

$$
2\sum_i \mathrm{clippedDist}_d(u_i,v_{i-k})\ge n(d+1).
$$

Each commodity carries a list of nonnegative rational weights on walks
with its own endpoints. Summing the occurrence counts of unordered edges
over the edge set gives the length of every walk, including repeated uses
in opposite directions. Thus for any lower bounds $L_i$ on walk lengths,

$$
r\sum_i L_i\le \sum_e\sum_i \mathrm{load}_{i,e}\le |E|.
$$

### Compiling a gate

[Circuit](../../../RhoFloor/Frontier/Track71Circuit.lean) numbers gates in
topological order. A gate may read either kind of input or any earlier
gate on either port. Its truth table is an arbitrary binary Boolean
function. The level inequality justifies recursion for `eval`. If outputs
$i,j$ use the same wire, use shift zero and the input that singles out
$i$ to deduce $i=j$.

Make one copy vertex per gate port, giving $2S$ slots. Order each wire's
uses by a fixed indexing of the slots. A slot has a parent, namely its
preceding use of that wire, or the wire itself at the first use. Add one
edge from the parent and one to the consuming gate. The maximal preceding
index proves `parent_injective`. A wire has at most two entering edges and
one leaving edge. A copy has one entering edge, one connection to its
consumer and at most one later copy. The graph therefore has degree at most
three. The two edge images together have size at most $4S$.

[AFKL](../../../RhoFloor/Frontier/Track71AFKL.lean) schedules a vertex
at its origin's level times $2S+1$, plus its slot index, with index zero
for a wire. Parent and consumer links both advance time strictly. Each
vertex broadcasts one bit along edges to later neighbors. `BitProtocol`
masks all data except local sources and all received bits except earlier
neighbors. For public shift $k$, the control vertices emit constants,
the copies read their parent and the gates read their two ports. The
causality equation checks these functions on every input. The output at
$i-k$ returns $x_i$.

`UndirNetCodingHyp α` is the unit-capacity, one-bit consequence needed
from Li–Li. Applying it to this protocol gives an actual rational routing
at rate $1/\alpha$. Combine the chosen shift, length bound and edge count
to get $n(d+1)\le8\alpha S$. Weakening the right side to
$2\alpha(4S+2n)$ gives `afkl_shift_circuit_lower_bound`. Taking
$d=\mathrm{Nat.log}\ 3\ (n/4)$ gives `afkl_shift_circuit_omega_n_log_n`.
This is a conditional circuit lower bound. The construction reuses output
wires as sinks and keeps public control constants in the graph.

## 8B-1C · Directional Shannon inequalities

[Shannon](../../../RhoFloor/Frontier/Track71Shannon.lean) works with real
entropy coordinates for a deterministic zero-error protocol with independent
sources. The interface states the local chain-rule and decoding identities
directly. A derivation of these identities from probability spaces is
outside this formalization. The whole-transcript lower bound is proved.

For an orientation into $A$, condition on all $A$ sources. At step $t$ let
$h_t$ be its entropy increment and let $h_{bt}$ be the increment given in
addition all $B$ sources except those originating at $b$. Causality forces
$h_{bt}=0$ unless $b$ sends that step. Conditioning gives $h_{bt}\le h_t$.
All sinks for the hidden group lie elsewhere and their local sources are
known. Zero-error decoding and determinism give
$\sum_t h_{bt}=|\mathrm{src}(b)|R$. Summing first over $b$ proves
$H(Y_E\mid X_A)\ge k_B R$. This single-sender argument avoids an additional
independence assumption about sources after conditioning on the transcript.

Write $T_a$ for the demands ending at $a$ and $Y_a$ for its incident view.
The rest of the proof is the following six steps.

1. All local sources at $a$ are known given $X_A\setminus T_a$, since demand endpoints differ.
2. Replies can be reconstructed from these sources and incoming messages. Their total incoming entropy bounds $H(Y_a\mid X_A\setminus T_a)$.
3. Decoding gives $H(Y_a\mid X_A\setminus T_a)=|T_a|R+H(Y_a\mid X_A)$.
4. Sum over $a$. The incoming edges partition by endpoint and conditional subadditivity lower-bounds the sum of the views by $H(Y_E\mid X_A)$.
5. The whole-transcript lemma gives $(k_A+k_B)R$ in this direction. Swap sides to obtain the same bound in reverse.
6. Add the two inequalities and use the shared capacity per physical edge to obtain $2(k_A+k_B)R\le\sum_e c_e$.

[Bipartite](../../../RhoFloor/Frontier/Track71Bipartite.lean) constructs
the graphs from explicit edge tables. It checks the distinct counts,
all within-side pairs and their nonadjacency. This also gives an independent
routing upper bound by taking $L_i=2$. The following two-hop weights
saturate all capacities.

- On $K_{2,3}$ route the pair on the smaller side via each intermediate
  with weight $1/4$. Give each two-hop path in the other direction $3/8$.
- On $K_{3,3}$ each path has weight $1/4$.
- Delete edge $(2,2)$ in local part coordinates. On either side pair
  $(0,1)$ uses intermediates $0,1,2$ with weights $1/6,1/6,1/3$.
  Each pair involving $2$ uses the first two intermediates with weight $1/3$ each.

[Forwarding](../../../RhoFloor/Frontier/Track71Forwarding.lean) independently
constructs attaining entropy coordinates. Assign each two-hop path an
independent piece of that size. A conditional view counts each unknown
piece once if either hop is visible. The incoming variable counts the first
or last hop according to direction. The compressed broadcast chain groups
the first transmissions by source message. Given its history, forwarding
contributes zero additional entropy. Lean checks the local constraints on
every hidden subset and casts the resulting rational witnesses to reals.

### Spectral comparison

[Fiedler](../../../RhoFloor/Frontier/Track71Fiedler.lean) defines the
Laplacian quadratic form by summing squared differences over unordered
edges. For $s=|S|$ the centered indicator sums to zero, has squared norm
$s(n-s)/n$, and has energy exactly the cut cardinality. Substitution in
the Rayleigh inequality yields $\mathrm{gap}\,s(n-s)\le n|\delta S|$.

Use the ordered representatives $u<v$ of unordered pairs and actual graph
distances. For a positive feasible concurrent rate $r$ in a $d$-regular
graph, $2r\sum_{u<v}\mathrm{dist}(u,v)\le nd$. With $d>0$,
$\lambda_2\le d$, and a Rayleigh gap of $d-\lambda_2$, every nontrivial cut
satisfies

$$
\frac{n-1}{n}\left(1-\frac{\lambda_2}{d}\right)\bar d
\le\frac{|\delta S|}{s(n-s)r}.
$$

The inequality $\lambda_2\le d$ ensures that multiplying the routing
estimate by the gap preserves its direction. The gap is an explicit input.

## 8B-1D · Vamós block programs

[Vamos](../../../RhoFloor/Frontier/Track71Vamos.lean) uses four-bit subset
masks with $A,B,C,D$ in that order. It checks normalization, monotonicity
and submodularity for all subsets. Five pair ranks are bounded by three.
$CD$, every triple and the full set have rank $4R$. Singleton ranks lie
between $2R$ and two, immediately giving $R\le1$.

For the displayed block order the Zhang–Yeung right side expands to
$h(AB)+3h(AC)+3h(BC)+h(AD)+h(BD)-h(C)-24R$. Thus
$8R-6\le27-26R$. Ingleton instead gives $4R-3\le12-12R$.
The remaining block orders can only constrain the feasible set further.

For each proposed optimum set the empty rank to zero, every singleton to
$s$, the five constrained pairs to three, and every remaining rank to $t$.

| Program | $R$ | $s$ | $t$ |
| --- | ---: | ---: | ---: |
| Shannon | $1$ | $2$ | $4$ |
| All 24 Zhang–Yeung orders | $33/34$ | $33/17$ | $66/17$ |
| All 24 Ingleton orders | $15/16$ | $15/8$ | $15/4$ |

`vamos_optima` packages the upper and lower bounds as three greatest-element
claims over $\mathbb Q$. The Shannon witness violates both extra inequalities.
The optima concern these four-block relaxations only.

## 8B-2A to 8B-2C · Finite search and local polynomial certificates

[TFNP](../../../RhoFloor/Frontier/Track71TFNP.lean) proves the witness
maps on finite types. A collision of $D$ gives two distinct strings with
one common re-encoding. Choose either one that differs from that value.
Injective padding into the nonzero outputs makes every PPP answer a
collision. On finite ordinals the padding is successor. The preimage
oracle is specified only on the image, exactly where success is required.
The theorems are about search witnesses and totality, without circuit
complexity bounds for constructing the oracle.

The four truth masks use $x_0$ as the low bit. The affine map
$(1+x_0,1+x_1+x_2,x_1,x_3)$ over $\mathbb F_2$ has inverse
$(1+y_0,y_2,1+y_1+y_2,y_3)$. Lean proves the affine identity,
invertibility, predicate equality and the three linear clauses for
each predicate and either target value.

[Farkas](../../../RhoFloor/Frontier/Track71Farkas.lean) uses the signs
$z_i=(-1)^{x_i}$ and the monomials $1,0,1,2,3,01,02,03,12,13,23$,
where the first entry denotes the constant and the others list indices.
The uniform distributions on $x_0=x_1$ and $x_1+x_2=1$ have zero
signed moment against each of the eleven basis functions for their
respective predicates. Interchanging sums proves orthogonality for every
rational coefficient vector. A strict sign representation would make
the weighted sum positive, since the distribution has mass one.

In this basis the two margin-one certificates are

$$
w_{6aaa}=(0,2,0,0,0,1,1,1,0,0,0),\qquad
w_{0359}=(3,-1,-1,-2,-2,-2,2,-1,-1,2,1)/2.
$$

Their $\ell_1$ norms are five and nine. These local results do not
establish a global sum-of-squares refutation degree for random instances.

## 8B-3A · A unique split or merge for every non-cover

[Clow](../../../RhoFloor/Frontier/Track71Clow.lean) stores a head and a
list of strictly larger vertices, with the closing edge implicit. A
multiset of clows with distinct heads has a unique head order. Total
vertex multiplicity is $n$, so absence of repetitions implies coverage
of all $n$ vertices. Finiteness follows by bounding each tail length by
$n$ and using finite subsets of the resulting finite set of clows.

Process the smallest head recursively while its remaining suffix has a
repetition. Stop at the last defective head $h$. The later clows are then
disjoint simple cycles. Scan the tail of $h$ up to the first vertex $v$
seen earlier in the scan or in the later cycles. The head cannot collide.

[Collision](../../../RhoFloor/Frontier/Track71Collision.lean) describes
both states by one pivot. In list notation the long tail and suffix are

$$
a\,v\,b\,v\,r,\quad S.
$$

The short tail and suffix are $a\,v\,r$ and $S$ with cycle $v\,b$
inserted after rotation to its minimum. The vertices in $a\,v\,b$
together with those in $S$ are all distinct. Consequently the long side
first repeats at the second $v$, while the short side first meets a later
cycle at the first $v$. In the merge direction $v$ can be an interior
vertex of that cycle. Rotate it to $v$ before splicing.

`first_hit` and `hit_unique` establish existence and uniqueness of the
collision prefix. A repeated vertex determines its earlier occurrence.
A shared vertex belongs to exactly one later cycle, which has a unique
rotation beginning at that vertex. The two descriptions are mutually
exclusive. [Exchange](../../../RhoFloor/Frontier/Track71Exchange.lean)
lifts this local operation past the common smaller heads and proves the
relation total on non-covers, symmetric, and single-valued.

[Involution](../../../RhoFloor/Frontier/Track71Involution.lean) uses the
unique partner and fixes covers. Cutting a trail at a specified occurrence
partitions its directed arc multiset. Rotation preserves those arcs,
and the split moves precisely the arcs of the inserted cycle. Thus the
product is unchanged over every commutative monoid. The clow count changes
by one, negating $(-1)^{n+\#\mathrm{clows}}$.

[Cancellation](../../../RhoFloor/Frontier/Track71Cancellation.lean)
sums over the finite non-cover set by a fixed-point-free involution.
The signed sum reduces to the cover sum over every commutative ring.
The determinant and permanent conventions here are their signed and
unsigned cycle-cover expansions. The Python verifier also compares them
directly with Leibniz sums on concrete matrices.

For nonnegative integer entries every unsigned weight is nonnegative.
A pivot requires a head and two occurrences of a higher vertex, hence
$n\ge3$. Conversely the head zero followed by $n-1$ copies of vertex
one gives a non-cover for every $n\ge3$. Its all-ones weight is one,
proving strict inequality in exactly that range.
