# Seam 25B · Joint cuts, exact small volumes and one-sided existence

## Decisions

| Attack | Verdict | Result |
|---|---|---|
| 1a. Joint cut laws | **KILL** as a universal lower-bound method | One linear-size binary trivalent graph admits a simultaneous conditional-independence extension of **every** exterior law. This includes the internal variables and all partitions. The graph even has fixed local linear constraints with a unique feasible trace per input. |
| 1a. Total volume | **ESCALATE** by support counting | A specified family of good systematic binary codes has membership volume $\Theta(n^2/\log n)$ on arbitrary topologies, already hard on unit messages. Matrix construction uses a third-level oracle. No efficient explicit generator or short signed realization is supplied. |
| 1b. Ratio | **ESCALATE** | A five-bit promise has $v_{\mathbb C}=10$, $v_+=25$, ratio $5/2>17/7$. The positive upper bound uses only zeros and ones. No amortized or diverging ratio is claimed. |
| 2. Scalars | **ESCALATE** finite, **MUTATE** asymptotic | On **every total four-bit table**, unit, rational and real positive minima coincide. A change of positive basis removes arbitrary heights at polynomial field degree. Successive field projections handle some exponential degrees, including a repeated-root tower with complements. |
| 3a. Oracle | **ESCALATE** | One oracle has $\mathrm{NP}=\mathrm{UP}$ but $\Sigma_2^p\not\subseteq\mathrm P^{\mathrm{NP}}/\mathrm{poly}$, even with a small exponential size budget. Thus PH escapes this advised adaptive class. Higher-level infinitude remains open here. |
| 3b. Consequences | **MUTATE** | A sharp additional condition for two-sided membership is weak prediction of the satisfiable side of a pair from a normalized proof. A second oracle rules out removal of advice even to uniform $\mathrm C_{=}\mathrm P$, US, Few or parity by relativization. |

References to [24B][24], [23B][23] and [22C][22] use base
`8c8aa4ef6d71f977b50814af282c53db9f37af48`. All finite certificates below use
[one stdlib probe][probe]. No priority claim. The two oracle constructions are distinct.

A vertex is a table of arity at most three, with binary wires. Sum the product once over
each internal assignment. Charge every vertex and every wire including each exterior
leg. Minimize over arbitrary graphs, with complex or nonnegative real entries for
$v_{\mathbb C},v_+$, respectively. The unit model allows entries in $\{0,1\}$.
A promise has exact constraints only on its domain. Logs are binary unless indicated.

## 1. Unrestricted topology

### 1.1 A simultaneous extension on a linear graph

Here is the obstruction to lifting [24B §2.2][24] solely through joint independence,
including using additional valid information inequalities on those variables.

**Theorem.** For each $n$ one binary trivalent graph of volume $O(n)$ admits a fixed
map from all $n$ exterior bits to its internal wires with the following property.
For **every** input distribution, exposing **any** set of wires leaves the variables
in the distinct remaining components jointly conditionally independent. Include
terminal leaves when forming components. The map is the unique trace of fixed unit
tables realizing the all-ones function.

Start with the linear code of [22C §2.4][22]. It has $L=2n$ positions, relative
distance at least an absolute $\delta>0$, an injective linear encoder and a linear-size
unique trace using homogeneous binary constraints. Briefly, connect each column to
six random checks among $n$ with replacement. A weight-$u$ kernel word touches
at most $3u$ checks. The union bound for $3u\le n$ is at most
$(54e^4(u/n)^2)^u$ by the two binomial choices and $(3u/n)^{6u}$.
For small enough $\delta$ these bounds sum to less than one through $2n\delta$.
Choose $n$ information positions out of a basis of coordinate restrictions on the
kernel and zero any excess basis positions. The input fixes a unique word. Equality
and XOR trees implement all constraints with unique extensions including partial
sums. Use free ends capped by unary ones so that the code symbols themselves are
recorded on wires.

Append a linear number of pair tests. Choose $m$ ordered pairs of code positions
so every two sets of size at least $\delta L$ have a pair in their Cartesian
product. Independent uniform pairs fail with probability at most
$4^L(1-\delta^2)^m<1$ for $m=O(L)$ large enough. Repeated positions are harmless.
For each pair record the XOR on a wire and terminate it by unary ones. Use equality
trees for fanout. Every new internal bit is determined and the joint space of all
traces including inputs remains linear.

Any two nonzero traces intersect in their sets of one-wires. If their words overlap
this follows from the symbol wires. Otherwise a selected pair goes from one support
to the other and its XOR is one on both traces. Now delete wires on which a nonzero
trace is zero. Its remaining edges must lie in one connected component. Otherwise
zeroing out all but one nonempty component, and then doing the same for another,
gives two disjoint nonzero traces. At each vertex this operation retains the entire
local tuple or replaces it by zero, so it respects every local constraint.

Apply this to the **difference** of any two traces agreeing on the exposed wires.
They can differ in only one remaining component. In any nonempty fiber, compare
every trace to one fixed trace. All changes occur in the same component, since
two changes in distinct components would give a forbidden pairwise difference.
Thus all but at most one component are deterministic in that fiber. This proves the
theorem, also after any reweighting of the traces or at any leaf of an adaptive
exposure determined by the answers. For a vertex partition expose its crossing
wires and group the resulting components. This includes the five-cycle test’s
strong form with internal variables.

For any nonempty target Boolean support take the law restricted to its accepting inputs,
even with arbitrary positive masses there. This gives all the asserted independences
and all entropy inequalities of an actual common law on the same graph. It also
gives closure under splicing across any matching boundary. However, the local tables
still admit the rejected traces. A product of local factors must exclude or weight
**all** assignments correctly. Independences do not assert such a factorization
in the presence of zeros. For example even all local support projections of a
chosen subset need not determine the subset. With $n>3$, deleting just the zero
input keeps every local tuple of this linear trace space, since each local
projection has a nontrivial kernel. Thus positivity of all locally allowed traces
is a substantial extra test. Single-graph conditional independence can be powerful,
as in [24B][24], without any superlinear force after optimizing the graph.

### 1.2 A total code test beyond linear size

We give the uniformity cost explicitly because the quantifier on the family matters.
For $n=2m$ use the indicator of $y=Ax$ over $\mathbb F_2$, with $A$ an $m$-square
matrix selected below. At odd lengths ignore the last bit. Take
$s=\lfloor m^2/(1000\lceil\log(2m)\rceil)\rfloor$.

A positive support of volume at most $s$ is specified by a graph and at most eight
support bits per vertex. For $s\ge 2m$ use at most $s$ numbered vertices with a
presence flag, three ports each marked unused, connected to a labeled terminal or
paired to another port, and a support table. Invalid descriptions can be ignored.
The number of bits is at most $s(9+3\lceil\log(3s+2m+1)\rceil)<m^2/2$ eventually.
Any one such description, interpreted by existence of a locally allowed trace,
can be correct on $x=e_1,\ldots,e_m$ and **all** $y$ for at most one matrix.
Those rows specify every column. The same bound therefore works even for this
restricted promise and for arbitrary nonnegative constants.

For random $A$ each $Ax$ with $x\ne0$ is uniform. The probability of minimum distance
at most $n/16$ is at most
$2^{-m}\sum_{i\le n/16}\binom ni\le 2^{-m+nH_2(1/16)}=o(1)$
by counting low-weight pairs and weighting the binomial sum at $1/16$.
Here $H_2$ is binary entropy, with $H_2(1/16)<1/2$ equivalently
$16^{16}<2^8 15^{15}$. Thus take the lexicographically first row-major $A$ with
distance above $n/16$ avoiding every description, or the identity if none exists.
This proves the unrestricted lower bound. Split the message into blocks of
$\lfloor\log m\rfloor$ bits and compute every subset XOR per block in $O(m)$ gates
by adding one bit to a previous subset. Combining one per block per row and testing
equality costs $O(m^2/\log m)$ in all. The unique-trace translation gives a matching
unit upper bound.

For concreteness a proposed support fits the basis tests iff it has a list of
accepting traces on the $m$ prescribed pairs and **no** accepting trace on a wrong
basis pair. Hence some fitting description exists by a $\Sigma_2^p$ predicate,
guessing the description and list and universally forbidding a false positive.
The distance check is coNP. Existence of a good avoiding matrix with a prescribed
prefix is in $\Sigma_3^p$. Deterministic polynomial time with this oracle constructs
the specified generator bit by bit, including the fallback. This is an explicit
diagonal definition in $\Delta_4^p$, with a polynomial circuit family for membership
by hardwiring $A$. It does not give a polynomial-time algorithm to generate $A$.
The witness to hardness is support counting. The same independent-law simulation
of §1.1 applies even here. In particular no universal linear implementation of
arbitrary **factorizations** follows from that simulation.

### 1.3 Exact ratio on five bits

Number the input by $a+2b+4c+8d+16e$. Prescribe ones on mask
`0x9EE1E996`, holes on `0x00060001`, zeros elsewhere. Then
\[
                       (v_{\mathbb C},v_+)=(10,25).
\]
For the signed tree use $(P_{00},P_{01},P_{10},P_{11})=((1,0),(0,1),(0,1),(1,1))$.
Contract $\sum_{ij} P_{ab}(i) C_e(j,i) P_{cd}(j)$ with row-major matrices
$C_0=(-1,1,1,0)$ and $C_1=(1,-1,0,1)$. This gives $-1$ at the holes.

For a unit matrix use mask $\sum_{ij}2^{2i+j}M_{ij}$. Write $L_{xy}$ for the
ordinary matrix product $U_x V_y$ specified by four masks $U_0,U_1,V_0,V_1$.
Use
\[
\begin{split}
 L&=(1,8,9,6),\qquad R=(6,9,12,9),\\
 B&=(5,9,1,12),\qquad D=(6,9,4,9),\qquad (E_0,E_1)=(2,4).
\end{split}
\]
The unit contraction, filling the holes by zero, is
\[
 \sum_{ijklpqs} L_{bc}(i,j)R_{de}(k,l) B_{il}(p,s)D_{jk}(q,s)E_a(p,q).
\]
There are nine vertices, eleven internal wires including the four implicit matrix
products and five exterior legs.

**Graph reduction.** Every one-bit cut has a fooling pair and every two-bit cut
a fooling triple. These are specified ones with at least one specified zero cross
corner per pair, checked in `table` by enumeration of subsets. Thus splitting the
inputs between components cannot work even over $\mathbb C$, since a product
nonzero at two corners is nonzero at both crosses. The connected $q$-input lower
bound $3q-5$ follows from at least $v-1$ internal wires at $v$ vertices and maximum degree
three. This proves the signed minimum.

Absorb scalar components, trace loops, contract parallel wires together and absorb
vertices of degree below three into neighbors as in [24B §1.1][24]. Two exterior
legs cannot share a positive vertex since across the remaining wire there are at
most two rectangles. There are five exterior sites and $r$ interior centers.
Volume is $15+5r/2$ with $r$ even. For a cheaper graph only a cycle or two
centers remain. Suppressing sites in the latter case gives three arms between
centers or two returning arms joined by a path. A returning arm must have at least
two sites by simplicity. Thus the smaller such arm has exactly two and is behind
one wire, impossible.

**Finite proof over all nonnegative reals.** Supports contract by Boolean matrix
multiplication. Try the eight support fillings. Let $H$ contain all four-tuples
of two-site boundary masks $U_xV_y$ in lexicographic $xy$ order over the
$16^4$ choices. Independently swapping the two labels at either endpoint leaves
2,344 representatives $G$ out of 8,776 tuples. These permutations can always be
passed to the adjacent tables. For $h\in G$ define
$D_h(m)=\sum_{r=0}^3 2^r[h_r\mathbin{\&}m\ne0]$. An exterior pair that forms a
chain must have all its flattening columns in this image.

1. Try any ordered pair of sites followed at the **first** endpoint by a third
   site with matrices $u,v$. Against the remaining two bits allow four arbitrary
   outside masks $m$. For each setting of the outside bits require
   $D_h(um),D_h(vm)$ to give the two actual columns, using Boolean multiplication.
   Loop over all compatible $h$, all $u,v$ and all choices of those four masks
   (untouched bits in increasing order). Only 16 cases survive, all on the
   all-zero filling with triple set $\{c,d,e\}$. Thus four consecutive sites
   are impossible by the two overlapping triples. This excludes the five-cycle.
   For three sites along a two-center arm, the other arms have lengths $2,0$ or
   $1,1$. Together with the centers these form a four-cycle. Its four exterior
   indices are the two boundary bits and the two untouched inputs. Test the
   surviving outside masks on every cyclic order by splitting the cycle into
   adjacent pairs, taking the first half in $G$, and checking whether **any**
   preimage tuple of the four columns under $D_h$ belongs to $H$. None does.
2. The remaining lengths are $2,2,1$. With the singleton fixed there are three
   pairings and two relative orientations. Order the first pair starting with
   the least remaining site (interchanging centers if needed). Take both halves
   $h,h'$ independently in $G$. At fixed singleton bit the central relation is
   a 16-bit mask on $(i,k)|(j,l)$ where $(i,j),(k,l)$ are the respective
   arm boundaries. Each position contributes the exterior cells where both
   selected arm entries are present. Enumerate subsets giving exactly the target
   slice by union, retaining even positions contributing no cells. For the two
   masks to work together, both must be unions of the same four available
   rectangles $A_p\times B_q$ for $p,q\in\{0,1\}$. Indeed the centers give
   the two subsets on each side and the singleton chooses which pairs to use.
   Enumerate all pairs of distinct subsets on each side, including the empty set
   as an option. A repeated subset can be replaced by one copy and an unused
   extra choice. Index every attainable mask by all possible partners. Of 9,690
   candidate pairs over 240 layouts with fillings, 588 have both slices
   separately attainable and **zero** have a common realization.

This proves the positive minimum even against arbitrary weights outside the
promise. The improvement is for one copy. Arbitrary joint implementations of
powers would need a new lower bound. In particular the deterministic circuit
upper bound $v_+\le O(S+n)$ from [24B §1.2][24] still applies.

## 2. What can survive a change of coefficients or network?

### 2.1 Exact equality through four bits for total functions

**Theorem.** On every total table of at most four bits,
$v_{\rm unit}=v_{\mathbb Q,+}=v_+$. On four bits exactly 10,920 of the 65,536
tables require volume 17. The rest have volume at most 12.

Through three bits one vertex suffices and attains the input-plus-vertex bound
(for a scalar use the same convention for all systems). At four bits a disconnected
solution can be replaced by unit tables on its input components at no extra cost,
by taking their supports, with an identically zero output handled separately.
Any such split also has a unit cycle implementation. For a split off one bit put
the ternary predicate at the opposite site, send the two neighbors' bits to it
and fix the two unused edges to zero while testing the singleton. For a two-two
split each adjacent pair can compute its predicate with the interpair edges pinned.

In a connected solution sharing a site, the two-two matrix has rank at most two.
A Boolean matrix of rank at most two has a partition into at most two rectangles.
Indeed restrict rows to a basis of columns, which determines them injectively.
In rank two there are at most three distinct nonzero rows. If all three occur, the
row restricting to $11$ is the sum of those restricting to $10,01$, with disjoint
supports. With at most two use row types. Thus a two-vertex unit tree works, also
simulable on a unit cycle by separating one input from each vertex using a copy
with the extra closing edge pinned. The connected minimum cannot be below seven.

In a reduced connected graph with all sites separate, volume is $12+5r/2$ for
an even number $r$ of centers. The first possibility is a four-cycle. We give
the complete finite test because excluding **support** cycles alone would give
a different answer.

**Enumeration and exact exclusions.** Split a cycle into the two pairs of §1.3,
with endpoint indices $i,j$ and external pairs $x,y$ and $z,w$. In each half the
two middle-bit values give two possibly overlapping rectangles on $(x,i)|(y,j)$
or $(z,i)|(w,j)$. Enumerate all unordered pairs with repetition of such rectangles
and index them by their union in $H$. Each nonempty rectangle determines both
support factors, and a zero rectangle contributes no paths. Order of the pair is
a free middle-bit relabeling. The 6,976 unions attainable by disjoint pairs give
a sufficient test for unique half paths. In the unit search also require at most
one common endpoint pair at each exterior cell.

Loop over orbits under input flips and permutations by repeatedly taking the
least uncovered table and removing its orbit. Check all terminal orders at a
representative. Of 402 orbits, 87 fail the preceding unit-cycle search. For each
such table try every ordered target and every compatible pair $h\in G,k\in H$
by the preimage test of §1.3. We now allow **arbitrary positive weights** on every
supported entry. The following rejection rules exhaust those candidates.

* For a fixed endpoint pair join two opposite exterior settings if this is their
  **only** common endpoint pair. The product of the corresponding positive half
  values must equal one. In a connected component of this bipartite graph each
  left value is the same and each right value its reciprocal. If a left and
  right in that component also share another endpoint pair, the output would
  exceed one. This rejects 3,762 ordered half-support cases.
* For the remaining cases enumerate every pair of actual rectangle decompositions
  from the index above. A path contributes a monomial in the 32 entries. Its
  exponent is a zero-one vector selecting one entry from each of four vertices.
  For each cell having exactly one path, the log vector of the positive entries
  is orthogonal to that exponent. Ignore unused entries (give them formal log
  zero). Reduce each exponent of a multipath cell modulo the span of these
  singleton exponents by rational row elimination. If a reduced vector is zero,
  its path alone gives one. If two are opposite, their values are reciprocal.
  Both are impossible since every path in every multipath cell is strictly
  below one. This rejects 1,032 decompositions.
* Let $S$ contain zero and all reduced vectors. Write $X^v$ for the exponential
  of the dot product with the log vector. For every remaining multipath cell
  with vector multiset $R$ and every $u\in S-S$ use the **linear** equality
  \[
                         \sum_{v\in R} X^{u+v}-X^u=0.
  \]
  Equal vector labels are the same unknown. Every unknown is strictly positive.
  A nonzero one-sign row in rational elimination is a contradiction. First try
  just equations with $u+R\subseteq S$ (278 exclusions), then all equations
  (16 further exclusions, zero survivors). For efficient indexing the probe
  doubles vector coordinates, checks integrality and absolute bound 15 and
  packs them in base 128. The shifted labels have absolute coordinates at most
  45 so equality of packed labels is exact by reduction modulo 128 inductively.
  Doubling is only for indexing. Fraction-free row operations include division
  by positive gcd. There is no inference of feasibility from lack of a refutation.

For the 87 orbits the probe also supplies a unit upper bound with two centers.
Use two disjoint-path halves $h,k$, meeting the two centers as in §1.3 but with
one direct wire between the centers. Using arm boundaries $(i,j),(p,l)$,
the middle mask on $(i,p)|(j,l)$ is a
disjoint union of two rectangles. Build subsets of its positions whose exterior
contributions are disjoint and cover the table exactly, and test membership in
this mask list. For the exceptional search case `0x6BBD` the three pairs of
rectangle masks, two arms and middle, are $(9,24576),(2457,28679),(8194,16448)$.
Here bit $4i+j$ of a rectangle mask selects row $i$, column $j$ in zero-based
pair order. The probe checks the ordinary contraction up to input symmetry,
including multiplicities at never-used positions. This proves the theorem.
It rules out a topology-unrestricted total field gap through four bits and,
by §1.3, on the displayed five-bit promise too.

**A partial-table extension at rank two.** Even with holes, a feasible nonnegative
two-factor dot-product table of inner dimension two with at most four columns has
a rational realization of that dimension. Here entries prescribed are only zeros
and ones. Keep the supports of the rows and columns of the two factors, so all
prescribed zeros are automatic. In the given solution merge equal vectors on
either side, retaining the union of the requirements. Strip vertices of degree
at most one in the bipartite graph of required ones. They can be restored in
reverse order with rational entries on their support. At one neighbor split the
unit dot product equally among the common positive coordinates, choosing unused
entries arbitrarily positive. At none choose any supported values.

In the core, two distinct row vectors with a common required one cannot be
proportional. Two common ones would therefore force the corresponding two column
vectors equal, impossible. Thus there is no four-cycle. A singleton-support row
requires equality of one coordinate across all its neighboring columns. A row
supported on both coordinates with just two neighbors is solved by their invertible
two-by-two system (distinct vectors with a common one). Positivity persists under
small perturbations. There is at most one full-support row with three or more
neighbors since two triples among four columns intersect in at least two.
In its absence simply approximate the columns rationally respecting support
and the coordinate equalities, then solve the rows.

If such a row exists, first approximate its two positive coefficients rationally.
Its neighboring columns lie on a common line of dot product one. Choose nearby
rational points on the new line respecting coordinate zeros, using the intercept
for any axis point. Distinct points on this line differ in **both** coordinates.
Hence no coordinate equality, even transitively, ties two of them. There is at
most one other column. Copy any tied coordinates into it and approximate its
other coordinates respecting support. All required singleton rows and two-neighbor
rows can now be solved rationally as above. This proves the claim for trees,
without covering partial cycle targets by the total-table enumeration.

### 2.2 Arbitrary heights via successive positive bases

Use the path form of [24B §3.1][24]
\[
                  T(x)=\sum_y e(x,y)\prod_{i=1}^k \lambda_i^{b_i(x,y)}
\]
with Boolean circuits for the selectors and enable, and positive real entries.
Polynomial size here includes $k$, circuit size and guess length. Allow polynomial
advice by length, with no precision charge on unrestricted rational entries.
Summing over a polynomial-state chain of choices with rational transition weights
costs polynomial volume. Guess the binary indices, reject unused codes, use a
unique Boolean trace to select the transition entries, and attach selected
unary weights. This works for arbitrary real heights in the input description
and arbitrary rational heights in the new one.

**Positive basis lemma.** In any finite-dimensional $\mathbb Q$-subspace $V$ of
$\mathbb R$ every finite set of strictly positive elements is contained in the
strict positive rational cone of some basis of strictly positive elements.
Take an arbitrary rational basis and use real coordinates in its scalar extension.
Evaluation is a nonzero real linear form $l$. Normalize the given vectors by
$l$ to the hyperplane $l=1$. In that affine space a simplex of full dimension
contains the finite set in its relative interior (dilate a simplex about its
barycenter). Approximate its vertices by rational vectors before normalization.
Their evaluations stay positive and their normalized simplex still works by
continuity of invertible linear systems. The unnormalized vectors give a
rational basis, with strictly positive coordinates by the same argument,
rational by invertibility over $\mathbb Q$. Dimension one is immediate.

**Theorem.** A common field of polynomial degree suffices for
$\mathcal N_{\mathbb Q}$ with **no height hypothesis**. Start with a positive
basis containing 1 in its positive cone. At each step choose a new positive
basis of the same field containing in its cone both the old basis and all its
products by $\lambda_i$. The two transition matrices are positive rational.
After the last step apply a positive rational linear functional taking 1 to 1,
for instance equal positive coefficients in the last basis scaled by the sum
of the coordinates of 1 (which remain positive). The sum of final path vectors
is exactly 0 or 1 in the field. This proves the result. No per-factor rounding
or low-bit coordinates are needed.

**A version that can forget an extension.** Work in a descending sequence of
finite real number fields $K_0\supseteq\cdots\supseteq K_k=\mathbb Q$.
At step $i$ require $\lambda_i\in K_{i-1}$, so all future factors belong to $K_i$.
Start with $V_0=\mathbb Q$. In a $K_i$-basis of $K_{i-1}$ beginning with 1, take
all coefficients of the elements of $V_{i-1}+\lambda_i V_{i-1}$ and let their
$\mathbb Q$-span, including 1, be $V_i\subseteq K_i$. A basis of the source
space suffices to form this span. Suppose all $\dim_{\mathbb Q} V_i$ are polynomial.

Use a $K_i$-linear map $P_i:K_{i-1}\to K_i$ fixing 1 and sending every other
basis element to a rational number sufficiently near its actual real value.
Choose these approximations anew so that the old positive basis vectors and
their $\lambda_i$ multiples **all** have positive images. This is possible by
finiteness and continuity in the coefficients of the map. Their images lie in
$V_i$. Use the lemma to express them with positive rational transition matrices.
For each input, applying $P_i$ to the current total preserves its Boolean value
and commutes with every still-unprocessed suffix by $K_i$-linearity. Thus the
path-by-path recurrence has the right total at every stage. At the end all
states are rational. Only the transition matrices, of polynomial dimensions,
need to appear in the new network. Even exponentially large field bases used
to establish their existence are free of any algorithmic claim.

Two examples indicate the distinction from a bound on the whole field.

* Take groups of parameters in polynomial-degree fields whose basis products
  are linearly independent over $\mathbb Q$ (joint linear disjointness).
  Process one group at a time, retaining the remaining compositum until the
  group ends. Use its field basis over the future compositum at that step.
  Within the group the span stays in its field, then drops to $\mathbb Q$.
  This allows exponentially large joint degree.
* Put $u_0^{2^d}=1/2$, $u_j=u_0^{2^j}>0$. Process increasing $j$ in
  $\mathbb Q(u_j)$ with arbitrary positive rational polynomials in $u_j$
  of polynomial degree (coefficients can have either sign). This includes
  $u_j,1-u_j$ and repeated uses. At each group end use the basis $1,u_j$
  over $\mathbb Q(u_{j+1})$, valid by Eisenstein on reciprocals as in
  [24B §3.1][24]. The two coordinates are even and odd coefficients collected
  as polynomials in $u_{j+1}$. For $d$ and total degree budget polynomial,
  the carried polynomial degree is at most that budget, so the dimension
  condition holds despite initial degree $2^d$. Empty groups can use a
  factor of one. This works inside arbitrary enabled sums, with no lookup
  of the exterior truth table.

**Why these projections need a hypothesis.** They can cost exponentially many
states even on a trivial bit, if asked to keep the coefficient span above.
Take $m$ square roots of distinct primes and order the factors in two passes
through the roots. Make the second pass use the same roots. In the first pass
no future field can yet drop any of them. The span then contains every squarefree
product. To verify independence inductively, sign flips in the field already
built act diagonally on the product basis, with distinct characters. If the
next square root were in that field it would be a simultaneous eigenvector
(each flip sends it to a root of the same square), thus a rational multiple
of one product, impossible by prime valuations. The degree doubles and the
flips extend with either sign on the new root. This proves the assertion.
One can make the bit identically one even with all these factors used, for
example take all selectors one and append the reciprocal of the product of the
primes. Reordering and other changes can help. This is a limitation of the
specified construction, without a lower bound against all orders.

### 2.3 The remaining arithmetic gap

Algebraic specialization by [24B §3.1][24] preserves the support and every
Boolean equation, so unrestricted real feasibility can be reduced to real
algebraic feasibility. The fixed-support irrational example there precludes
an inference to rational points of those same equations. Already one product
of two unknown entries need not be linear. Treating products as independent
variables can lose the ability to implement their new weights by a small graph.
The positive basis procedure explicitly implements its replacement weights.

For another exact boundary, suppose at most two paths are enabled per input
in some real path representation. A singleton path has weight one and each
of a pair has weight strictly below one. The incidence rows of all weight-one
paths span a rational subspace on which the real log functional vanishes.
All lighter enabled rows lie outside it. Advise a basis of at most $k$ binary
rows and test span membership by rational elimination in polynomial bit cost
(minors have absolute value at most $k!$, or advise a rational annihilator
by minors). Give the former paths weight one and the latter weight $1/2$.
This gives an exact dyadic simulation at ambiguity two. For three paths a
nonunit weight alone need no longer determine the multiplicity.

Neither quantifier elimination for real closed fields nor the stated simulations
settle $\mathcal N_{\mathbb R}=\mathcal N_{\mathbb Q}$ or the polynomial-bit
dyadic question. A negative class answer still entails a separation from
$\mathrm P/\mathrm{poly}$ within $\mathrm{NP}/\mathrm{poly}$.

## 3. A one-sided oracle beyond adaptive NP with advice

All oracle classes in a displayed relativized world use the same base oracle,
including at inner levels. A slash permits designated advice at each length.
Normalize $\mathrm P^{\mathrm{NP}^O}$ to deterministic computation with access
to existential oracle circuits. This includes direct base queries by using
zero guesses. Charge full query lengths.

**Theorem.** There exists $O$ such that
\[
 \mathrm{NP}^O=\mathrm{UP}^O,\qquad
 \Sigma_2^{p,O}\not\subseteq \mathrm P^{\mathrm{NP}^O}/\mathrm{poly}.
\]
In particular existential oracle SAT has unit one-sided representations in
the relativized path model, yet even $\mathrm{PH}^O$ with no advice on the
left escapes the indicated advised class. This also implies
$\mathrm{coNP}^O\not\subseteq\mathrm{NP}^O/\mathrm{poly}$, since otherwise
a leading existential guess and the advised coNP verifier put the entire
second existential level in $\mathrm{NP}^O/\mathrm{poly}$.

This addresses the adaptive alternative to the higher-level question.
It leaves [Fortnow's Problem 6.1](https://lance.fortnow.com/papers/files/open-oracle-survey.pdf#page=4)
open here. We prove the needed restricted switching bound directly.

### 3.1 Free rows and hidden answers

At length parameter $n\ge1$, let $M=2^n$, $p=2^{-\lfloor n/2\rfloor}$.
A free query has tag 0 followed by three $n$-bit strings $x,b,z$. An input
$x$ has $M$ rows $b$, each with $M$ cells $z$. Its language bit is
\[
                      [\,\exists b\ \forall z\ O(0xbz)=0\,].
\]
Independently in every row pick a uniform address $z$ and a live flag of
probability $p$. A fixed row contains the singleton at its address. A live row
is provisionally a variable choosing between that singleton and empty.
Independently for each $x$ choose a uniform live row $J_x$ among its rows
when possible, then use a fair bit $B_x$ to delete the mark there if $B_x=1$.
All other marks stay. When no live row exists leave everything marked.
Different length parameters are independent.

As in [24B §3.3][24], for every string $C$ of length $l\ge1$ give a code row
of tag 1 followed by $C$ and $4l$ address bits. Its independent uniform raw
address is marked iff $C$ is a valid existential oracle circuit accepting on
some guess. Require each query to cost at least one unit and total query cost at most
$l$ in the encoding, padding
as necessary. Malformed queries return zero. Activity uses strictly shorter
answers. All raw addresses are independent of all free data. Guessing the
address decides the existential circuit language unambiguously. An NP machine
unrolls to such circuits in polynomial time, by including the nondeterministic
bits and simulating the computation, testing all possible query lengths at
each step and selecting the actual answer. This proves the uniform equality.

For definiteness set $s=2^{\lfloor n/100\rfloor}$ for all sufficiently large $n$.
Allow descriptions of length at most $s$ including hardwired advice, with
at most $s$ adaptive existential questions of individual description length
at most $s$ and no other access to $O$. Truncate on budget overrun and interpret
malformed questions as false. One may use clocked circuits or deterministic
procedures giving the next question from the answer history, bounded on all
histories. Every polynomial advised computation fits eventually. Only oracle
data through length $s$ matter.

### 3.2 Reducing the adaptive computation to block DNFs

First condition on all free data and the **actual** oracle table through this
length. For a fixed description take its true adaptive runs on every $x$.
For each affirmative question pick the lexicographically first satisfying
guess. Expand each of its positive code answers by the same rule, recursively,
without expanding negative answers. The sum of children's query costs at a
code answer is at most one fifth of its length. Starting at each question
there are at most $2s$ base queries in the resulting tree. Include repeated
queries. Thus at most $2Ms^2$ queries occur in all selected trees.

Inactive code rows still have independent uniform raw addresses under this
conditioning. Indeed activity is a function of the shorter actual rows, a
marked row fixes its raw address and an inactive row puts no restriction on
its address. This describes the whole conditioning event, including any
constraints from longer rows. The selected trees use only actual answers.
For $L=3n+1$ and $r=s^2$, the probability of coincidences with raw addresses
in at least $r$ **distinct inactive** rows with $l\ge L$, somewhere in one
description's trees, is at most
\[
                         (2Ms^2)^r 2^{-4Lr}.
\]
Select one query per distinct row and use the conditional independence.
With fewer than $2^{s+1}$ descriptions the failure bound is summable.
Off this exceptional event each description has a list of fewer than $r$
inactive long row names covering all such matches.

**Restart the conditioning.** Fix raw code addresses and all free data except
the whole parameter-$n$ block. These are independent of that block. Do **not**
condition on the previous exceptional event or its complement. Enumerate every
description, every list of at most $r$ long row names of length at most $s$,
every $x$ and every binary answer history through depth $s$. This gives at most
$2^{O(s^3)}$ next questions even though the procedure can be adaptive. For each
question form an unrestricted nondeterministic query procedure as follows.

* Use fixed background data away from the block, including code answers with
  $l<L$ which cannot depend on this block.
* At longer code rows return zero off the raw address, at invalid rows and on
  the list. Otherwise **require** a satisfying guess for the code circuit,
  evaluated recursively with these same rules. Return one on success, abort
  the path on failure. No option of answering zero is provided at such a match.
* Read the block literally. Accept if the existential question succeeds.

For any actual block on which the list comprises only inactive rows, all
returned answers on completed paths are true by induction on query length.
In particular negative existential questions stay negative. For a covering
list the chosen expansions of every true affirmative question survive, since
no needed negative address match was omitted. Thus on the true history each
next answer agrees, by induction also giving the same adaptive history.
There is no soundness assumption for false lists. This uses only the trees on
the actual runs, while the enumeration covers **all** histories independently
of the block.

A completed path in the procedure queries at most $w=2s$ cells of the block
by the same geometric sum, even on hypothetical data. Enumerating accepting
transcripts gives a disjunction of conjunctions of at most $w$ signed cell
literals, called a width-$w$ DNF. Every such DNF is fixed before drawing the
block. Arbitrarily many terms are allowed.

### 3.3 Switching on rows with a hidden singleton

**Lemma.** For any fixed finite width-$w$ DNF, $1\le w<M$ and $0<p<1$, there is a decision
tree after the provisional restriction that queries live row bits. The probability
its depth reaches $t\ge1$ is at most
\[
                  \sum_{q=t}^{t+w-1}(4w(w+1)p/(1-p))^q.            \tag{1}
\]

Generate an address by choosing a uniform subset of $w+1$ cells of its row,
then a uniform index in that sorted subset. Do this independently even for
fixed rows. This has the required distribution. Condition on the subsets only.

Order terms and literals once. In selecting terms regard every unanswered live
row as allowing **any** singleton in its subset or empty. In executing a query
use its sampled index and ask just whether its mark is present. Repeatedly
take the first term not identically false under the enlarged possibilities,
given fixed rows and earlier answers. If none, return zero. If already true
return one. Otherwise query **all** unanswered live rows on which that term
depends, in order of first relevant literal, even when the term has already
been killed during that batch. Continue with the resulting answers. This
computes the restricted DNF because the actual possibilities are included in
the enlarged ones. An extra query can be spent even on a literal that would
be constant at the actual address.

For a restriction giving a long tree choose a canonical long path, retaining
whole batches through the first total $q\ge t$. Change the queried rows to
fixed singletons in their own subsets, choosing in each the first singleton
satisfying that batch's term locally. This is possible. A positive requirement
forces a particular available singleton and all negative requirements must
allow it. If there are only negative requirements at most $w$ cells are ruled
out. For each row record the position of a relevant literal in the term,
the **old** index in its subset, the chosen path's occupancy answer and a
batch-end flag. There are at most $(4w(w+1))^q$ records.

Decode one batch at a time. Restore earlier batches temporarily at their old
indices with their path answers, allowing empty. Find the first term not
identically false as above. It is the original current term. Earlier false
terms stay false because every alteration of a still unanswered row is a
restriction of its enlarged possibilities. The selected term survives since
its relevant live rows were set to satisfying singletons and later changes
cannot affect it. Read the record segment up to its batch-end flag to recover
the rows and restore the answers. After all batches replace the recovered
rows by live flags at the old indices. This proves injectivity for each $q$.
The original restriction has probability $(p/(1-p))^q$ times its modified
restriction, since index probabilities are the same. Summing proves (1).
Keeping the subsets in this proof matters. Moving an address outside its
allowed set could revive an earlier term with a positive literal there.

### 3.4 Simultaneous reduction and direct product

Apply (1) at $w=2s,t=s^4$ to every DNF in the restarted enumeration. They
can all use the same subsets and indices. The base in (1) is at most
$2^{-\Omega(n)}$ eventually, so the union failure is summable even with
$2^{O(s^3)}$ tests. With probability $1-o(1)$ every input also has at least
$L_0=\lfloor pM/2\rfloor$ live rows, with summable failure. Indeed for one
count $Z$, $\Pr(Z\le pM/2)\le 2^{pM/2}(1-p/2)^M$ by the moment of $2^{-Z}$,
then union bound over $M$ inputs. Both events here are determined **before**
choosing $J_x,B_x$. Fix good provisional data.

For each description and list, composing the trees through any adaptive
answer history takes at most $d=st$ row-bit queries per input. Run them for
all $M$ inputs, allowing access across inputs. There are at most $Q=Md$
queries. Even allow a probe at row $J_x$ to reveal that it is the selected
row and give its coin. Do not reveal the other coins. Conditional on the
transcript each unhit address is uniform on the as-yet untested live rows
of its input and each unhit coin remains independent fair. This follows
inductively by revealing a match and coin only when found. Repeated probes
carry no new information.

At most $2Q/L_0=o(M)$ inputs can use at least $L_0/2$ distinct probes each.
Until that many probes at any one input the probability of a fresh hit
there is at most $2/L_0$ conditionally. Thus hitting at least $M/2$ inputs
requires at least $M/4$ such early hits for large $n$. By union over sets of
query times and successive conditioning, its probability is at most
\[
             \binom{Q}{M/4}(2/L_0)^{M/4}\le (8ed/L_0)^{M/4}.
\]
On transcripts hitting fewer than $M/2$ inputs the probability that all output
bits agree is at most $2^{-M/2}$ by the independent remaining coins. This
bounds success by $\exp(-\Omega(M))$ per candidate. Union over $2^{O(s^3)}$
descriptions with lists still gives summable error.

Finally add the first exceptional probability from §3.2, without conditioning
the direct product on its complement. Success by a real computation would
give success by some enumerated candidate unless one of the exceptional
events occurred. The tail sum tends to zero, giving almost sure eventual
failure of **all** budgeted descriptions. This proves the theorem.

The proof spends a short list on affirmative questions over the actual runs.
For a $\Pi_2$ verifier, universal choices may range over all the raw addresses,
and the number of required affirmative proofs need not fit that list argument.
The result excludes a relativizing collapse into the advised adaptive first-level
oracle class. It leaves $\Sigma_2$ versus $\Pi_2$ and collapse at higher levels
undecided.

## 4. How much more does one-sided SAT give?

### 4.1 Weak prediction on a normalized proof

In the unrelativized setting assume $\mathrm{SAT}\in\mathcal N$. By the advised
many-one reduction of [24B §3.2][24] we have $\mathcal N=\mathrm{NP}/\mathrm{poly}$,
the linear ambiguity and near-regular count results there, and
$\mathrm{Few}/\mathrm{poly}=\mathrm P^{\mathrm{NP}}_{\parallel}/\mathrm{poly}$.
In particular take any normalized positive proof system for the **OR** of two
equal-length SAT instances. On a nonempty pair the law of the internal guess
has probabilities equal to its enabled path weights. Order the pair canonically,
with a fixed tie rule. Consider a polynomial-size advised predictor taking the
pair and that guess and outputting one of the two positions, possibly with
polynomially many independent fair coins.

**Criterion.** Under the hypothesis, the following are equivalent.

1. For some such system the predictor has success at least $1/2+\gamma$ on
   **every** pair with exactly one satisfiable instance, for inverse-polynomial
   $\gamma>0$. Success means choosing the satisfiable side. There is no required
   behavior when both are satisfiable.
2. $\mathrm{coNP}\subseteq\mathrm{NP}/\mathrm{poly}$.
3. SAT and its complement are both in $\mathcal N$.

Moreover, given 3, one can **choose** a system with a perfect prediction rule.
The criterion concerns an efficiently readable bit of a path. It supplies no
sampler for that path.

To deduce 2 from 1, include coins as equally weighted extra paths. Split the mass
between positions by the predictor. We need ordinary NP/poly tests that, on
mixed pairs, certify the satisfiable side, and on pairs of satisfiable instances
never certify both. Here the split masses need not themselves be Boolean.
Use the path approximation of [23B §1.1][23] on the whole system with error
budget $\eta=\gamma/16$ (take a smaller rational inverse-polynomial margin
if necessary). The log reconstruction distorts retained paths by a common
relative bound, and dropped and rounding mass are bounded in total. This bounds
the **sum of absolute path errors** by $\eta$, so each split changes by at most
$\eta$ as well.

For clarity, use the same constants as [24B §3.2][24] with this $\eta$.
The relative loss on retained mass before rounding is bounded by
$2^{2\eta/512}-1$, and dropping and rounding together cost at most
$(1+2^{\eta/512})\eta/256$. Their sum is below $\eta/4$.
Give each numerator ticket the path's predicted position. Thin the common
ticket universe to a polynomial target $D$ using one advised $k$-wise independent
selection as there, now $k=2(2n+3)$ for input length $n$ per formula. Each
side's count has mean at most $(1+\eta)D$ and differs from its mean by less
than $\eta D$ simultaneously for all pairs and positions for some selection.
Indeed the even-moment bound there works with the upper mean bound in the
exponential moment, including zero means, giving at most
$(2e(1+\eta)k/(\eta^2D))^{k/2}$ per event. Take a power of two
$D\ge 1024k/\eta^2$ below twice that bound, scaling up the starting denominator
before selection. The union bound over $2^{2n+1}$ events suffices.

Certify a position by guessing distinct selected tickets giving count strictly
above $(1/2+\gamma/2)D$. The error is below $2\eta D$ per position, proving
both requirements. Now put a directed edge $x\to y$ on distinct satisfiable
instances when the test certifies $x$ against $y$. There is at most one direction
per unordered pair. Find a short list of satisfiable $x$ such that every
satisfiable $y$ outside the list has some listed $x$ **without** $x\to y$.
On the remaining set choose a vertex with outdegree at most half the remaining
size minus one half, add it and retain only its outneighbors. This takes at
most $n+1$ steps. Advise the list. To certify unsatisfiability of $y$, check it
is unlisted and give certificates that **each** listed instance wins against
it. Every unsatisfiable $y$ passes, and no satisfiable $y$ can pass. An empty
list is harmless at a length with no satisfiable instances.

To deduce 3 from 2 use the assumed equality with $\mathrm{NP}/\mathrm{poly}$
and hardwire the advice. To deduce 1 from 3 use disjoint branches certifying the
first instance or certifying its negation and the second. Read the branch bit.
The two-sided uniform collapse of [23B §1.4][23] then applies. Even the weaker
level-three collapse follows by [24B §3.2][24] since 2 puts every fixed level
in $\mathrm{NP}/\mathrm{poly}$ by induction using designated advice.

This is related to [single-valued selection](https://epubs.siam.org/doi/10.1137/S0097539794268315).
Here neither an original satisfying assignment nor a unique side on double
YES is required. The oracle of §3 rules out even this weak prediction guarantee
as an automatic relativizing consequence, including for an unambiguous proof.
The argument also yields an ordinary dichotomy. Unless the two-sided collapse
holds, **every** normalized pair system and polynomial-size predictor fails
the stated advantage on some mixed pair at infinitely many lengths (finite
exceptions can be hardwired).

### 4.2 Why even uniform exact counting does not follow by relativization

There is another oracle $A$ with existential oracle SAT in $\mathrm P^A/\mathrm{poly}$
and an $\mathrm{NP}^A$ language outside both uniform $\mathrm C_{=}\mathrm P^A$
and $\oplus\mathrm P^A$. Here the first class tests whether a signed gap is zero.
This rules out uniform US (exactly one accepting path), Few and FewP as well,
by testing count minus one or using the finite-difference construction of
[24B §3.2][24] without advice. It does not conflict with the **advised**
signed simulation there. Ordinary $\mathrm{NP}\subseteq\mathrm{PP}$ and
$\mathrm{NP}\subseteq\mathrm{MA}\subseteq\mathrm{AM}$ already follow from
threshold counting or sending the witness.

Use free strings $0z$ and language $1^n$ iff some $n$-bit $z$ has $A(0z)=1$.
At length $2l+1$ a tagged query $1aC$ with $|a|=|C|=l\ge1$ addresses an entry
in book $a$. Require at least one entire book at each length to give all correct
existential circuit answers on descriptions $C$ (invalid descriptions get zero).
Use the same length convention as §3.1. Other books are arbitrary. This
requirement is always extendible in length order and advising one book name
per length suffices for deterministic decision.

Diagonalize against clocked gap-zero and parity machines successively. At a
stage choose $n$ beyond all frozen lengths, with time bound $s\ge 2n+1$
polynomial for that machine and $2^{n/2}>s$. Fix all lengths through $n$
consistently. Consider all valid completions through $s$, setting irrelevant
free cells arbitrarily to zero and leaving the $2^n$ target cells and the new
book entries variable. The machine gap on $1^n$ is a multilinear polynomial
of degree at most $s$ in these bits, by summing signed computation transcripts
with positive answers contributing a variable and negative answers one minus
a variable, then reducing powers on the Boolean cube. Use rational coefficients
for a gap-zero machine. For parity take the accepting count minus one over
$\mathbb F_2$, also a zero test.

If the machine were correct on every valid completion, this polynomial would
vanish at every nonempty target with valid books. Remove book requirements in
**decreasing** length order. Fix all other bits with shorter books valid and
longer books arbitrary. Correct contents at this length are now fixed.
The polynomial vanishes whenever **any one** of the $2^l>s$ books is set to
those contents, since $2l+1>n$ gives $l\ge n/2$. Translate each book bit by
its correct value (equivalently complement the required ones). In the unique
multilinear expansion on the cube, setting any one whole book to zero kills
the function identically. Uniqueness follows by induction on variables using
values zero and one. Hence each nonzero monomial must touch every book, which
exceeds the degree. Thus the requirement can be removed.

With all new books arbitrary, fix them. A polynomial vanishing for every
nonempty target must be a constant multiple on the cube of
$\prod_z(1-X_z)$, of degree $2^n>s$ unless the constant is zero. Therefore it
vanishes on empty too, even with valid books, a contradiction. Freeze a failing
valid completion through $s$ and continue. The argument also works over every
fixed prime for the corresponding test of count equal to a fixed residue.

The two worlds answer different strengthenings. Neither gives an ordinary
collapse from one-sided SAT alone. In particular no nonrelativizing PH collapse,
or proof that such a collapse is impossible, is asserted here.

## 5. Reproduction and scope

Run [the probe][probe] from the repository root.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -W error -B rhofloor/sketches/blueprints/seam_25b_unrestricted_nonneg_volume_5cycle_lift_and_sat_ph/probe_seam25b.py)
~~~

It checks assertions, the active error filter, disabled bytecode writes, niceness
at least 10, the one-GiB address-space limit and affinity of exactly one CPU.
It writes no files. The randomized controls use seed 250325. All proof checks
are integer or rational. The only searches used as finite proofs are in
§§1.3 and 2.1. In particular the oracle proofs do not extrapolate from a small
experiment.

| Probe | Result or purpose |
|---|---|
| Joint traces and codes | Seven connected differences and 21 intersections for a three-bit trivalent example. All 512 systematic three-by-three generators distinguished on basis messages. |
| Five bits | All 32 contractions and 15 fooling tests. Each outside mask tuple $(9,6,6,10),(6,9,9,10),(9,6,6,3),(6,9,9,12)$ occurs four times. No outside cycle. Zero common-center successes among 588 separate successes. |
| Four bits | 402 orbits. For the 87 hard orbits, every cyclic support is ruled out by the half-value, log or shifted-monomial tests and a six-vertex unit realization is verified. Counts at the half and path levels use different units. |
| Scalars | 174 labeled cores through four by four. A degree-16 repeated-root chain checks 81 positive products and all 16 normalized subfamilies by exact interval bases. Sixteen binary incidence rows and 256 two-path sums. |
| Switching | 50 width-two examples, all 216 provisional restrictions per example with the chosen three-cell subsets and all eight occupancy strings. Decode 7,476, 3,357 and 633 encodings at thresholds 1, 2 and 3, checking injectivity and the probability ratio. |
| Oracle | 32 raw worlds in 15 actual fibers, 14 with a selected coincidence. Check soundness, preservation of the adaptive history and the conditional product of unused addresses. Eight adaptive trees on 512 worlds apiece check the remaining product law at 350 leaves in total. These tiny circuits do not model asymptotic padding. |
| Prediction and books | All $3^{10}=59,049$ five-vertex orientations allowing abstention, 16 positive margins and 32 three-book polynomial checks including parity. |

The strongest remaining questions are efficient explicit superlinear lower
bounds with a short signed source, growing unrestricted ratios, polynomial
rational simulation with no control on coefficient spans, and the higher
alternations of the hidden-address oracle. None follows just by changing a
constant in the finite searches or the switching bound.

[24]: ../seam_24b_unrestricted_nonneg_volume_amplification_and_sat/SEAM_REPORT.md
[23]: ../seam_23b_nonneg_volume_n_closure_and_lower_bounds/SEAM_REPORT.md
[22]: ../seam_22c_nonquadratic_compressors_and_noncancellative_volume/SEAM_REPORT.md
[probe]: probe_seam25b.py
