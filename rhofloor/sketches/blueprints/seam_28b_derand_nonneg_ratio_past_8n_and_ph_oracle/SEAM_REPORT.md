# Seam 28B · Positive volume, deterministic promises and ordered oracle searches

## Findings

* For a **total polynomial-time** predicate I get unrestricted positive
  volume at least $(3+5/(2c_3)-o(1))n$, where
  $c_3=3\arccos(5/6)/(4\pi)$. In particular the coefficient exceeds
  **20.879**. This uses Li's explicit sumset extractor and the
  subcubic pathwidth bound in Gaspers' manuscript. The argument below
  also gives **13** with an elementary layout bound. This is a change
  of predicate and proof from 27B. I do not get superlinear volume.
* The pair-query separation admits deterministic selection in
  $\mathrm P^{\Sigma_4^p}$, or by direct enumeration in time
  $2^{O(n\log n\,g(n))}$ for ratio $\Omega(g(n))$ over a range
  including slowly growing $g$. The full 27B ratio is retained in the
  hierarchy construction. This does not give E, NP or P uniformity.
* A **total** five-bit table `0xB20941F6` has exact volumes
  $15$ complex and $25$ positive, rational and unit. The ratio is
  **5/3**. On Cartesian powers even joint positive networks pay
  at least **3/2** times signed volume. No growing total gap is proved.
* I propose a single oracle $O$ with $\mathrm{NP}^O=\mathrm{UP}^O$
  and $\Sigma_d^{p,O}\not\subseteq\Pi_d^{p,O}/\mathrm{poly}$
  for **every** $d\ge1$. The main lemma is an ordered existential
  search with successive corrections. It has a pointwise tail bound
  over addresses. A bounded simulation is defined even when it errs.
  This distinction lets us use dense worlds and switch again.

These are Stage 1 arguments for review. The last result would give the
oracle in [Fortnow, Problem 6.1](https://lance.fortnow.com/papers/files/open-oracle-survey.pdf#page=4).
It warrants independent checking. There is no unrelativized class
separation or claim of priority. The [probe](probe_seam28b.py) checks
finite parts and hostile examples. It cannot certify an infinite
class separation or the external graph and extractor theorems.

### Model

Sum the product of the local tables over all internal binary wires.
A vertex has at most three indices. Volume charges one per vertex,
internal wire and exterior bit. Subscripts $\mathbb C,+,Q,U$ stand for
complex, nonnegative real, nonnegative rational and zero-one tables.
Output must be exactly Boolean at all specified inputs. There is no
condition at holes. A positive network gives a support realization
by existentially joining local supports. All support lower bounds
below therefore include arbitrary ambiguity and real weights. Graphs
are unrestricted. Logarithms are binary.

The starting arguments are Seam 27B §§1–2,5 and
[26B §§1,3,4,6](../seam_26b_growing_nonneg_ratio_general_rational_and_infinite_ph_oracle/SEAM_REPORT.md).
The 27B report is in the separate 27B checkout.

## 1. From a single edge cut to the change of a fiber

### 1.1 First test, distance and cycles

For a connected trivalent component with $p$ free ports and cycle
rank $h=e-v+1$, the degree equation gives **exactly**
$v=p-2+2h$. A tree with at least three leaves has *some* balanced
edge, by taking a leaf-weight centroid and its largest branch.
A pendant edge need not be balanced. For a relation on those ports
requiring at least $2^b$ rectangles at every balanced split, take
a spanning tree retaining the terminal leaves. Restoring $h$ edges
makes its balanced cut cost at most $1+h$. Thus $h\ge b-1$.
For ordinary matrix rank the same statement holds even with signs.

Neither premise about the port relation follows from the 27B residual.
For example use two disjoint trivalent equality trees on $m$ ports
each. XOR corresponding ports at $m$ exterior sites. The support is
the repetition code at distance $m$. Both sites' values occur, each
site has two permutation slices, and both trees attain $p-2$.
There are two traces per word, so a factor $1/2$ on one tree gives
exact positive output. This refutes inference from local resistance
and distance alone. It does not have high rate.

Even before peeling, for parity check matrix $H$ of rank $r$ the
flattening of kernel membership at $S\mid T$ is equality of the
two syndromes. After deleting zero rows and columns there are
$2^{r_S+r_T-r}$ disjoint all-one blocks, where $r_S,r_T$ are the
column ranks on the two sides. This is both ordinary rank and
rectangle number, by one diagonal cell per block. So the cut bits
are at most the redundancy, $o(n)$ for the 27B parameters. Pinning
some coordinates replaces equality by a translation and does not
increase this ceiling. In particular high dual distance alone
does not give linear cut bits there. Also, extra cycles in the last
residual would give no extra charge on a branch that peels everything.

There is a concrete upper bound for the Vandermonde family.
Write $t=\lceil\log n\rceil$, $d=\lfloor\sqrt{n/t}\rfloor$ and
$R=(d-1)t$. Compute the $R$ binary checks by grouping the inputs
in chunks of $a=\lfloor\log R\rfloor$ bits. Precompute all subset
XORs in each, extending a smaller subset by one element. One choice
per chunk per output, followed by zero tests and an AND, costs at most
$$
 s_0=\lceil n/a\rceil(2^a-1-a)+R(\lceil n/a\rceil-1)+R-1 .
$$
Constants and inversions are free. All inputs matter by distance.
Hence $v_+\le v_U\le 5s_0-2n=O(n^{3/2}/\sqrt{\log n})$ for
large $n$. The exact minimum remains open. With
$O(n)$ checks of bounded weight one can directly sum the individual
check costs instead, obtaining linear volume. Neither family
justifies a general superlinear lower bound from distance.

### 1.2 Second test, a dense total target and one balanced cut

Use the Boolean extractor of [Li, Theorem 7.13](https://arxiv.org/pdf/2303.06802#page=38)
with error $1/4$ for the XOR of two independent $n$-bit sources
each having min-entropy at least $k=\lceil C\log n\rceil$.
Fix a sufficient constant $C$. This is the external explicitness
input. The polynomial-time family $f_n$ has at least $2^{n-2}$
ones by two uniform sources. No all-one rectangle across **any**
variable split has both side sizes at least $K=2^k$. Indeed take
uniform independent elements from the two sides and extend by
zeros on the complementary coordinates. Their XOR is uniform on
that rectangle. Call this the rectangle property. A balanced
cut alone gives a lower bound of only $n/3-k-O(1)$ bits by this
rectangle-size argument at balance $1/3$, or $n/2-k-O(1)$ at
half. The bound below almost doubles even the latter.

For context the combination of Li's function with circuit cutwidth
is due to McGuire, Schlesinger and Williams, *Explicit Functions
Requiring Larger Than 4.5n Size Circuits*, listed in this
[reference index, entry 25](https://qourat.com/research/pnp-testbench/#references).
Here the proof is for arbitrary cyclic support constraints, with no
gate order or functional internal variables assumed.

### 1.3 Third test, choose the split separately for each trace

Reduce a realizing support by deleting irrelevant scalar components,
tracing loops, contracting parallel edges together and absorbing
vertices of arity at most two with internal neighbors. All operations
are existential and do not increase volume. Across components the
support is a Cartesian product. There must be a component with
at least $K$ local words. Otherwise multiply component sizes until
the product first reaches $K$. It is then below $K^2$ and the
remaining product exceeds $K$, impossible. The product off that
component is less than $K$ by the same property. Thus this large
component has $m\ge n-k-2$ exterior bits and at least $2^{n-2-k}$
words. It inherits the rectangle property by fixing all other
components to one accepting setting. It is trivalent for large $n$.
Denote its vertex count by $v$ and the cutwidth of an arbitrary
vertex ordering by $w$, counting only internal edges.

At a gap and a fixed assignment of its crossing wires, let $L,R$
be the possible exterior words on the two shores, allowing *all*
internal choices. Their product is accepted. Select a full trace
for each word. Along that trace, at the first gap with $|L|\ge K$,
the previous left fiber has size $<K$ and the new right fiber
has size $<K$. Such a gap exists by the endpoint counts. There is
no need for monotonicity.

Encode the word by the stepped vertex, the preceding crossing bits,
all bits at the vertex, and the two indices within those small
fibers. The new crossing string is determined because only wires
at that vertex can enter or leave. The indices recover the exterior
before and after the vertex, and the vertex record supplies its own
exterior bits. Consequently
$$
       2^{n-2-k}\le v\,2^{w+3}K^2,\qquad
       w\ge n-3k-5-\log v.                                      \tag{1}
$$
The proof would fail for signed networks because a compatible
product might cancel. Assigning an arbitrary distribution to a
subset of legal traces also loses the required local joining rule.

### 1.4 Fourth test, charge the cubic core only

It suffices to analyze $v=O(n)$, since $v>10n$ already suffices
for the claimed volume. Strip trees to the 2-core and suppress
maximal degree-two paths there. A tree alone has cutwidth $O(\log v)$
by recursively ordering the branches of a centroid and then the
centroid. At most three extra edges are present per recursion level.
A cycle with trees attached has the same order bound by a cyclic
sweep. These cases contradict (1). Otherwise a connected cubic
multigraph remains, on exactly $b=v-m$ vertices. Indeed $e-v$
is unchanged by leaf stripping and suppression, and twice this
quantity is both $v-m$ and $b$. Loops and multiplicities count
toward degree.

Given an ordering of the underlying simple graph with at most $u$
prefix vertices adjacent to the suffix at any gap, delay each
prefix vertex with at least two edges into the suffix, counting
multiplicities. The kept sets increase. A kept vertex has at most
one edge into the old suffix. A delayed vertex has at most one edge
to the kept set. Charge the former crossings to their kept ends
and the latter to their delayed ends. The total is at most $u$.
At each step at most the newly processed vertex and three neighbors
enter. Inserting them one by one raises width by at most 12.
Equivalently a path decomposition of width $u$ suffices, by ordering
vertices by first bag. Every prefix vertex with a later neighbor
is present in the bag where the next vertex starts, by interval
connectedness and edge coverage.

Expand each subdivided edge immediately after its earlier endpoint,
going toward the other end. Sweep a loop at its endpoint. This adds
a bounded number of crossings since each chain replaces at most one
pending edge and there are only three incidences at the endpoint.
Process each attached tree locally by the centroid ordering above,
paying $O(\log v)$ additional edges in total at any one time.

For a self-contained layout estimate, partition a spanning tree
of the cubic graph bottom up into connected chunks of sizes between
$\lfloor\sqrt b\rfloor$ and $3\lfloor\sqrt b\rfloor+1$, except
possibly the last. Cut off a rooted subtree when its unassigned
size first reaches the threshold. At most $b/2+O(\sqrt b)$ edges
are between chunks by counting tree edges inside chunks. Give
chunks independent uniform priorities. At any threshold the expected
number crossing is at most half the interchunk edges. Variance is
$O(b^{3/2})$ since edges on disjoint chunks are independent and each
chunk meets $O(\sqrt b)$ edges. At a grid of $\lceil b^{1/10}\rceil$
equal intervals all grid-point deviations are at most $b^{9/10}$
with probability tending to one, by Chebyshev and a union bound.
The total degrees of chunks in each interval have the same variance
bound by independence, and mean $O(b^{9/10})$. Thus every
intermediate cut costs $b/4+o(b)$ including the current chunk.
This proves $v\ge5n-o(n)$ and volume at least **$13n-o(n)$**.

For the stronger bound apply
[Gaspers, Theorem 1.1(a)](https://serggasp.github.io/pathwidth-site/papers/sparse-pathwidth/sparse-pathwidth.pdf#page=3)
to the simple graph on the $b$ core vertices. It gives
$u\le c_3 b+o(b)$, $c_3=3\arccos(5/6)/(4\pi)$.
The preceding transfer handles all the parallel edges and trees.
Combining with (1) gives $b\ge n/c_3-o(n)$. Therefore
$$
 v_U(f_n)\ge v_+(f_n)\ge (5v+m)/2
      =3m+5b/2\ge (3+5/(2c_3))n-o(n).                            \tag{2}
$$
With just the older $1/6$ pathwidth estimate discussed in the
same source the coefficient would be 18. The probe bounds $c_3$
between $0.139822$ and $0.139823$ via the alternating series for
cosine and Machin's identity for $\pi$. The latter follows by the
tangent addition law applied to $4\arctan(1/5)-\arctan(1/239)$.

### 1.5 Conversion and saturation

For a pruned deterministic $B_2$ circuit with $s\ge2$ essential
binary gates and $r$ used input bits, use the gate relations with
complements incorporated and a binary accepting test at the last
gate. There are $2s-(s-1)-r=s+1-r$ trivalent copies. Before
absorbing the final binary table there are $2s+1-r$ vertices and
$3s+1-2r$ internal edges. Absorption saves at least two units of
volume. Thresholding any positive integer entries back to one
retains the unique accepting assignment on each YES. Each unused
input needs only a unary one. Hence
$$
        v_U(f)\le5s-2r+2(n-r)=5s-2n+4(n-r).                       \tag{3}
$$
With all inputs used the construction has coefficients $(5,-2)$.
At one gate use the unabsorbed count, two more. Constants and
literals cost at most $2n$ for $n\ge1$. A parity tree gives
$3n-5$ for $n\ge3$, tight by connectedness. These are compilation
counts with no optimality assertion over other translations.

The extractor cannot ignore $k$ or more coordinates since that
would give a large product of ones, using its density and $n>2k+2$.
More precisely, for $h\ge k$ unused bits partition off just $k$ of
them. The other factor has size at least $2^{n-2-k}$. So (2) gives
$B_2(f_n)\ge(1+1/(2c_3))n-o(n)$, over $4.575n$ eventually.
The volume thresholds corresponding to gate coefficients
$3,3.1,4,5$ are respectively $13,13.5,18,23$, with $o(n)$ slack
for unused inputs. The $5n$ comparison is a benchmark.
No world-record claim is used here. The upper bound for this new
predicate is $5S(n)-2n+O(\log n)$ for its deterministic polynomial
circuit size $S(n)$ by (3). I have no linear upper bound for it.
The transition encoding itself cannot demand more than $n$ bits
from the log of the number of accepted words. Improving just that
count at fixed layout constant cannot get to 23 or to superlinear
volume.


## 2. Deterministic promises and a total separation

### 2.1 First round, a controllable search exponent

At length $n$ use $m=\lfloor n/3\rfloor$, $q=2^b$, $1\le b\le m$.
Pad unused bits with unconstrained dummy inputs. For a string $A$
of $m$ symbols the specified inputs are $(e_i,u,v)$ with $u\ne v$
and $A_i\in\{u,v\}$. Output $[A_i=v]$. On any two distinct strings
give their different symbols in that order at a differing position.
The common cell has opposite answers. Thus a fixed support solves
at most one such game.

For clarity the 27B signed formula with $\zeta=\exp(2\pi i/q)$ is
$$
 (1-\zeta^{\sum A_ix_i-u})\,q^{-1}
      \sum_{j=0}^{q-1}(q-1-j)\zeta^{j(v-u)} .
$$
The sum times $1-\zeta^{v-u}$ is $q$ by telescoping. Gate the first
product of unary phases with a summed bit selecting its two terms.
Use free bits for $j$, count larger $b$-bit integers by another
sum with a comparison, and apply unary phases to the bits of the
modular product. Equality copies and the gate relations implement
the Boolean parts with linear overhead. This costs $O(n+T(b))$,
where $T$ is multiplication size. For $b=O(\sqrt n)$ schoolbook
already suffices. For the larger endpoint I use the
$O(b\log b\log\log b)$ multiplication estimate of 27B §1.2.

A support of volume at most $s\ge n$ has an encoding of at most
$D=s(9+3\lceil\log(3s+n+1)\rceil)$ bits by presence, eight table
bits, and destinations of three numbered ports per possible vertex.
Slots of missing arity are indicated by absent destinations.
Take $s=\lfloor mb/(100\lceil\log(mb)\rceil)\rfloor$.
For $b/\log n\to\infty$, eventually $s\ge n$ and $D<mb/2$.
Define $A_n$ to be the first word in binary order missed by
all these supports. At small lengths failing the inequalities
use zero. This definition is deterministic and puts no advice
in the evaluator. Enumerate candidates, encodings, specified cells
and traces. The total time is $2^{O(mb)}$ and space is polynomial,
as each loop uses only a polynomial-bit index. Padding need not
be enumerated if pinned to zero in the compatibility test, which
is sufficient for the lower bound. We take that convention here.

Take $b=\lceil\log n\rceil g(n)$ with polynomial-time computable
integer $g\to\infty$ and $b\le m/(\lceil\log m\rceil
\lceil\log\log m\rceil)$. Then $v_{\mathbb C}=O(n)$ and
$v_+>\!s=\Omega(ng(n))$. In particular $g=\lceil\log\log n\rceil$
costs $2^{O(n\log n\log\log n)}$ deterministic time. A fixed
$2^{O(n\log n)}$ budget in this enumeration only yields constant
$g$. The E budget is smaller still.

### 2.2 Second round, uniform selection without an exponential scan

For any candidate prefix $p$, ask
$$
 \exists A\succeq p\ \forall G\ \exists z\ \forall w\quad
                    R(n,A,G,z,w).
$$
Here $G$ is a padded support description. Invalid encodings pass
automatically. Otherwise $z$ names a specified cell, and either

* the cell is NO and $z$ also contains a supported trace, or
* the cell is YES and $w$ is not a supported trace on it.

All tests are polynomial time with unary length parameter, including
trace verification on cyclic graphs. This is exactly the existence
of a missed extension, since failing a support on YES means
**all** traces fail. Choosing a zero whenever this query permits,
else a one, constructs the same first word. Both domain recognition
and evaluation are thus in $\Delta_5^p=\mathrm P^{\Sigma_4^p}$.
At $b=\lfloor m/(\lceil\log m\rceil\lceil\log\log m\rceil)\rfloor$
this gives the full $\Omega(n/(\log^2 n\log\log n))$ ratio.
A support upper bound also holds for unit volume by selecting each
symbol bit as an OR of one-hot positions. Precompute all subset ORs
in blocks of $\lfloor\log b\rfloor$ and combine the chosen subsets,
then compare with $v$. The cost is $O(n+mb/\log b)$ by (3).
It matches the endpoint up to constants. Neither support uniqueness
nor pair conflicts make the prefix query an NP test.

### 2.3 Third round, try to remove the promise

The phase interpolation has value $1+i$ at $(A_i,u,v)=(2,0,1)$
for $q=4$. Multiplying it by a guard for the promise requires
computing a new relation. Even a different universal completion
cannot give $O(n)$ signed volume for **every** word at the endpoint.
The conflicts would yield $2^{mb}$ different total functions.
On one fixed domain 26B §4.1 gives at most $2^{O(V\log V)}$
Boolean functions of signed volume $V$. To recall why, for a fixed
graph the output cells are degree-$V$ polynomials in at most $8V$
variables. Shattering $d$ cells makes their $2^d$ squarefree
monomials independent and hence $2^d\le {8V+dV\choose 8V}$.
Thus $d=O(V\log V)$. Every larger monomial reduces to smaller
ones on the realized Boolean tables by expanding a missing pattern
indicator. These monomials span all table indicators. Bounding
their dimension again by the degree-$dV$ space and counting graphs
gives the assertion. This leaves individual total gaps possible.
A guard supplied as an extra unchecked input cannot certify which
cells are legal.

A second test is a large rectangle number on a prescribed cut.
For equality of two $m$-bit strings that number is $2^m$, but $m$
disjoint equality vertices give volume $3m$ when placement is free.
Even the stronger transition test (1) gives a linear scale on dense
functions. I therefore switched to an exhaustive local join test
for a genuinely total signed cycle.

### 2.4 Fourth round, a total five-cycle

Index the input by $\sum_{i=0}^4 2^i x_i$ with $x_0$ least significant.
Take the bit at this index in `0xB20941F6`. Put
$$
 X=\begin{pmatrix}0&1\\0&1\end{pmatrix},\quad
 Y=\begin{pmatrix}0&0\\1&0\end{pmatrix},\quad
 E_0=\begin{pmatrix}-1&0\\1&1\end{pmatrix},\quad
 E_1=\begin{pmatrix}1&0\\0&0\end{pmatrix}.
$$
Take the entrywise dot product of
$X^{x_0}Y^{x_1}X^{x_2}Y^{x_3}$ with $E_{x_4}$, using identity
at exponent zero. This is a signed five-cycle. I found it by trying
four identity-versus-small-matrix choices and solving for Boolean
closing slices. Only this displayed witness is needed.

Here is a unit realization. A mask $m$ represents $M_m(i,j)$
by bit $2i+j$. For a tuple $t=(p,q,r,s)$ put
$A_t(x,y)=M_{(p,q)_x} M_{(r,s)_y}$ by ordinary multiplication.
Let $H=A_{(1,8,9,6)}, L=A_{(1,8,5,9)}, R=A_{(6,13,4,2)}$.
Use
$$
 \sum_{u,v} H(x_0,x_1)_{uv}\,Q(16u+8v+4x_2+2x_3+x_4)
$$
where $Q(j)$ reads $(a,b,c,d,e)$ from bits $(1,4,2,3,0)$
of $j$ and returns
$$
 \sum_{i,j',k,l} L(a,b)_{ij'} R(c,d)_{kl}
          M_{(6,9)_e}(i,k) M_{(3,13)_e}(j',l).
$$
Copy $e$ once by an equality vertex. There are nine trivalent
vertices, eleven internal wires and five legs. Both displayed
contractions are checked at all 32 inputs, including exact counts.

Use the following finite facts. A fooling set consists of ones
such that each pair has at least one zero cross corner.

1. Each coordinate can be forced to either value by fixing the other
   four. Each pair versus triple has a fooling four and ordinary
   rank at least three. For any two bits and any third, at least
   one fixing of the third leaves the first pair versus remaining
   pair with Boolean rank greater than two.
2. No chain of three consecutive sites can carry three of these bits
   even with **arbitrary** outside support on its two ends and the
   remaining two inputs.
3. No two centers joined by three arms carrying $2,2,1$ sites
   realize the support.

For (1) the probe enumerates private singleton columns, four
distinct columns for the four rows, and nonzero minors. Rank at most
two for a support is exactly containment of all column masks in
$\{0,a,b,a\cup b\}$ for some $a,b$.

For (2) enumerate the Boolean products $A_t$ for $16^4$ tuples.
There are 8,776 different four-tuples of matrices $h_{xy}$, or
2,344 modulo independently swapping each end bit. Write $D_h(m)$
for the mask on the four inputs $xy$ marked where $h_{xy}$ meets
$m$. Keep $h$ only if every requested column is in this image.
Attach the third site at the first end with slices $U,V$. For each
of the four outside settings some $m$ must give the two required
columns $D_h(Um),D_h(Vm)$ by Boolean multiplication. Enumerating
all $16^2$ slice choices gives zero hits over the 60 orders with
the outside pair sorted.

For (3) choose the singleton, the partner of the least remaining
input and the relative orientation of the second pair. Swapping
centers fixes the first orientation. The column filters leave a
total of 344 pairs $h,k$ over 30 layouts. For each singleton setting
enumerate all central masks on $(i,k')\mid(j,l)$, where $i,j$
and $k',l$ are the ends of the two arms. A position contributes
the cells where both indicated arm entries occur. Retain exactly
unions giving the required slice, allowing positions contributing
nothing. Both central masks must be unions of the same four
rectangles $A_p\times B_q$ with $p,q$ bits. These are the two
centers' generator sets selected by the singleton. Enumerate two
subsets on each side and all unions, allowing empty generators.
Duplicate generators can be replaced by one and an unused option.
No compatible pair occurs. This is the support method of 26B §3,
applied to a different, fully specified target.

By (1) the graph must be connected and no two inputs can share a
vertex, even over $\mathbb C$. After reduction there are five
sites and an even number $r$ of centers. Volume is $15+5r/2$.
For $r=0$ a positive cycle contradicts (2). For $r=2$ a returning
arm is impossible since it would put exactly two sites behind a single
wire, by simplicity and (2). Thus the only
option is (3). This proves the claimed exact $15$ and $25$.
In particular the explicit unit realization prevents this witness
from reaching ratio two.

### 2.5 Fifth round, arbitrary joint realizations of powers

Color the $5t$ exterior bits by copy. Every copy stays together by
pinning the others to ones and using (1) of §2.4. Separate sites
are needed even across copies by the product of two private
identities from the singleton tests. With $b$ centers the volume is $15t+5b/2$, so the
signed minimum is $15t$. For support, a mixed triple chain is
excluded by the product fooling sets of sizes $4,2$ or $2,2,2$
against capacity four. Pure triples are excluded by §2.4(2).
There are no returning arms by the same single-wire argument.
Suppress the sites to obtain a cubic multigraph with arms of
length zero, one or two.

At a center look outward at four sites on prefixes of lengths
$2,1,1$ or $2,2,0$. This has three boundary wires. All four
must have the same color. Here are the details.

* Multiplicities $2+2$, $2+1+1$ or four singletons require at
  least 16 rectangles. For $3+1$ write $x$ for the foreign bit.
  Pin the uninvolved copies to accepting values and use the
  other bits of the foreign copy to force $x=0$ or $x=1$ as desired.
* If $x$ is a tip, write its site $M_x(c,w)$ from inside to
  outside. A slice with a zero column is a rectangle. Force that
  value, cut the rectangle into unary factors, and suppress the
  incident bivalent vertex. The three remaining sites become a
  chain with arbitrary outside, forbidden by §2.4(2). If neither
  slice has a zero column, force zero. At fixed other two boundary
  bits and fixed other inputs of the majority copy with some
  feasible outside $w$, at most one $c$ is possible inside over
  all three-bit words. Otherwise $M_1$ would allow a forbidden
  one. Therefore forget $c$ inside, and outside retain a flag
  that some inside word succeeds there at zero. This preserves
  every answer since all possible inside words there use the
  same $c$. Suppression gives the same forbidden chain. This is
  the foreign-tip argument of [24B §1](../seam_24b_unrestricted_nonneg_volume_amplification_and_sat/SEAM_REPORT.md).
* Otherwise the double arm is $x,y$ from the center out with
  $y$ in the majority copy. Its support to center bit $s$ and
  outer bit $z$ is a permutation. Private settings for each pair
  $x,y$ require four private columns, exhausting the four.
  Among the 24 permutations the 12 in the arm catalog all have
  $s=x$ or $s=x\oplus y$ up to complementation. For fixed $y$,
  changing $x$ toggles $s$.
  Write $i,j$ for the other two boundary bits. The local table
  before the double arm is $G_s(c,d,i,j)$ for the other two
  majority inputs $c,d$. Across $x,y,c,d$ versus the outside,
  the two forced $x$ settings each need four rectangles by the
  triple cut. Thus all eight boundary strings are used and each
  determines $x$ uniquely. For every $i,j$ only one $s$ can
  occur in $G$ over all $c,d$. Indeed for a fixed $z$, if both
  $s$ occur and they yield different $x$ we have a contradiction.
  For every one of the 12 permutations there exists such a $z$,
  as checked by enumerating the inverse tables. Hence for each fixed $y$ the four labels $i,j$ split
  into two classes according to the resulting $x$. Choose the
  smaller class and pins forcing that $x$. At most two labels
  remain, with $z$ determined by $x,y$. This realizes the
  $c,d$ versus outside pair cut with two rectangles. Doing this
  for each value of $y$ contradicts §2.4(1).

A center of load at least five (sum of the three arm lengths)
would have prefixes $2,2,1$. The overlapping fours have one color.
Close those five sites and the center by an arbitrary ternary
outside after pinning the other copies. This gives at most seven
vertices, impossible by §2.4. Thus all loads are at most four.
Two load-four centers of the same color would share at least three
sites, hence at least two entire arms. Their union contains four
or five sites with at most two boundary wires. Pin the other
copies. Closing by one table on these wires and the possibly
missing bit gives at most seven vertices in the four-site case.
In the five-site case a bivalent closure can be absorbed, again
giving at most seven vertices. This contradicts the same support
lower bound. There are therefore at most $t$ centers of load four.
Since every site counts at both ends,
$$
       10t\le 3b+t,\qquad
       v_+\ge15t+5\lceil3t/2\rceil,\qquad v_U\le25t.
$$
The ceiling uses even $b$. This improves the total constant on
powers but supplies no multiplication of ratios.


## 3. Hidden addresses at every polynomial-hierarchy level

### 3.1 Statement and the two quantifiers

**Proposed theorem.** There is one oracle $O$ such that
$\mathrm{NP}^O=\mathrm{UP}^O$ and for each $d\ge1$ some
$L_d\in\Sigma_d^{p,O}$ is outside
$\Pi_d^{p,O}/\mathrm{poly}$. All polynomial query exponents are
allowed. In particular the relativized polynomial hierarchy is
infinite.

I use the oracle coding and the target projection of 26B §6 and
the address bands of 27B §5. The new steps are in §§3.3–3.6 here.
There are two distinct requirements.

* For **each fixed final free world**, most choices of raw addresses
  make a bounded search correct there simultaneously for all needed
  tests, including every universal string and advice string.
* For **each fixed address array**, most first projections turn the
  bounded searches into small decision trees on **all completions**.
  A tree computes the bounded search, including a default result
  after a timeout. It need not agree with the actual oracle on every
  completion.

The final free world is drawn independently of the raw code addresses.
The two exceptional probabilities can therefore be added.
Requiring a single exact list for all worlds in the first assertion
would lose this argument.

### 3.2 Setting up one stage

Free strings have form $0\,1^d0\,x z_1\cdots z_d$, $d\ge2$,
all $d+1$ fields of the same positive length $n$. The language on
$x$ evaluates the alternating complete tree, root OR, with one
field $z_i$ for each level and that free bit at the leaf.
Take the empty input false. Write $M=2^n$ and
$L=d+2+(d+1)n$. The block has $M$ separate trees, each of fan-in
$M$. Their inputs may interact in any competing computation.

For a tag-one query use an $\ell$-bit existential oracle circuit
description and an $\ell^2$-bit address, $\ell\ge1$ determined by
total length. Give every row a raw address. Its only possible one
is at this address exactly when the described circuit has an
accepting guess. Invalid queries give zero. Use padded explicit
encodings with the number of guesses in bits, gates, individual
query lengths and sum of query costs all bounded by $\ell$,
charging at least one per query. Activities are well founded by
length. Every NP oracle computation on a fixed input has a
polynomial-time uniform unrolling into such a circuit. Record the
configurations and nondeterministic choices, try each possible
query length by separate gates at each step and select the actual
one. The required polynomial padding is harmless. Guessing the
unique address and testing its mark decides circuit existence
unambiguously. This proves $\mathrm{NP}^O=\mathrm{UP}^O$ for every
choice of the free data and addresses.

Enumerate levels $d\ge2$, clocked $\Pi_d$ predicates and polynomial advice
bounds, repeating as desired. At a stage choose a large fresh $n$
with $L$ above all previously frozen lengths. Let $s=n^c$, $c\ge2$,
bound all local resources including total matrix query cost on all
histories, advice bits and each quantified length. The exponent
depends on the stage. Fix the other free data and all still needed
short raw addresses ($\ell<L$) through length $s$. Short activity
cannot depend on this block or the longer rows. Sample all remaining
raw addresses through length $s$ uniformly and independently.

For $i\ge0$ use the bands
$$
                  L^{2^i}\le\ell<L^{2^{i+1}}.
$$
A band circuit queries only lower bands, short data and free cells.
Only constantly many bands occur for fixed $c,d$. The final block
distribution in §3.6 is independent of the address draw.

For $d\ge2$ fix the advice, input and outer $d-1$ quantified strings.
Represent the last existential as an **ordered list of terms**, by
listing guesses and complete accepting transcripts in a fixed order.
Each term is a conjunction of concrete query answers. For a last
universal use the rejecting transcripts and complement existence.
Query contents on adaptive paths are part of the transcript.
Discard contradictory terms requiring both values of the same
literal query. Use the same ordering convention for the witness
lists of the code rows. The search returns the index of the first
true term, or failure. Returning the index is important because
another search can call it. The level-one consequence is obtained separately in §3.8.

### 3.3 First round, why a greedy search needs to remember successes

On a sparse family with at most $B$ empty rows, one per input, the
count $j\le B$ gives the familiar counterexample. At input $x$
forbid every $j$-tuple of deletions on other inputs by one clause
per tuple. This computes the answer throughout that layer, with
constant false at zero. Merely increasing $B$ polynomially permits
a larger width budget. We will leave exponentially many independent
root choices and compare to width much smaller than their number.

To handle an entire band, one first idea is to demand proofs for
positive matches and temporarily allow all negative answers.
A selected term might use a negative at a real mark. Block it by
remembering its row. **Remembering only the erroneous negative
is insufficient for chronological erasure.** Suppose rows $A,B$
are active at $a,b$ and the terms in order are
$$
 (\neg A(a)\land B(b)),\quad \neg B(b),\quad \top .
$$
The first two would be successive errors. Erasing both addresses
makes the first positive unavailable so the first selection changes.
The correction below also remembers every positive match of that
first term. In this example there is then just one error.

### 3.4 Second round, ordered correction and a pointwise tail

Consider a fixed ordered test $T$ with queries up to band $i$.
First analyze the ideal procedure using exact lower-band calls.
Hold fixed the free world, the lower data and the **syntax** of $T$
independently of band $i$ addresses. The activities of band $i$
are already determined. Maintain a set $H$ of known active names
in this band, initially empty.

1. Form a lower test $T_H$ as follows. Keep lower literals. For every
   positive band-$i$ literal require an address match and append
   a guessed accepting term of the named row. For a negative
   band-$i$ literal forbid a match if its name is in $H$ and
   otherwise ignore it. Order expansions by original term first
   and then by the appended choices, with a fixed order before
   filtering. Again discard contradictory lower terms. Keep the
   original term index as a label.
2. Ask for the first true expanded term using the lower oracle.
   If none exists return failure. Otherwise let $P$ be its
   original term. Compute activity by lower tests for all
   band-$i$ names in $P$ queried at their raw addresses.
3. If no negative in $P$ hits an active match, return its index.
   Otherwise add **all active matched names in $P$**, including
   the positives, to $H$ and repeat.

All truly feasible terms always have expansions. An expanded term
passing the negative check is truly feasible. Thus the first
returned index is exact. A failed iteration adds a fresh active
name, so the finite ideal process terminates. Nesting in lower
bands implements the exact calls. Along one expanded term there
are at most $w=2s$ literals. For example, replacing a query of
cost $1+\ell+\ell^2$ by a proof costs at most $\ell$ in child
queries. The sum decreases even before using the factor-two
reserve. The separate activity tests also begin within budget.

**Erasure lemma.** For any such fixed $T$ and any $r\ge1$,
$$
 \Pr[\text{at least }r\text{ failed iterations}]
 \ \le\ \left(w\sum_{\ell=L}^{s}2^{\ell-\ell^2}\right)^r
 \ \le\ 2^{-rL^2/2}                                               \tag{4}
$$
for sufficiently large $n$ at the fixed stage.

In each of the first $r$ failed iterations choose the first offending
negative literal. Its name $a_j$ is new. Record the ordered names
and the literal positions in the **original** terms. Erase their
raw addresses. The decoder has the other addresses and everything
fixed above. With still missing addresses it disallows positive
matches on those names. It can treat them as off-address when
checking known active names. At the start of step $j$ it knows
exactly the original $H$ through step $j-1$.

In fact the selected expansion at step $j$ survives. None of its
positive band-$i$ literals uses $a_j$ by consistency. None uses
any later $a_l$ because then $a_l$ would have entered $H$ now,
preventing that later error. All lower proofs are independent
of this band's addresses. Missing names are outside current $H$,
so erasure **only removes** eligible expansions at this step.
Thus the first true expansion is unchanged. The recorded position
in its original term recovers the queried address of $a_j$.
Reinsert it. All other active matches of the original term are
now visible, since any later erased active match, of either sign,
would also have been remembered now. The decoder restores the
entire update. This proves the induction even if one term made
several wrong negative queries.

For fixed distinct ordered names condition on their complement.
At most $w^r$ fillings admit the recovery, out of
$2^{\sum_j\ell_j^2}$. Sum over the at most $2^\ell$ names per
length, overcounting by allowing repeats in the numerical sum.
This yields (4). The argument would not work with a hidden lookup
of a higher activity while replaying the band.

### 3.5 Third round, freeze a total bounded algorithm

The test produced by a higher search can depend on the current
band through its history. Here is precise bookkeeping to remove
that dependence. Start with the whole list of top calls for every
advice, input and outer quantified string. There are at most
$2^{p_0}$ for a polynomial $p_0$, for example $p_0=(d+5)s$
at large lengths. Descriptions of the expanded lists can be huge.
Only the number of **lists** enters this bound.

Go from high to low. At a band whose candidate tests number at most
$2^p$, truncate each after $r=p+1$ failed iterations. Return a fixed
default on timeout. Include among the candidate tests one band lower

* every $T_H$ for every current test and **every** set $H$ of at
  most $wr$ band names, and
* every activity test of an individual row in the band.

Given addresses strictly above a band, its candidate syntax is
fixed. To produce the next syntax one needs only these addresses
and those of the present band. There is no filter by actual
lower activities or by the free world. Transcripts can keep all
free literals syntactically. Encoding each name in at most $s+2$
bits with a length delimiter or an index in the list of binary
strings, the next log count is at most
$p+(wr+2)(s+2)+3$. In particular all cutoffs are polynomial,
since there are constantly many bands. No candidate is selected
by conditioning on previous success.

For each fixed final free world, condition separately at each band
on the higher addresses for the candidate lists and the lower
addresses for the ideal tests. The current addresses are still
independent. Equation (4) and a union over $2^p$ alternatives give
a failure bound $2^{p-rL^2/2}$. Sum the bounds over bands.
Except on this vanishing event the bounded algorithm returns the
correct first term for every top call in this world. Prove it
from low to high, since every actual lower call is included even
for adaptive histories.

Define the algorithm on *all* completions without consulting the
ideal answer. Use the bounded lower outputs literally, a fixed
default failure on any overrun or ill-formed response, and bound
the number of iterations by the cutoff even if the history is
inconsistent. In each iteration there is one lower search and
at most $w$ activity calls. Thus a polynomial $P$ bounds both the
number of bottom ordered searches along any run and all log
candidate counts. No time bound on listing or decoding terms is
needed for the decision-tree argument. Even a deterministic starting transcript can gain existential
choices in a positive proof expansion. This explains why the
switching argument uses at least one projection.

### 3.6 Fourth round, switch the ordered search and then switch again

Suppose $d\ge2$. Use $d-1$ projections from the bottom target
gates upward. At each projection a row is the currently available
children of one bottom gate. Special means one at an OR and zero
at an AND. Choose a uniform address in the row and a live flag
of probability $p=2^{-\lfloor n/3\rfloor}$ independently per row.
A fixed row has just that special child. A live row permits the
same singleton or none. All other children are ordinary. The fixed
gate value is neutral for its parent. The live gate values become
the new variables, with possible literal complements. Every next
parent has $M$ child gates before flags. Except with probability
$o(1)$ there are at least $K=\lfloor pM/2\rfloor$ live rows at
each parent, since the lower-tail bound from the expectation of
$2^{-Z}$ is $2^{pM/2}(1-p/2)^M$ per parent for the live count $Z$.
Union over at most $d M^{d+1}$ parents. Complete arbitrarily on a
count failure. After the projections, for each root choose a uniform
available child and an independent fair bit. Set just that child
to the bit, all others to zero. The resulting full free world is
independent of the raw addresses.

Here is the ordered switching estimate, including the output label.
For any fixed ordered DNF of width $a$ with $a+1\le K$ the probability
that the canonical decision tree returning the **first true term**
or failure has depth at least $t$ is at most
$$
       \sum_{j=t}^{t+a-1}\left(\frac{4a(a+1)p}{1-p}\right)^j.       \tag{5}
$$
Condition on a uniform $(a+1)$-subset in each row, choosing the
address uniformly within it, also for fixed rows. Regard any
unanswered live row as allowing every singleton in the subset or
empty. Take the first possible term. If none exists return failure.
If it touches no unanswered live row, return its label. Otherwise
query all its unanswered live rows in order of first occurrence as
one batch. Use their actual singleton or empty setting. Continue
even if some other term is already known true. Earlier impossible
terms never revive. This proves the ordered output guarantee.

Choose a deterministic long path and finish the batch first reaching
$t$. Change the $j$ queried rows into fixed singletons satisfying
their chosen terms locally. This is possible since at most $a$
negative literals can exclude addresses in any term. Record per
row a literal position, old subset index, answer bit and batch-end
bit. With preceding batches temporarily restored to path answers,
the decoder finds the same first possible term. Earlier impossible
terms stay impossible and later changes cannot touch the unanswered
rows of this term outside the batch. The positions recover the
whole batch. Record bits restore the original restriction as well
as path answers. This injection costs at most $(4a(a+1))^j$ records
and a probability ratio $(p/(1-p))^j$, proving (5).

Fix the raw addresses alone, leaving the projection law intact.
All bottom ordered tests for all possible histories are now fixed
width-$w$ DNFs in free literals. Use (5) with
$t=2^{\lfloor n/100\rfloor}$ and union over at most $2^P$ lists.
With probability $1-o(1)$ all have depth at most $t$.
Composing their label trees along the bounded algorithm gives
depth at most $Pt$ for each innermost quantified predicate **of
the simulation**. The algorithm only uses these outputs and fixed
data. These trees are fixed by the first projection and addresses.
Later projections need no new guessed list and no correctness
event has been imposed on the projection distribution.

For each remaining innermost quantifier except the outermost,
write the OR of accepting paths as a DNF or the AND excluding
rejecting paths as a CNF. Apply (5) to it or its negation in
the next projection. Use the common width bound
$W=2^{\lfloor n/20\rfloor}\ge Pt,w$ eventually. The base in
(5) is $2^{-\Omega(n)}$. At each step the number of formulas is
at most exponential in a polynomial by counting inputs, prefixes
and advice, regardless of term count. Conditioning just on past
projections fixes the formulas before the next random choices.
A deterministic fallback tree can be used for failed past steps
and their probabilities counted separately. After $d-1$ rounds
the remaining outer universal yields a CNF of width at most $W$
per input and advice, fixed before the root choices. This also
covers $d=2$ with no later switch.

### 3.7 Dense cross-input adversary

For completeness here is the batch argument from 26B §6.5 in this
setting. For each fixed advice consider the entire family of $M$
CNFs. A clause may involve other inputs. With probability at least
$1-2^{M/3}(3/4)^M$ at least $M/3$ root answers are zero.
On simultaneous success with this many zeros, pick a violated
clause per zero. Now sample a uniform independent set of
$b=2^{\lfloor n/4\rfloor}$ inputs. The expected number of sampled
zeros whose chosen clause touches no other sampled input is at least
$$
       (b/3)\big(1-W(b-1)/(M-1)\big)\ \ge\ b/4.
$$
Since the count is at most $b$, with probability at least $1/8$
there are at least $b/8$ such protected zeros. It suffices to
bound this latter success event for a fixed batch and multiply
by eight.

Fix everything outside the batch. Keep discovered ones and
tentatively set all other batch cells to zero. Among remaining
batch outputs take a deterministic first violated clause. Probe
its literals until discovering a new one, then restart. If none
is discovered the clause is truly violated. Certify its output
zero and remove that output, still keeping its cells available.
Stop when no violation remains. Each step discovers a one or
removes an output, hence at most $Q=2bW$ probes suffice. Every
protected zero is certified since its violated clause stays
false until removal.

An undiscovered row, even conditional on coin one, has uniform
address among untested cells. Each new discovery has conditional
probability at most $1/(K-Q)\le2/K$. By conditioning at specified
probe times the probability of at least $b/32$ discoveries is
at most $\binom Q{b/32}(2/K)^{b/32}=\exp(-\Omega(b))$.
With fewer discoveries and at least $b/8$ certified outputs,
at least $3b/32$ certified coordinates have no discovered one.
A deterministic transcript constrains just its probed answers.
Thus the residual row laws factor. After $a\le Q$ distinct zero
probes in a row of length $m\ge K$ the conditional probability of
a zero coin is $1/(2-a/m)\le2/3$. Success forces all those
certified coins to be zero, costing at most $(2/3)^{3b/32}$.
This estimate conditions on transcripts, never on protection
or success. Union over at most $2^{s+1}$ advice strings still
gives $o(1)$.

The CNF comparison holds for the simulated predicate irrespective
of timeouts. Independently the probability that any top call is
wrong at the actual final world is $o(1)$ by (4) and §3.5 averaged
over that world. Thus some realization simultaneously defeats all
advice for the actual machine. This is where the distinction in
§3.1 avoids paying for a list covering exponentially many worlds.

### 3.8 Level one and completion

There is no need to approximate a $\Pi_1$ computation by a CNF
on the free block. In any oracle, if $\mathrm{NP}^O$ were contained
in $\mathrm{coNP}^O/\mathrm{poly}$ then complementing would give
$\mathrm{coNP}^O\subseteq\mathrm{NP}^O/\mathrm{poly}$. In a
$\Sigma_2$ predicate, guess the outer witness and run the advised
NP algorithm for the remaining coNP test, supplying the concatenated
advice for all pair lengths up to the polynomial bound. This puts
$\Sigma_2^{p,O}$ in $\mathrm{NP}^O/\mathrm{poly}$, hence in
$\Pi_2^{p,O}/\mathrm{poly}$ by a dummy universal. The established
level-two separation rules this out. To specify a single level-one
language one can take the padded existential oracle circuit value
problem, complete by the unrolling in §3.2. If this problem had
such advice then all of NP would by the same length bundling.
Use this as $L_1$ in the theorem. The alternating free-tree
description is needed only for $d\ge2$.

After each successful stage for $d\ge2$ freeze all free bits and
raw addresses through $s$. Future choices cannot affect queries
through that length by well-foundedness. Continue at larger fresh
lengths through the enumeration. Giving unassigned strings default
values completes one oracle. There was no fixed bound on $c$ across
stages. Equality of the two uniform classes holds by the original
code rule, and a collapse of PH to any finite level would contradict
the opposite-class separations there or at a higher level.

## 4. Reproduction and scope

Run at the repository root.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -W error -B rhofloor/sketches/blueprints/seam_28b_derand_nonneg_ratio_past_8n_and_ph_oracle/probe_seam28b.py)
~~~

The standalone probe uses integers and exact fractions. Modular
inverses use three-argument `pow`. Pseudorandom controls have
fixed seeds and use integer draws. Resource checks require the
specified invocation.

| Check | Extent |
|---|---|
| Distance and layouts | Vandermonde lengths 8 and 16 with every word and every cut. Equality-tree counterexample sizes 4 through 16. Cyclic trace joins with seed 2801, including 758 instances passing the rectangle hypothesis. All 47 labeled cubic multigraphs on four vertices, 1,128 orders, and two explicit expanded layouts under every order of their cores. |
| Pair queries | 10,668 ordered candidate tests in the exact cyclotomic quotient and all 32,640 incompatible pairs of four-symbol words of length four. Tiny prefix and support searches, 24 recursive products and 12 ring controls with seed 2810. |
| Total table | All 32 contractions over both witnesses. Ten fooling fours, nine pair ranks four and one rank three, all conditional pair tests, all 60 triple orders and 344 filtered theta pairs. The 12 mixed-arm permutations are checked also against all nonempty choices of possible inner bits per boundary label. |
| Search | 8,702 ideal calls including nested searches with seed 2803. Recovery counts for one through five successive errors are 1,000, 216, 98, 51 and 33. The forced one-failure cutoff changes 340 labels on the nested sample. The four-failure cutoff is exact there since each band has only three names. |
| Switching and advice | Seed 2813 checks 55,296 completions, with 3,450, 2,562 and 588 inverse records of lengths one to three. Seed 2823 checks 4,170 successful world and batch pairs with 3,771 foreign literals tested. Sparse count clauses are checked on all indicated layers and a clipped-count failure. |
| Three levels | Seed 2830 crosses two-input, three-level examples with every four-row binary address array and all 256 first-projection assignments. The 524,288 ordered calls agree with literal evaluation at cutoff three. On a subsample, cutoff one changes 1,345 labels. The second projection, quantifier combination, final clause conversion and target polarities are checked separately. |

The finite exclusions in §2.4 depend on exhaustive enumeration.
The graph asymptotics, extractor construction, infinite-family search
bounds and oracle probability estimates have different evidentiary
status. Their justifications are the cited results and arguments
above. No finite sampling conclusion is extrapolated to all
machines. In particular the oracle argument relies on chronological
erasure with all positive matches retained and on pointwise
correctness. The simulation may err elsewhere on the projected cube.

Remaining objectives include an E or lower uniformity bound for
the deterministic growing promise gap, an unrestricted total ratio
above two or tending to infinity, and an explicit superlinear
positive-volume lower bound in P. The results here do not decide
P versus NP.
