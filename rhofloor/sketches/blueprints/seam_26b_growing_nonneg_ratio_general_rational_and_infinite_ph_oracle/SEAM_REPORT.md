# Seam 26B · Ratio three, a rational field gap and hidden addresses

## Decisions

| Attack | Verdict | Result |
|---|---|---|
| 1a. Unrestricted ratio | **ESCALATE** | The five-bit promise of §3 has $v_{\mathbb C}=10$ and $v_+=30$. This reaches **3**. Growth without bound remains open. |
| 1b. Explicit superlinear volume | **KILL** two approaches, **MUTATE** the target | §4 bounds the number of short complex Boolean tables even with arbitrary constants. It also explains why separate cuts plus a common independence law cannot force superlinear volume. No explicit superlinear family is obtained. |
| 2a. Uncontrolled spans | **ESCALATE** for polynomial prefixes, **MUTATE** in general | §5 gives unit volume polynomial in the source volume and the number of leading paths needed to account for nearly all mass. This includes every polynomial-ambiguity real source regardless of height or span. General polynomial class equality remains open. |
| 2b. Finite scalar minima | **ESCALATE** | §2 gives real $12t$ versus rational $17t$ for arbitrary joint realizations of a four-bit promise to the $t$th power. Rational beats unit on a different four-bit promise and on a **total five-bit** table in §3. |
| 3. Higher alternations | **MUTATE** | §6 gives one $\mathrm{NP}=\mathrm{UP}$ oracle, full separation at level one and an all-level query-length tradeoff with advice. The proof quantifies the lost levels and gives a counterexample to the shared inactive-list extension. Infinite PH remains open here. |

All searches and certificates use the [standalone probe](probe_seam26b.py).
The starting points are [25B](../seam_25b_unrestricted_nonneg_volume_5cycle_lift_and_sat_ph/SEAM_REPORT.md)
and [24B](../seam_24b_unrestricted_nonneg_volume_amplification_and_sat/SEAM_REPORT.md)
at base `cd5f345`. No priority claim.

## 1. Common rules and finite proof machinery

A wire carries one bit. Each exterior leg is charged once and ends on one table.
Charge one per vertex of arity at most three and one per internal wire too.
Sum the product over all internal assignments. Write $v_{\mathbb C},v_+,v_Q,v_U$
for the minima over arbitrary topologies with complex, nonnegative real,
nonnegative rational and zero-one entries, respectively. Output is exactly zero
or one at every specified cell. There is **no** requirement at holes. A product
promise specifies the product on the Cartesian domain only. Throughout, mask bit
$i$ refers to cell $i$, with zero-based indices. All logarithms are binary.

### 1.1 Reductions

A cut of $k$ wires gives at most $2^k$ products by summing over boundary
values. For nonnegative entries each product has rectangular support avoiding
all specified zeros. A fooling set of prescribed ones with a prescribed zero
at one or both cross corners of each pair therefore gives a lower bound
on the number of products. Two such ones also exclude a single complex product.
For a fully specified fooling submatrix we additionally require that **both**
cross corners be specified. The probe checks these conditions exhaustively
over subsets of the ones. A connected $n$-leg graph with $v$ vertices has
at least $v-1$ internal edges and $3v\ge 2(v-1)+n$, giving volume at least
$3n-5$.

In a nonzero realization absorb scalar components, trace loops, contract
parallel edges together, and absorb any vertex of arity at most two into
a neighbor. The resulting arities are at most three. At unit entries the
operations may produce nonnegative integers. Threshold every positive
entry back to one after reduction. This preserves support and can only
decrease integer counts, so all required ones remain ones. We use this
also for pinned unit networks. For the original connected targets below and the joint products of §2,
every component carrying inputs has at least four exterior legs. When no two legs can share a vertex
the reduced graph has $n$ sites (one exterior bit each) and an even number
$r$ of other vertices called centers. Its volume is $3n+5r/2$ by degree sum.

### 1.2 Two-site arms and four-cycles

All support operations here are Boolean. A mask for a two-by-two matrix
uses bit $2i+j$. Generate $H$ by multiplying every pair of site tables
with slices $U_0,U_1$ and $V_0,V_1$ over the sixteen masks. Record the
four masks $h_{xy}=U_x V_y$ in lexicographic order. These give 8,776
distinct tuples. To index actual paths, use a 16-bit rectangle with bit
$4(2x+i)+2y+j$ for row $(x,i)$ and column $(y,j)$. The two possible
middle wire values give two rectangles. Enumerate every unordered pair
with repetition and index by its union read as an $h$. The probe verifies
equality of the two catalogs. A nonempty rectangle determines both
factors. An empty rectangle has no paths, regardless of unused entries.

Swapping either end bit independently gives 2,344 representatives $G$ of
$H$. Such swaps can pass to the neighboring tensors. Let $D_h(m)$ have bit
$2x+y$ set iff $h_{xy}$ intersects outside mask $m$. If a pair occurs along
an arm, every exterior column across it must be in this image. Enumerate
every representative passing this test and **all** preimages at every
outside setting. On a four-cycle the other half, oriented to the same two
ends, must belong to $H$. Use all orders of the exterior bits. Taking every
pair of indexed rectangle decompositions of the halves gives all path lists
up to wire relabeling. A path is recorded by the indices of its chosen
entries, disjointly numbered by vertex. Thus distinct paths are retained
even when their contributions are equal.

### 1.3 Exact tests for weights

With positive variables on supported entries, single-path cells of value
one give homogeneous equations on the logs. Reduce path incidence vectors
modulo the rational span of those singleton rows by exact elimination.
Write $X^v$ for the exponential of the resulting vector dotted with the log
variables. At every multipath one each path value lies strictly between
zero and one. A zero vector or a pair of opposite vectors anywhere among
these paths suffices for rejection. This applies also to a relaxed graph
in which an entire fragment's contracted positive entries are free
independent variables. Use no equations at holes.

For a further test, let $S$ consist of zero and the reduced vectors. For each
multipath multiset $R$ use the linear equations in positive unknowns
$$
                   \sum_{v\in R} X^{u+v}-X^u=0,\qquad u\in S-S .
$$
First try just those with $u+R\subset S$, then all of them. A nonzero
one-sign row of rational elimination refutes feasibility. The probe clears
a common positive denominator of the vector coordinates and packs the
integer vectors as digits in base $10(1+L)$, where $L$ bounds their absolute
coordinates. Shifted labels have digits of absolute value at most $3L$,
so equality of labels is exact by successive reduction modulo the base.
The keys are used only for monomial equality and addition. Elimination
uses integer cross multiplication and gcd division. Failure to refute
is never a positive certificate.

## 2. A field gap on a single-hole promise

Let $g$ be the four-bit mask `0xB716` with cell 11 unspecified.
The following minima hold **for every integer $t\ge1$**.
$$
       v_+(g^{\otimes t})=12t,\qquad
       v_Q(g^{\otimes t})=v_U(g^{\otimes t})=17t .
$$
In particular this is a topology-unrestricted gap. The local entries of
competing networks need not be tied, bounded in height, or on the same
support. The gap also distinguishes the rational and real minima at five
bits by the extension below.

### 2.1 One copy

Each singleton cut has a fully specified fooling pair and each two-two
cut a fully specified fooling triple. Thus one component is necessary,
and sharing a site would put two bits behind one wire. Through volume
16 only the four-cycle remains.

Take the two pairs of rectangles $(2457,8194)$ and $(2816,24672)$.
For left bits $x,y$ and right bits $z,w$ the cell number is
$4(2z+w)+2x+y$. Number entries of the four factors by
$8d+4b+2i+s$ for site number $d=0,1,2,3$, exterior bit $b$, corresponding
end bit $i$ and that half's middle bit $s$. On supported entries use one
except at $1,24,26$ where the value is $u=(\sqrt5-1)/2$, and 23 where
it is $u^2$. The probe contracts all sixteen cells in the basis $1,u$
using $u^2=1-u$. The hole has value $u$.

For the unit bound take three two-site arms with rectangle pairs
$(512,36873),(2560,53261),(6,40960)$. Contract
$\sum_{ijkl} L_{xy}(i,j)R_{zw}(k,l)K_{ij}(k,l)$ in the same rectangle
notation (sum the two rectangle indicators in each arm).
This gives mask `0x8B3E` at $8x+4y+2z+w$, the desired zero filling at
$8w+4z+2y+x$. There are six vertices and seven internal wires.

For the lower bound try both Boolean support fillings and all 24 orders
as in §1.2. Erase the hole's equation after generating paths. Of 416
decompositions counted with these conventions, 408 have a zero reduced
vector in a multipath one. For each of the other **eight**, the four
multipath cells have equations
$$
          A+B=A+D=C+D=E+D=1,\qquad B=CE.
$$
The certificate permutes the five distinct vector labels to match the four
unordered edges and checks that the vector for $B$ is the sum for $C,E$.
Thus $A=C=E$ and $A^2+A=1$. Each is an actual path value.
A rational solution would make $\sqrt5$ rational, impossible by the
odd valuation at five after squaring. This excludes **all** rational
cycles. It also shows why a support-only test loses the distinction.

### 2.2 Joint implementations of powers

Pin other copies to accepting strings to see that each copy lies in one
component. Different copies cannot share a site either, by multiplying
two fully specified fooling pairs. More generally the fooling numbers
here multiply on products of these submatrices because both crosses
remain specified. This already gives $12t$ over the reals.

In a rational network three consecutive sites have a two-wire boundary.
If mixed, they require at least six rectangles by a triple and a pair,
or eight by three pairs. If pure, pin all other copies to accepting
strings. The rest contracts to a rational fourth vertex on the two ends
and the last bit, contradicting §2.1. Thus there are no site-only
cycles and chains between centers have at most two sites. A returning
chain is impossible by simplicity or the one-wire cut with two sites.

Suppose a center sees at least five sites along its three incident
chains. Take prefixes of lengths $2,2,1$. If no color (copy) occurs
four times, take four sites by removing a tip, leaving every multiplicity
at most two. Indeed if a color occurs three times it has a tip since there
are only two non-tips. These four sites with the center have boundary
at most three wires, yet need at least nine rectangles by the fully
specified tests. A boundary can be subdivided by identities when two
arms have the same other endpoint.

In the remaining case remove a majority tip, exposing the foreign site
as a tip if it was internal to its arm. The prefixes now have lengths
$2,1,1$ or $2,2,0$. Remove the foreign tip provisionally. Denote the
remaining three majority sites and center by $G_c(a,i,j)$ with majority
inputs $a$, two boundary bits $i,j$ and the wire $c$ to the foreign tip.
Write its matrix as $M_y(c,w)$ and the outside as $R(i,j,w,d)$ after
pinning everything except the fourth majority bit $d$ and tip bit $y$.

If either tip slice has rank at most one, pin the foreign copy to an
accepting word using that slice. Both bit values occur by the fooling
pair. The nonzero slice factors rationally and nonnegatively by dividing
through a positive pivot. Absorb the two unary factors at the ends.
Otherwise both slices have nonempty columns. Pin the other foreign
bits to a column enforcing some $y$ against $1-y$ with a specified one
and zero. For each $i,j,d$ with a positive outside entry at some $w$,
at most one $c$ can have any positive $G_c(a,i,j)$ with $(a,d)$
promised. Indeed a positive entry of $M_{1-y}(c,w)$ rules that $c$ out.
Replace the inside by $\sum_c G_c$ and the outside by
$\sum_w M_y(c,w)R(i,j,w,d)$ at the unique eligible $c$, or zero
if no contribution is possible. This preserves **values** on the
promise, including ones, and uses only nonnegative rational entries.

Either operation leaves a chain of three sites after bivalent absorption.
With lengths $2,2,0$ or removal of a singleton, the center becomes
bivalent. With removal of the outer site of a double arm in $2,1,1$,
absorb its now bivalent neighbor into the center. Closing the chain by
the new outside table contradicts §2.1 again. Hence each center sees
at most four sites. Summing gives $4r\ge8t$ and proves the stated bounds.

For a single copy of $g$ one can increase all three minima by exactly three. Split
off any exterior leg through a new vertex that transmits its bit and
requires a new bit to equal that bit. On old promised inputs prescribe
zero on mismatch. For the lower bound simply sum out the new exterior
bit, which recovers the old promise exactly. Its vertex becomes at most
bivalent and can be absorbed, saving the exterior leg, a vertex and
an internal edge. The new bit is in
the same component by a fooling pair (the original bit takes both
values on accepting words), and all original bits must remain together
by the old cuts or by the summed network. Apply the integer reduction
of §1.1 for unit entries. This gives a connected five-bit promise with
real, rational and unit minima $15,20,20$.

### 2.3 A different gap already on trees

Prescribe mask `0xCA52` for ones and `0x3088` for zeros, at
$8a+4b+2c+d$. Use the dot product of rows
$((0,1),(0,2),(1,1),(1,0))$ indexed by $ab$ and
$((0,2),(0,4),(4,2),(4,0))/4$ indexed by $cd$.
All splits have a fooling pair. Thus $v_+=v_Q=7$.
A unit tree would give a disjoint union of at most two rectangles on a
two-two split, after thresholding integer contractions at the two sides.
The 6,976 such masks on four by four, tested on all orders, have zero
compatible completions. A cycle with two halves $U_cV_d$ and $W_aZ_b$
contracted at their ends gives `0xCA72`. Here the four matrix masks
for each half are $(1,6,5,2)$ and $(1,6,10,3)$, in first-site then
second-site order. This gives $v_U=12$.


## 3. Ratio three on five bits

At $16e+4x+y$ for $x,y\in\{0,1,2,3\}$ and $e$ a bit take
**ones** on `0x1EE7788E`, **holes** at $4,8,31$, and zeros elsewhere.
Call this promise $P$. Use $S$ for the symmetric promise on the same
cube with ones at Hamming weights two and three, zeros at one and four,
and holes at zero and five. Write $\bar S$ for its zero filling.
The unrestricted minima are

| target | $v_{\mathbb C}$ | $v_+$ | $v_Q$ | $v_U$ |
|---|---:|---:|---:|---:|
| $P$ | 10 | 30 | 30 | 30 |
| $S$ | 10 | 25 | 25 | 30 |
| $\bar S$ (total) | not needed | 25 | 25 | 30 |

Thus $P$ gives $30/10=3>5/2$ even against arbitrary nonnegative
real weights. On $S$, counting paths without weights would give the
wrong ratio. The total example separates two scalar models one bit
past the total equality in 25B. All claims in this section are
single-copy statements.

### 3.1 Contractions

Use the three-vertex signed tree $U_x C_e V_y^T$. For $P$ use
$$
 U=((1,0),(0,1),(0,1),(1,-1)),\quad
 V=((1,0),(0,1),(0,1),(-1,1)),
$$
and row-major $C_0=(0,1,-1,0), C_1=(1,1,0,1)$.
For $S$ take both lists equal to $V$ and $C_e(i,j)=a_{e+i+j}$
for $a=(-1,0,1,1,0,-1)$. Each tree gives precisely $-1$ at its holes.
For both promises all singleton and pair cuts have fooling sets of
two and three respectively. This proves the signed minima by §1.1.
For every exterior bit both values have a specified one that becomes
a specified zero on flipping just that bit. Hence the two support
slices at an exterior site must be incomparable by inclusion.

Here are explicit unit certificates at volume 30. A tuple of four
masks means a two-site arm as in §1.2, with a disjoint rectangle
decomposition, checked by the probe. Label the five exterior indices
of a table from bit 0 (least significant) through bit 4. Start with
the seven-vertex table
$$
 \sum_{i,l,m,t,u,v}
 H_{xy}(i,l)K_{zw}(m,t) A_u(i,m) B_v(l,t) D_e(u,v).
$$
The input order column below gives the bit positions for $x,y,z,w,e$.
All matrices are ordinary binary tables here.

| target | order | $H$ | $K$ | $A$ | $B$ | $D$ |
|---|---|---|---|---|---|---|
| $P$ | 14230 | 1,10,5,8 | 1,2,4,9 | 4,6 | 3,9 | 8,1 |
| $S$ | 12340 | 1,2,8,4 | 6,9,3,3 | 5,6 | 2,4 | 6,9 |

For a step with order $p$, use bits in that order as $x,y,j,l,m$,
returning $\sum_{i=0}^3 L_{xy}(i)\,T[8i+4j+2l+m]$ for previous table
$T$, with $i$ packing the two arm ends. Apply two steps.

| target | $L$ both times | orders | initial, intermediate and final masks |
|---|---|---|---|
| $P$ | 1,2,6,8 | 12034 then 01234 | 1500C85C, 3D006BC2, 1EE7788E |
| $S$ | 1,2,8,4 | 01234 twice | DE1DDEE2, 7E177EE8, 177E7EE8 |

The masks in the last column are hexadecimal. Each step adds two
vertices and three net wires. The probe checks **ordinary counts**
throughout, including both zero fillings.

For $\bar S$ there is a dyadic nine-vertex solution. The following
conventions match the later star enumeration. For three bits $x,y,z$
use a center with incident inner bits $i,j,k$ and support mask 41 at
$4i+2j+k$. The three sites have outer bits $a,b,c$ and respective pairs
of masks $(6,1),(6,1),(13,11)$ indexed by their inner bit. Each such
mask uses bit twice the outer bit plus the exterior bit. Start supported
entries at one. In the first site give entries numbered $1,4,8$ value
$1/2$, numbering by $8i+4a+x$. In the third give entry $8k+4c+z=0$
value 2. For remaining input pair packed as $q=2q_1+q_0$ the outside
five-cycle at boundary $4a+2b+c$ is
$$
 \sum_{i',j',k'} L_{b,q_0}(i',j') R_{a,q_1}(i',k') E_c(j',k')
$$
with rectangle pairs $(16,24582),(1,1632)$ and $E=(1,6)$.
Its four boundary support masks are $(2,41,41,20)$. Contracting
the actual counts with the weighted star gives $\bar S$ at every cell.

### 3.2 Why two searches exhaust the cheaper graphs

After §1.1 a candidate below 30 has $r=0,2,4$.
Three consecutive sites are impossible even for support. For each
filling and order try an arm $h\in G$ and a third site on its first
end with slices $U,V$. Against the two remaining bits allow **any**
four outside masks $m$. The two columns for the third bit must be
$D_h(Um),D_h(Vm)$ in Boolean multiplication (transpose absorbed
in the choice of site). Try all compatible $h$, all $16^2$ choices
of slices and all preimages. No solutions for either target.
This excludes the cycle. Suppressing sites gives a cubic multigraph.
A loop would need at least two sites by simplicity and then two behind
one wire, impossible. Every arm has length at most two in sites.

* If there is a length-two arm, remove it. This leaves two new boundary
  legs, the three untouched inputs and at most seven vertices. Use §3.3.
* Otherwise five arms have one site apiece. There must be four centers
  and exactly one bare edge. Use §3.4.

In particular, the second case only matters at volume 25. For $S$ it
will suffice there to exclude unit networks. At all lower costs and in
the entire proof for $P$ we exclude arbitrary nonnegative reals.

### 3.3 Removing two sites

For the tested pair, enumerate every $h\in G$ and every outside support
$q$ on five bits by the preimage rule of §1.2 for every filling.
Temporarily give the sixteen entries of the arm and the 32 outside
entries independent weights on their supports. Apply §1.3 on prescribed
cells. For $P$ just the zero-vector rejection suffices in this step.
At $S$ also reject opposite vectors. Ambiguous cases are retained.
The original bit order may be rearranged freely in the search. Once
the unordered pair is chosen, its order can be fixed by reading the
chain in that direction, and the three outside bits have a fixed
order in the index of $q$.

For every remaining $q$, no pair flattening has Boolean rank at most
two. Indeed after removing zero columns the column set would have at
most two elements, or three with one the union of the others. The
probe checks this directly. This excludes disconnected graphs too,
since a singleton split gives rank at most two on any pair including
the singleton. No two exterior legs of $q$ share a site. Thus with at
most seven vertices there is a cycle or two centers. Returning arms
are again impossible. A triple of consecutive sites of $q$ would have
an outside four-leg graph of at most four vertices. Test its possible
outside masks from the triple search against **every** four-cycle
order. A connected reduced four-leg graph this small is a cycle or
a tree, and a tree embeds by separating two legs with copies and
pinning a closing wire. A disconnected support embeds too. For a
singleton split, transmit the two neighboring inputs to the opposite
ternary predicate and pin the remaining edges while testing the
singleton. For two pairs use adjacent pairs and pin both crossing
wires. The test finds no outside cycle, ruling out the triple.

The only remaining shape for $q$ has arms of lengths $2,2,1$.
Enumerate the singleton, a pairing of the remaining bits and both
relative orientations. Interchange centers to start the first arm at
the least remaining label. For the two pairs take $h,k\in G$
independently. If their ends are $(i,j)$ and $(l,m)$, respectively,
a slice at a fixed singleton value uses a mask on $(i,l)\mid(j,m)$.
Each position contributes all exterior cells using both indicated
arm entries. Enumerate subsets giving exactly the required slice by
union, retaining even positions that contribute nothing. Both slices
must be unions of the same four available rectangles
$A_u\times B_v$ for $u,v\in\{0,1\}$, because the centers provide the
subsets and the singleton selects their pairs. Enumerate all pairs of
distinct subsets on each side including empty subsets. Duplicates can
be replaced by one copy and an unused option. Index all pairs of unions.

For each compatible result reattach the original pair, allowing
independent weights for its arm entries, the two new arm tables and
the central slices on their supports. Apply §1.3 again, with **the
original holes removed**, on all contributing boundary paths.
No candidate survives.

| count | $P$ | $S$ |
|---|---:|---:|
| distinct ordered triple tests on original fillings | 80 | 3 |
| initial arm and outside cases | 1,838 | 399 |
| passing initial weight filter | 346 | 23 |
| distinct residual tables | 282 | 17 |
| common-generator cases after reattachment | 40 | 192 |
| rejected by zero vector | 40 | 168 |
| rejected by shifted equations within $S$ of §1.3 | 0 | 24 |

For $P$ the triple test orders the three sites and sorts the untouched
pair. For initial pair tests there are 40 distinct pairs of filled
column tuples and hole tuples. At $S$ use symmetry and global input
complementation to take one order and the three support masks
177E7EE8, 177E7EE9, 977E7EE9 in hex. Its initial filter rejects 372 by
zero vectors and four by opposite vectors. For every one of its 192
final tests the original filling is the first, with neither hole
supported. Hence retaining all supported cells in that last test
is valid.

### 3.4 Four centers with one bare edge

Choose a center not incident to the bare edge. It has three
neighboring sites. On removing this star the outside has three
boundary bits and two untouched inputs. A loopless connected cubic
multigraph on four vertices is either the complete graph or two
double edges with their ends joined by a matching. Indeed a double
edge leaves one spare incidence at each end which must go to
different remaining vertices to complete their degrees. In the
complete case the outside is a five-cycle with the bare edge between
two boundary sites and the other two edges subdivided by the
untouched inputs. In the double case two boundary bits share a
vertex, giving a two-generator requirement. These alternatives are
tested inclusively.

Each of the three sites has two incomparable support slices. Swaps of
its inner and outer wire labels can pass to the center and outside.
The $16^2$ pairs of slices give 29 incomparable representatives after
these swaps. Take multisets of three representatives, assign all input
orders as necessary, and loop over all 256 center masks. For each
boundary value $r=4a+2b+c$ form the eight-bit mask $h_r$ of possible
star inputs by Boolean contraction. Given each setting of the remaining
pair, take **every** mask $m$ on these eight boundary values such that
$\bigcup_{r\in m} h_r$ contains all prescribed ones and avoids all
prescribed zeros in that column. All four choices are independent at
this stage.

For $P$ sort the untouched input pair and try all permutations assigning
the other three inputs to the sorted arms. There are ten distinct
ordered target pairs of one and allowed masks. For speed, for each
$h_r$ mark all required cells it covers in columns where it meets no
forbidden cell. OR the eight results. All four outside lists are nonempty exactly when
all required cells are marked. The probe packs each target in the
low 32 bits of its own 64-bit field. Subtract the XOR with the goal
from a word with bit 32 set in each field. There is no cross-field
borrow and this bit survives precisely for equality. Then enumerate
all four preimage lists for each passing target. The symmetric case
uses the three complete support fillings directly.

For an outside five-cycle try each ordering of the three boundary
positions. Pair the two ends of the bare edge with their respective
neighboring untouched inputs. Take the two arm representatives $h,k$
as before, matching the first end indices across the bare edge with
either relative swap. Each of the four positions of the last site's
matrix contributes the union over the shared edge bit of exterior
cells using both arm entries. Check that each required slice is a
union of such contributions. The other test tries all boundary pairs
for sharing, using the Boolean rank test in §3.3.

* For $P$ there are 1,024,850 star and outside cases, with 23,148
  distinct outside tables. **Zero** cycle cases. Just two cases
  admit sharing, with outside mask tuples $(22,40,40,1)$ and
  $(41,2,2,20)$. In each, the only possible pair is the two high
  boundary bits. Its nonzero columns are 1 and 6, disjoint, forcing
  exactly these two generators. Removing that vertex leaves four
  vertices. In order of fork label (1 then 6), remaining boundary
  bit, then untouched pair, the required masks are respectively
  6118 and 1861 in hex. Neither passes any four-cycle order.
* For $S$ the 5,978 distinct outside and filling keys give 40 cycle
  hits and two sharing hits (these overlap). Going back to all
  underlying star choices gives 136 cases, all on the zero filling.
  In each, some prescribed one already has at least two paths when
  counting distinct star traces with each supported outside entry
  set to one. A unit outside could only increase these counts.

This exhausts the smaller graphs and proves all three rows of §3.


## 4. What prevents a growing lower bound here?

### 4.1 A counting obstruction on the signed side

**Theorem.** Fix any common domain on $n$ bits, possibly a promise.
The number of distinct Boolean restrictions on it realized by complex
networks of volume at most $V$ is at most
$2^{O(V\log(V+2))}$. This even allows different complex constants
at every vertex of every realization. At $V=O(n)$ this order of magnitude
in the exponent is already attained by a class of unit networks on
the full cube.

For one graph let $k\le8V$ be its number of entries. Each output cell
is a polynomial of degree at most $V$ in these entries. Consider all
Boolean tables obtained on the domain. If some $d$ cells are shattered
(all Boolean patterns occur), the $2^d$ squarefree products on the cells
are independent on these tables. Evaluate on subsets in size order to
get a triangular matrix. Pulling back to parameter space yields
$$
 2^d\le {k+dV\choose k}\le (1+k+dV)^k .
$$
Thus $d=O(V\log(V+2))$. For example if $d\ge (V+2)^4$ the right
side has log at most $8V(5+2\log d)$ which is less than $d$ for large
$V$ by monotonicity of $(5+2\log d)/d$. Below that cutoff substitute
directly into the logarithmic bound.

Take $d$ maximal. Every larger squarefree monomial is in the span of
smaller ones on these tables. Expand the indicator of a missing pattern
on its variables, whose top coefficient is a sign. Induct on size.
Since the indicators of full tables span all functions on the finite
set of tables, its size is at most the dimension of pulled-back
polynomials of degree at most $dV$, again $2^{O(V\log(V+2))}$.
An empty domain or empty class needs no estimate. Numbering vertices,
listing at most three ports and specifying exterior labels or partners
costs $O(V\log(V+2))$ bits since $n\le V$. This proves the bound.
For sharpness, on $2m$ bits test $y_i=x_{\pi(i)}$ with $m$ disjoint
equality tables for all permutations $\pi$. Basis messages distinguish
all $m!$ choices, and the last half of the factorial gives the lower
bound on its log. At odd lengths ignore one bit with a unary one.

Consequently the **description count** in 25B §1.2, using the budget
$O(s\log(s+2))$ for positive volume $s$, cannot force
$s=\omega(n)$ by exhibiting more Boolean tables of signed volume
$O(n)$ than that budget permits. In fact on the full cube and any
domain retaining all basis tests, the positive class at sufficiently
large **constant** times $n$ already has enough members to match
any given constant in this exponent. To justify this last claim
for basis tests, split the bits into $m$ message and $m$ output
positions. Sum $c$ permutation matrices over the integers, choosing
one permutation from each of $c$ disjoint cyclic block offsets on
$c$ equal blocks (ignore leftover positions). The supports are
disjoint, so over $\mathbb F_2$ the sum determines each permutation.
There are $(\lfloor m/c\rfloor !)^{c^2}$ choices. For fixed $c$
their log is at least $(c/2-o(1))m\log m$ by the same factorial
bound. Testing the linear map with $O(cm)$ XOR and comparison gates
has unit volume $O(cm)$. Increase the fixed $c$ as needed. For an
arbitrary sparse domain only the signed **upper** bound is
automatic. It obstructs beating the usual graph-description budget,
without asserting the matching positive lower count on that domain.
This does not prevent choosing a single hard member by a non-counting
argument, nor address pairwise incompatible prescriptions with
different domains.

### 4.2 Cut and algorithmic obstructions

For clarity, the simultaneous-independence obstruction of 25B already
works at the same time as all *separate* exact nonnegative cut tests.
Here is the construction and the relevant quantifier. Use $2n$ binary
positions, each incident with six random checks among $n$ with replacement.
For a kernel support of size $j$ the neighbors number at most $3j$.
For $3j\le n$ the union bound is
$\binom{2n}j\binom n{3j}(3j/n)^{6j}\le(54e^4(j/n)^2)^j$,
using $\binom ab\le(ea/b)^b$ from the exponential series.
Choose $\delta>0$ so that through $2n\delta$ the base is at most
$1/4$. The sum is below one. Use a coordinate basis of the kernel,
of dimension at least $n$, zeroing surplus coordinates beyond the
$n$ information bits. This gives a linear trivalent unique trace of
linear volume by equality and XOR trees for all occurrences and checks.
Record every symbol on a wire with a unary one cap if necessary.

Add XORs of $O(n)$ ordered pairs of positions so every two sets of
size at least $2n\delta$ have a pair in their product. Independent
uniform pairs miss some product with probability at most
$4^{2n}(1-\delta^2)^m<1$ for sufficiently many $m=O(n)$.
This remains a linear trace space with unique extension. Every two
nonzero traces intersect on their one-wires by symbol overlap or one
of the added XORs. A nonzero trace has connected one-wires because
otherwise retaining each of two components separately gives disjoint
nonzero traces, every local tuple being retained or replaced by zero.

In a fiber of **any** exposed wire set, differences are therefore
confined to a single residual component. Comparing with a fixed trace
shows all variations occur in the same component, since two different
components would give a disconnected difference. Any common law on
the traces has the resulting conditional independences. Moreover for
**any** desired nonnegative exterior table put its value as mass on
the unique trace at that input. At a cut, sum by exposed string.
Every nonempty fiber gives an actual product of the component masses
normalized by its total, times that total. Thus exact rank,
nonnegative rank, rectangle, fooling-set and entropy requirements
derived just from these decompositions and this law all hold on a
single linear graph, including after adaptive exposures. Arbitrary
zero filling works for promises. The mass itself need not be a product
of local entries. These tests cannot enforce local exclusion of every
unwanted trace. This explains the need for actual compatible entries
in the finite searches.

Finally a binary Boolean circuit of size $s$ gives unit volume $O(s+n)$
by gate relations, equality trees for copies and a pinned accepting
output. The number of copies is bounded by total gate fan-in plus
input bookkeeping. This handles an OR of individually cheap witnesses
and any explicit sum of linearly many constant-cost phase bits.
An efficient generator with $v_+=\omega(n)$ would already yield an
explicit superlinear lower bound for **unrestricted deterministic
circuits**, even before requiring short signed volume. Neither this
implication nor the two obstructions exclude such a family. In
particular the new finite ratio is not multiplied under composition.

## 5. Rational simulation without a span hypothesis

A family in $\mathcal N_{\mathbb R}$ has polynomial volume in the
real nonnegative model, with no height charge and nonuniform choices
by length. Use the analogous convention for $\mathcal N_{\mathbb Q}$.
We give a different sufficient condition from the field and tower
conditions of 25B. It includes arbitrary polynomial ambiguity, even
at unrestricted coefficient height and with no field or projection
hypothesis. It also allows a tail of exponentially many paths.

### 5.1 Recognizing one complete prefix

Write $h$ for the number of internal bits and $k$ for the number
of positive entries, at most $8V$. A path $y$ is enabled on $x$
when all selected entries are positive. It then has weight
$w_y=\prod_{i=1}^k\lambda_i^{b_i(x,y)}$ with binary entry selectors.
The test and selectors cost $O(V)$ gates. Ignore disabled paths.
On each YES input weights sum to one. On NO there is no enabled path.

**Theorem.** Suppose on every YES input some prefix of the decreasing
weight order, of length $j\le B$ with $B\ge1$, has remaining mass at
most $w_j/8$ for its last weight $w_j$. The order is for the theorem
only. Ties may be arbitrary. There is a topology-changing **unit**
simulation of volume polynomial in $V+B$. Thus one always has a
singly exponential simulation by taking $B=2^h$, while polynomial
$B$ suffices for unit polynomial volume. The latter claim strengthens
the ambiguity-two boundary of 25B. This does not assume a way to
enumerate the paths.

Take $B\le2^h$ by truncation. For quantitative precision use
$L=2^{-(h+5)B}$ and $\epsilon=L/2^{h+10}$. There are polynomial-size
advice and circuitry giving **fixed** dyadic estimates $q_y$ within
absolute error $\epsilon$ of every enabled weight simultaneously
on the domain. Here are details to handle unbounded heights.
Set $P=(h+5)B+h+10$ and take the real log vector
$\ell_i=\log\lambda_i$. For each distinct enabled incidence row $b$,
$b\ell\le0$. For those below $-P-4$ impose $bz\le-P-4$.
For the others require $bz$ in the closed dyadic interval of mesh
$2^{-P-5}$ containing $b\ell$ (choose a consistent endpoint convention).
These finitely many weak rational inequalities are feasible.
At the feasible point nearest the origin the vector lies in the
span of tight normals, since a small motion removing an orthogonal
component preserves slack inequalities. The minimizer exists by
compactness inside a large closed ball. For a basis $A$ of tight rows
with right sides $d$, it equals $A^T(AA^T)^{-1}d$, or zero for no rows.
After common scaling, determinant expansion gives bit cost polynomial
in $k+P$ regardless of the number of inequalities. Advise this vector.

On evaluating $bz$ output zero below or at $-P-4$. This loses less
than $\epsilon/2$ even at an interval boundary. Otherwise clip to
$[-P-4,0]$ and approximate $2^{bz}$ within $\epsilon/2$.
The derivative on this interval is at most one. For an elementary
circuit, split off the floor as a shift and evaluate the exponential
of the fractional part times $\ln 2$. Use the first $P+10$ terms of
$\sum_{m\ge1}2^{-m}/m$ (integrate the geometric series) and the
Taylor polynomial through order $P+10$ for the exponential. The first
tail is at most $2^{-P-10}$, amplified by at most three. The second
is at most $3/(P+11)!$ by Taylor's theorem on $[0,1]$. Exact rational
arithmetic here has polynomial bit cost by multiplying denominators
and summing powers. Round to mesh $2^{-P-5}$ and clip to $[0,1]$.
This proves the estimate claim.

Order paths by decreasing $q_y$, breaking ties lexicographically by
$y$. Guess a sorted list of distinct enabled paths of length at most
$B$, with a unique fixed padding and length code. At its $i$th position
test
$$
       q_i\ge L/2,\qquad 1-\sum_{a\le i}q_a\ \le\ q_i/2 .           \tag{1}
$$
Accept precisely when the first passing position is the end of the
list and all earlier estimates also meet the lower cutoff. Any
passing list is a true prefix in **estimate order**. Indeed the
omitted real mass is at most $q_i/2+2^h\epsilon$, so every omitted
estimate is strictly below $q_i$. Thus there is at most one accepting
list by the first-passage rule.

To see existence, use the promised true-order prefix of length $j$.
Consider the first $j$ estimates in order. The real top weight is at
least $2^{-h}$, so the first estimate exceeds $L$. If the estimate
at position $i<j$ is at least $2^{-(h+5)i}$ and the second test
has failed, the remaining estimated mass exceeds
$q_i/2-2^h\epsilon>q_i/4$. Hence the next estimate is at least
$2^{-(h+5)(i+1)}$. At position $j$ if reached, the true $j$th weight
is within $\epsilon$ of the $j$th estimate since coordinatewise
perturbation by $\epsilon$ moves order statistics by at most that
amount. The estimated prefix sum is at least the estimate sum on the
true prefix, giving deficit at most $(q_j+\epsilon)/8+2^h\epsilon$.
This passes (1). The circuit for the verifier has size polynomial
in $V+B$, and summing guessed bits with unique gate traces gives the
unit realization. No negative or limiting weight is used.

For example the condition with $B=1$ allows a single path of weight
$15/16$ and $2^h$ additional paths splitting $1/16$ by independent
probabilities $p_i,1-p_i$ ($h$ here counts the tail choices).
With algebraically independent $p_i\in(0,1)$, the tail products are
linearly independent over the rationals, since any relation is a
polynomial identity and evaluation at cube corners isolates each
coefficient. Such choices exist by avoiding the countable algebraic
closure of the previously generated countable field at each step.

### 5.2 Limits of this simulation

The general bound $2^{O(V)}$ alone is weak. Even arbitrary Boolean
tables permit $O(n2^n)$ unit lookup by disjoining the accepting words,
and $n\le V$. The gain is the polynomial prefix parameter, which can
be intermediate or small independently of coefficient spans.
Flat equal weights on $2^h$ paths require the entire list in the
theorem's hypothesis, even for a constant YES function. The estimates
alone do not give the desired exact rational **weights** by rounding.
Nor can the small-volume field obstruction of §2 separate polynomial
classes, since the unit upper bound on its powers is linear.
The full class equality with uncontrolled ambiguity and spans remains
open here. No cone-positivity assumption on a field basis is made in
§5.1. A basis transition simulation would still have to preserve the
appropriate positive cones.


## 6. Alternation versus code recursion

The full question is [Fortnow's Problem 6.1](https://lance.fortnow.com/papers/files/open-oracle-survey.pdf#page=4).
For context see also [Rossman, Servedio and Tan](https://arxiv.org/abs/1504.03398)
on random projections and the average-case depth hierarchy. We can
use a nonuniform distribution on free cells. We prove all the
switching and advice bounds used below directly.

**Theorem.** Fix an integer $D\ge2$. One oracle $O$ satisfies
$\mathrm{NP}^O=\mathrm{UP}^O$ and has languages $L_d\in\Sigma_d^{p,O}$
for all $d\ge1$ with these properties.

* $L_1\notin\mathrm{coNP}^O/\mathrm{poly}$.
* For every fixed $k\ge1$ and $h\ge0$, $L_{k+h}$ defeats every
  advised $\Pi_k^{p,O}$ computation whose base queries at input
  length $n$ have length at most $n^{D^{h+1}}$. This holds even
  for arbitrary polynomial time, quantifier lengths and advice
  **within that query bound**. The failure is eventual at every
  sufficiently large length for each such computation.
* In the second assertion the length bound can be dropped for circuits
  for which every base dependency path to the target block uses at
  most $h$ code rows, in the syntactic sense below.

In particular $h=0$ gives the opposite-top-gate separation at every
level for this restricted access. The cost of allowing additional
query lengths is explicit. The theorem **does not** supply an unbounded
polynomial query exponent at the same level for $k\ge2$.
The use of $D$ is outside the oracle quantifier.

### 6.1 One probability space

Use a free tag 0, a self-delimiting $1^d0$ for $d\ge1$, and $d+1$
strings of the same length $n\ge1$ in the order $x,z_1,\ldots,z_d$.
The resulting base length is $L=d+2+(d+1)n$. For input $x$ use
alternating quantifiers over these $z$'s starting existential, with
matrix the free bit itself. Thus $L_d$ evaluates a complete alternating
tree of fan-in $M=2^n$, root OR. Take the empty input false.
There are $M$ such trees in the block $(d,n)$. We specify their joint
distribution below, independently across blocks.

Use code rows of tag 1 followed by an existential oracle circuit
description $C$ of length $l\ge1$ and $l^D$ address bits. The length
determines $l$ uniquely. Give every such row an independent uniform
raw address, independent of **all** free blocks. Put one mark at that
address iff $C$ accepts some guess. An invalid circuit is inactive.
Use ordinary explicitly listed Boolean gates and ordered oracle
gates with fixed query lengths, padding the description so that
every query length, guess count and gate count is at most $l$,
and the sum of the costs of all queries at most $l$, charging at
least one each. A gate's query contents can depend on earlier answers.
All malformed strings are zero. Activity is well founded in increasing
length. Guessing the address of the row decides circuit existence
unambiguously in polynomial time. Every NP machine can be unrolled in
polynomial time on its input, recording guess bits and configurations,
testing every possible query length at each step and selecting the
answer of the actual length. Padding remains polynomial. This proves
the equality, including uniformity. In the relativized path model,
summing those unique accepting guesses with unit weight gives one-sided
oracle SAT.

For large $n$ put $s=2^{\lfloor n/100\rfloor}$ and
$t=2^{\lfloor n/20\rfloor}$. Allow every description of at most $s$
bits, hardwiring its advice, with $k$ alternating blocks of at most $s$
bits each, starting universal, and a deterministic clocked matrix with
time and total query cost at most $s$. Truncate on any overrun on
any history. Quantified formulas cover polynomial hierarchy computations:
one may use the alternating predicate definition, with deterministic
oracle subcomputations in the matrix. Shorter quantifiers can be padded.
There are fewer than $2^{s+1}$ descriptions per $k$. All polynomial
budgets fit eventually. Bounds in the proof are uniform over these
descriptions for fixed $d,k,h,D$.

### 6.2 Conditioning and exact expansion

First fix **only** all raw addresses and all free data outside the
entire $(d,n)$ block. This leaves its original distribution intact.
Do not fix activities of block-dependent code rows. Syntactic paths
follow possible matrix queries over all guesses and answer histories,
then possible queries of the circuits in those code rows, similarly
on all guesses and histories, until a free cell is reached. One may
include off-address queries when counting depth. A path using $j$
code rows before the target has initial length greater than or equal
to $L^{D^j}$ by induction on $1+l+l^D$ and the inner bound $l$.
Hence the stated query cap allows at most $h$ such rows. Branches
with no syntactic path to the block are constant given the conditioning,
by induction, regardless of their depth.

For a fixed description unroll every deterministic run over all
possible answer transcripts. A fixed accepting transcript gives a
conjunction of signed literals in the queried answers. With its
nondeterministic guesses, a code activity is the OR of these
conjunctions, a DNF of width at most $s$. A matched negative code
query is the **negation of the entire activity**, even if a
universal string happened to name its address. Off-address queries
give constants. This is an exact identity on every setting of the
free block. In particular it has no exceptional lists. There are
at most $2^{O_{k,h}(s)}$ gate occurrences of interest across all
descriptions, inputs, quantifier prefixes and transcripts. At each
of constantly many expansions one chooses at most $s$ guess and
$s$ answer bits and one of at most $s$ queries per run. Fixed
background data may be used without a computation-time bound.

Order these code gates by the maximum number of code rows on paths
to the block including themselves. We spend one random projection
per depth, starting at one. Within a depth, formulas after substitution
of already simplified gates are fixed before that projection.
If every earlier activity has a decision tree of depth $t$ on the
current variables, an accepting transcript tests at most $s$ such
trees or free literals. Expand into a DNF of width at most $st$
by listing successful paths. A previously exposed free cell is
a literal, its negation or a constant. Width is the only restriction
on these DNFs. Gate counts for the union bound count **which**
formulas are switched, independently of their possibly huge lists
of terms. Further restrictions of a decision tree to constants or
literals preserve the depth bound. Fan-in or the number of possible
terms in a substituted formula incurs no extra union factor.

### 6.3 Distribution and the switching estimate

In each of $d-1$ rounds, group the currently variable children by
bottom gate of the remaining target tree. At an OR gate a special
child has value one and ordinary children zero. At AND a special
child has value zero and ordinary children one. Use only live children
of the preceding round, the other children already being neutral.
Initially all $M$ children are available. In each row independently
pick one uniform address among the available children, and a live
flag of probability $p=2^{-\lfloor n/3\rfloor}$ independently.
A fixed row has the special child at that address. A live row is
allowed either that special child or none. The output of a fixed
row is neutral for the parent of the opposite kind. A live output
is a new variable, with cell literals possibly complemented in the
substitution. This deletes precisely one target level. At every
round each new parent has $M$ child rows before their flags are
chosen, because the entire next level of gates is present.

If any row has too few children for these instructions one may
finish the whole block by any fixed completion consistent with the
projections so far. Count failure as soon as a parent has fewer
than $K=\lfloor pM/2\rfloor$ live children. The first round has
$M$ available and subsequent good rounds at least $K$. Each parent
count $Z$ is binomial conditional on a good past. Its lower tail
is at most $2^{pM/2}(1-p/2)^M$ by taking the expectation of $2^{-Z}$.
Union over at most $dM^{d+1}$ parents gives summable failure. If
all rounds succeed, the root OR for each $x$ has at least $K$
available children. Independently choose a uniform one of these
and a fair bit. Set only that child to the bit and all others to
zero. For $d=1$ do this directly on all $M$ children. This defines
a distribution without reference to any machine or any code activity.
If the bottom gate is AND, the special values and occupancy variables
above implement the opposite polarity automatically. There is no
parity convention on $n$.

**Switching estimate.** For any fixed width-$w$ DNF or CNF in the
current cells with $1\le w<K$, one round yields a decision tree on
the live outputs with probability of depth at least $t$ bounded by
$$
         \sum_{q=t}^{t+w-1}\left(\frac{4w(w+1)p}{1-p}\right)^q .       \tag{2}
$$
Complement literals as needed, negating the formula for CNF. Work
with special value one. Sample each address by a uniform subset of
$w+1$ available children followed by a uniform index therein, also
for fixed rows. Condition only on the subsets. Order terms and
literals. In selecting the first still possible term, regard every
unanswered live row as allowing **any** singleton in its subset
or empty. If no term remains return zero. If the selected term is
forced true return one. Otherwise query all still relevant unanswered
rows of that term as one batch, in order of first relevant occurrence.
Use their actual indices and occupancy answers when updating the
state, finishing the whole batch even if a literal has failed. This
computes the restricted formula because all actual choices are
among the enlarged possibilities.

Take a canonical long path, keeping batches through the first total
$q\ge t$. Turn each queried row into a fixed singleton in its subset
satisfying the selected term locally. A positive requirement fixes
an available singleton and negatives alone rule out at most $w$
children. For each row record a literal position in the selected term,
the old subset index, its answer and a batch-end bit. Decode by
finding the first possible term again, with earlier recovered batches
temporarily restored to their path answers. Earlier false terms stay
false under further restriction of unqueried rows, and the selected
term remains possible by its satisfying singletons. Later changes
cannot affect it. The recorded positions identify the batch. After
decoding, restore all its original live flags and indices, doing the
same for all batches. This is injective for each $q$, with at most
$(4w(w+1))^q$ records. The initial probability is $(p/(1-p))^q$
times the modified probability, proving (2).

Use $w=st$ throughout. The base in (2) is $2^{-\Omega(n)}$ and
$t/s$ grows exponentially. Union over the stated gate bound gives
summable failure. At each step condition on the full past projections
only. Every tree and future formula used so far is a deterministic
function of this past and the independent background. In particular
conditioning on past success imposes no event on the next random
choices. Good parent counts are bounded separately, without
conditioning the switching estimate on the current round's counts.

### 6.4 Removing quantifiers

After $h$ rounds the deterministic matrix on each quantified string
has a decision tree of depth at most $st$. Its first simplification
with the innermost quantifier is a width-$st$ DNF for existential
or CNF for universal, by listing accepting or rejecting paths.
Apply (2) again and proceed from the inside out, switching exactly
$k-1$ quantified layers. The same union bound applies. Altogether
$h+k-1=d-1$ rounds have been used. There remains one universal
block, giving a width-$w$ CNF for each input, **before** drawing
any of the root addresses and bits. This includes $k=1$ with
no quantifier switches. The desired outputs are the independent
root ORs.

### 6.5 Advice against the final CNFs

We need simultaneous failure on many inputs because an entire
advice string can be chosen after the draw. Fix any candidate family
of $M$ CNFs as above. Clauses may query cells belonging to other
inputs. The following argument permits such coupling.

With probability $1-\exp(-\Omega(M))$ at least $M/3$ outputs are
zero, by the moment of $2^{-Z}$ for the zero count, giving bound
$2^{M/3}(3/4)^M$. At a successful world with this many zeros, choose
one violated clause for each zero output. Independently select a
uniform batch of $b=2^{\lfloor n/4\rfloor}$ distinct inputs. Call
a selected zero protected if its chosen clause mentions no **other**
input of the batch. The expected number protected is at least
$$
 \frac b3\left(1-\frac{w(b-1)}{M-1}\right)\ge b/4
$$
eventually, by a union bound conditioned on inclusion. Since there
are at most $b$, with probability at least $1/8$ there are at least
$b/8$ protected zeros. Thus it suffices to bound simultaneous
success with this many protected zeros for a fixed batch, times
eight. The selection argument uses the actual world only to analyze
protection. The batch is sampled independently.

Fix everything outside that batch. Keep discovered actual ones in
the batch and temporarily set every other batch cell to zero.
Among remaining batch outputs take any deterministic first violated
clause under this tentative assignment. Probe its at most $w$ cells.
If a new actual one is found, record it and restart. Otherwise this
clause is truly false, so certify this output zero and remove it.
Stop if none exists. There are at most $2b$ iterations since each
discovers a new one or removes an output. Every protected zero is
certified by termination since its chosen clause stays false until
removal. The procedure never receives the protected set. Probe in fixed order
and stop the current clause at its first newly found one.

There are at most $Q=2bw$ probes. For an input with no discovered
one, even conditional on its coin being one the address is uniform
among untested cells. Thus a fresh discovery has conditional probability
at most $1/(K-Q)\le2/K$. The probability of at least $b/32$
discoveries is bounded by $\binom{Q}{b/32}(2/K)^{b/32}$ by successive
conditioning on query times. This is $\exp(-\Omega(b))$. On every
other transcript with at least $b/8$ certifications, at least $3b/32$
certified coordinates have no discovery. The transcript of a
deterministic procedure fixes exactly its tested cell values. Thus
the remaining coordinate laws factor, and after $a\le Q$ distinct
zero probes in a row of length $m\ge K$ the posterior probability of
a zero coin is $1/(2-a/m)\le2/3$ eventually. Success forces all those
coins to be zero. Its conditional probability is at most
$(2/3)^{3b/32}$. This proves the exponential bound without ever
conditioning the coin law on the protection or success events.

Union over descriptions costs less than $2^{s+1}$. The failure
bounds including earlier projections are summable over lengths.
The union bound on the tail therefore tends to zero. Intersect
the probability-one conclusions for the countably many fixed
$k,h$ to obtain the second and third assertions on one oracle.

### 6.6 Removing the query cap at level one, and where the upgrade stops

At $d=1$ consider an unrestricted clocked coNP computation of budget
$s$. For each rejected input pick the lexicographically first rejecting
universal choice. Expand all **positive** code answers recursively by
first accepting witnesses. The total query cost at the next expansion
level is at most half the previous one because $l/(1+l+l^D)<1/2$.
Across inputs there are at most $2Ms$ queries in the selected trees.
Here condition first on all free data and the actual oracle through
length $s$. Inactive rows retain independent uniform raw addresses.
Given shorter actual answers, activity is determined. An active
row fixes its address and an inactive row imposes no constraint,
which describes the entire conditioning event in length order.
The selected trees are functions only of this actual data.

Call a row long if $l\ge L=2n+3$. A shorter description cannot query
the block even indirectly. The probability for a fixed description of
matches in at least $r=s^2$ distinct inactive long rows is at most
$(2Ms)^r 2^{-L^D r}$, by selecting one query per row. Union over
descriptions gives summable error.

**Restart.** Fix only raw addresses and the other free data, with
no conditioning on the preceding event or its complement. Enumerate
all lists of at most $r$ long row names through length $s$. On each
hypothetical rejecting run return zero on listed rows, invalid rows
and off-address queries. Use actual fixed answers for short rows.
At every other long match require a positive proof using the same
rules recursively or abort that path. This gives a fixed DNF for
rejection of width at most $2s$ over the free block by accepting
transcripts, hence a CNF for acceptance. On the actual block, if
the list contains only inactive rows, every completed path is sound
by induction. For the list covering the selected matches, the chosen
rejecting witnesses all survive, so the answers agree on every
input. There is no claim about the meaning of arbitrary lists.
Apply §6.5 to **all** these CNFs with $K=M$, spending a union factor
$2^{O(s^3)}$ which is absorbed by $b$. Add the first exceptional
probability separately. This proves the first assertion on the
same probability-one set.

There is a concrete obstruction to extending this very list method.
For $d\ge2$ make $2^n$ distinct valid padded descriptions of the same
circuit querying one specified target cell, using dummy gates to
encode an index. They have common polynomial length $l\ge L$.
A universal string can range over every index **and every address**,
with an inner existential verifier accepting exactly when that query
returns zero, ignoring its guess. Whenever the target cell is zero
all these checks succeed, and each inactive copy has an affirmative
branch testing its own raw address. Any one list preserving all
these answers by the restart rule must contain all $2^n$ rows.
The example only defeats literal preservation of this set of answers.
A different equivalent verifier could be much easier.

The depth cost in §6.2 is real for syntactic expansion too. Take a chain of
circuits starting with a direct free query, each subsequent circuit querying the previous code row at a fixed address
and negating. This requires no knowledge of raw addresses. A fixed number
of such levels has polynomial description length by padding and has a syntactic path through every level.
At arbitrary polynomial query exponent no constant **independent
of the machine** bounds the length of such chains. A projection that
switches one extra code level also consumes one free target level
in this proof. This is the gap to $\Sigma_3^{p,O}$ versus unrestricted
$\Pi_3^{p,O}/\mathrm{poly}$ and to infinitude. Neither a lower bound
on every possible simulation nor an infinite-hierarchy theorem is
claimed.


## 7. Reproduction and scope

From the repository root run

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -W error -B rhofloor/sketches/blueprints/seam_26b_growing_nonneg_ratio_general_rational_and_infinite_ph_oracle/probe_seam26b.py)
~~~

The probe requires assertions, the active warnings-as-errors filter,
disabled bytecode generation, niceness at least ten, a soft address
space limit of exactly one GiB and affinity of exactly one CPU. It
writes no files. Arithmetic in proof checks is integral or rational,
with the quadratic field represented by coefficient pairs. The finite
volume proofs are the exhaustive exclusions and contractions in §§2–3.
They require no sampling. The other tests are controls for the proofs.

| Control | Checks |
|---|---|
| Field and products | Both support fillings, all orders, 416 cycle cases. Fully specified cuts and the 3,120 non-monochromatic colorings of five sites with five available colors. Weighted tip elimination and exterior-leg summation. |
| Five-bit volumes | All 32 cells on both signed trees and both unit constructions, all dyadic cells, the two complete pair searches and the two star searches of §3. |
| Counting and prefix selection | Permutation signatures through six coordinates, triangular monomial evaluations through five variables, 11,973 compositions with noise and every candidate sorted sublist up to the prefix bound. |
| Switching | Seed 260026. Fifty examples on three rows, 216 provisional restrictions and eight assignments each. Decode 7,191, 2,976 and 570 records at thresholds one, two and three. |
| Projections and codes | 144 two-round controls and 128 raw worlds with recursive negative literals. Check the product fibers of inactive raw addresses, including duplicate rows. The tiny row format abstracts away padding. |
| Batch test | Seed 260027. Ten families of CNFs, 256 worlds and six batches per family and world. In 15,360 tests there are 2,292 correct cases and 2,114 protected coordinates counted on those cases. Exact posterior checks through eight addresses. |

The main open distinctions are growth of the real nonnegative to
signed ratio, explicit superlinear volume at linear signed cost, a
polynomial simulation with no prefix or coefficient restriction,
and removal of the access bound in §6 at higher alternations.
