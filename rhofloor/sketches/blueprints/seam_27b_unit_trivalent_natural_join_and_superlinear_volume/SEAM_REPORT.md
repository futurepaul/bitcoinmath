# Seam 27B · Pair queries, trace peeling, calibration and hidden addresses

## Results

* **Growing ratio on an explicit ensemble of promises.** At length $n$ there
  is a polynomial-time sampler, with an explicit promise evaluator given
  its seed, for signed volume $O(n)$ and, except with probability
  $2^{-\Omega(n^2/(\log n\log\log n))}$, unrestricted positive volume
  $\Theta(n^2/(\log^2 n\log\log n))$. The ratio is $\Omega(n/(\log^2 n\log\log n))$.
  The seed indexes the function. There is no search for a hard table.
  This is an average-case and worst-member result. It gives neither a
  deterministic efficient choice of hard seeds nor a total-function gap.
* **Deterministic total family in P.** Explicit high-rate code membership has
  unrestricted positive volume at least $8n-O(\sqrt{n\log n})$. The
  argument uses local feasibility and coordinate elimination. It applies
  in particular to unit networks. It does not cross $8n$.
* **Topology.** A linear circuit family needs quadratic planar volume even
  with a sufficiently small linear allowance for shortcuts. A larger
  linear allowance suffices for linear volume. Small treewidth is
  impossible at any volume.
* **Arbitrary ambiguity.** Relative to one oracle, a flat dyadic verifier
  of linear query length beats every polynomial-size positive real system
  with at most $2^n/n^{C}$ paths on each YES, with $C$ depending on its
  size exponent. This includes advice and changes of verifier. A
  calibration lemma avoids paying the bit length of the coefficients
  or of a complete list in the description count. At ambiguity one,
  support thresholding preserves the graph exactly.
* **Second level.** A separate oracle has
  $\mathrm{NP}^O=\mathrm{UP}^O$ and
  $\Sigma_2^{p,O}\ne\Pi_2^{p,O}$ with **unrestricted polynomial query
  lengths**. The proof recovers exceptional addresses in bands, with
  separate lists for the individual existential verifiers. It also
  permits a chosen constant multiple of logarithmic advice by tailoring
  the oracle. Arbitrary polynomial advice and infinite PH
  remain open here.

These are proof proposals with [finite checks](probe_seam27b.py). No
ordinary complexity-class separation is claimed.

### Conventions

A vertex carries a table of arity at most three. Every wire carries a bit.
Contract by summing products over all internal assignments. Count each
vertex, internal wire and exterior leg once. Write $v_{\mathbb C},v_+,v_Q,v_U$
for minima over complex, nonnegative real, nonnegative rational and
zero-one entries. All topologies are allowed unless restricted explicitly.
On a promise, impose exact Boolean values only on the domain. Ambiguity
counts enabled assignments there. Consequently $v_U=v_{\rm unit}^{(1)}$.
Logs are binary. Circuit sizes are nonuniform unless uniformity is stated.

## 1. Growing separation by pair queries

### 1.1 The common-domain obstruction and the change of domain

Seam 26B §4.1 bounds the number of Boolean functions of signed volume
$V$ on **one fixed domain** by $2^{O(V\log(V+2))}$. This kills a direct
description count against positive graphs of every constant times $V$.
Allowing domains to vary is useful only if their overlaps actually force
incompatible answers. Merely prescribing the zeros of a sparse polynomial
would let the all-zero graph serve many prescriptions.

Take $m$ data positions, $b$ bits per symbol, $q=2^b$, and a word
$A\in\{0,\ldots,q-1\}^m$. The exterior bits are $x,u,v$, with $m$ bits
for $x$ and $b$ for each candidate. Promise
$$
        x=e_i,\quad u\ne v,\quad A_i\in\{u,v\}.
$$
Output zero for $A_i=u$ and one for $A_i=v$. For **every** two words
differing at $i$, present their two symbols in that order with $x=e_i$.
This one input lies in both domains and requires opposite answers.
In particular a positive support, even with arbitrary entries at holes,
can serve at most one word.

### 1.2 A short signed contraction

Writing $\zeta=\exp(2\pi i/q)$, use the value
$$
  (1-\zeta^{\sum_i A_ix_i-u})
  \frac{1}{q}\sum_{j=0}^{q-1}(q-1-j)\zeta^{j(v-u)}.                 \tag{1}
$$
For $z=\zeta^{v-u}\ne1$, multiplying the sum by $1-z$ gives
$q-\sum_{j=0}^{q-1}z^j=q$. Thus the answer is exact. The complex
constants in the first factor only require unary phase tables
$(1,\zeta^{A_i})$ and powers for the bits of $u$. Gate the product
by a summed branch bit, with signs $+1,-1$ and the constant branch
using unit factors. For the second factor sum the $b$ free bits of
$j$, use a deterministic Boolean computation of $j(v-u)\bmod q$ and
apply the corresponding unary phases. Obtain $q-1-j$ by a sum over
another $b$-bit word greater than $j$. Copy repeated bits by equality
trees and use a scalar $1/q$. This costs $O(m+b+T(b))$ where $T$ is
the binary multiplication size.

The first attempt to form a reciprocal by multiplying one factor per
shifted power of a root used $O(b^2)$ gates to produce those powers.
Formula (1) needs only one multiplication. We give the arithmetic
bound used here to specify the asymptotics without a precision model.

**Exact transform cost.** To multiply two $b$-bit integers take
$r$ the first power of two at least $2b$ and work modulo $2^r+1$.
Let $T(r)$ denote the recursive cost of multiplication modulo $2^r+1$.
Handle the exceptional residue $2^r=-1$ by a test and negation.
For $r>128$ put $L$ equal to the larger of four and the largest
power of two at most $\sqrt r/\lceil\log r\rceil$.
Take $a=r/L$ and let $p$ be $2a+\log L+2$ rounded up to a multiple
of $L$. The top $r$ is divisible by $L$. In recursive calls $r$
becomes $p<r$ and the required power of two is no larger, hence
still divides the new parameter. To see this last property despite
rounding, $p\le 3r/4$ (for $L=4$ use $p=r/2+4$ when divisible
by eight, or at most $r/2+8$ in general). For large $r$ the ratio
$\sqrt p/\lceil\log p\rceil$ is smaller than
$\sqrt r/\lceil\log r\rceil$ because $\sqrt x/\log x$ is increasing
there and $\sqrt{3/4}<1$. For bounded $r$ one may stop at any
larger constant threshold instead.

Use $L$ digits of $a$ bits each. To compute convolution modulo
$X^L+1$, twist digit $j$ by $\rho^j$ in the ring modulo $2^p+1$,
where $\rho=2^{p/L}$. Take cyclic transforms with $w=\rho^2$,
multiply pointwise, invert the transform and undo the twists.
Since $\rho^L=-1$, every wrapped term acquires the correct minus
sign. Since $w^{L/2}=-1$, at each nonzero frequency the geometric
sum vanishes by pairing opposite terms in its period after removing
the power of two from the frequency. The inverse uses $w^{-1}$ and
division by $L$. The even and odd recursion takes $O(L\log L)$
additions and multiplications by powers of two, including inverse
powers. Each costs $O(p)$ binary gates by shifts and subtraction
since $2^p=-1$ in this ring. Pointwise products use $L$ recursive
calls. Signed convolution coefficients have magnitude below
$L2^{2a}<2^{p-1}$, so their residues recover them exactly. Evaluate
at $2^a$ modulo $2^r+1$, grouping the overlapping shifted positive
and negative parts in a bounded number of disjoint layers since
$p/a=O(1)$. Add and subtract those layers in linear size.

Thus $T(r)\le LT(p)+O(Lp\log L)$, where
$Lp/r=2+O(1/\log^2 r)$ and $\log p=\tfrac12\log r+O(\log\log r)$.
For $g(r)=r\log r\log\log r$ these estimates give
$Lg(p)=g(r)-(1-o(1))r\log r$. Induction with a sufficiently large
constant and schoolbook multiplication at bounded sizes proves
$T(r)=O(g(r))$. The original product has no modular wraparound.

### 1.3 The gap and its exact quantifiers

Set $b=\lfloor m/(\lceil\log m\rceil\lceil\log\log m\rceil)\rfloor$ for sufficiently large $m$
and $n=m+2b$. Intermediate lengths can take the largest fitting $m$
and ignore surplus bits. This has $m=\Theta(n)$, since already
$m=\lfloor n/3\rfloor$ fits. A support of volume at most $s\ge n$
has a description in
$$
     s(9+3\lceil\log(3s+n+1)\rceil)
$$
bits by numbering potential vertices and specifying presence, support
and the three port destinations. For
$s=\lfloor mb/(100\lceil\log(mb)\rceil)\rfloor$ this is below $mb/2$
eventually. Uniform $A$ therefore has probability at most $2^{-mb/2}$
of admitting even one such support. A selector of a word bit can use
an OR of positions carrying a one in that column. To compute all $b$
selectors, group positions into blocks of $\lfloor\log b\rfloor$,
precompute all subset ORs in each by adjoining one element at a time,
and combine one per block per selector. Comparing with $v$ finishes
in $O(mb/\log b)$ gates. Section 2 gives the unit translation.
This proves the bounds stated above, with signed volume also at least
the number of exterior legs.

In particular almost every infinite sequence of independent sampled
words gives a growing unrestricted gap, by summing the tails. This
explicitly specified family of games uses no diagonalization. An
individual seed such as the zero word can be easy. The calculation
does **not** certify a particular deterministic sequence as hard.
Complex constants encode the word and the domain depends on it. Giving
the word itself as additional input would change the charged length
and destroy the inference. The method separates from 26B's counting
barrier by incompatible overlaps, without contradicting its fixed-domain
bound.

## 2. Unit traces and a deterministic total family

### 2.1 Conversion constants and a direction that is missing

Use unrestricted fanout, free edge complements and constants. $B_2$
counts binary gates with arbitrary truth tables. $U_2$ excludes XOR
and its complement. These conventions give
$B_2\le U_2\le3B_2$ by the disjunction of the two exclusive minterms.
The factor three for a single XOR is necessary. With two essential
nonlinear gates the last reads a raw variable, and its controlling
value makes the output constant on a row or column. A single gate
cannot compute XOR either.

Take a pruned circuit with $s\ge2$ essential gates, $r$ used inputs
and $h$ used guessed bits with a unique accepting guess on YES and none
on NO. Summed unary ones supply the guesses. Use the gate relations
and absorb the output test into the last gate. There are
$2s-(s-1)-r-h=s+1-r-h$ copy vertices, since every nonfinal signal
is read and a signal with $j$ readers uses $j-1$ splits. Before
absorbing the last bivalent relation there are $2s+1-r$ vertices and
$3s+1-2r-h$ internal wires. Absorb it into a neighbor, saving at least
two, and attach each unused exterior leg to a unary one. Thus
$$
          v_U\le 5s-2r-h+2(n-r).                                  \tag{2}
$$
Contractions can be thresholded as below. For a deterministic circuit
on all inputs this is $5s-2n$. At one gate the unabsorbed count is
$5s+2-2r-h+2(n-r)$, and constants and literals need at most $2n$
for $n\ge1$. For parity, $s=n-1$ gives $3n-5$ at $n\ge3$, exact by
connectedness and degree sum. These are construction counts, without
an assertion of universally optimal simulation coefficients.

Conversely, guess all internal wires. Check each ternary relation
by two binary cofactors and a three-gate multiplexer, then AND all
tests. For $v\ge1$ vertices this costs at most $6v-1$ in $B_2$ and
$10v-1$ in $U_2$ (at most six cofactor gates plus three for selection).
Unambiguity supplies a unique guess. Shorter relations can use
dummy constants. This is an **unambiguous verifier**. Deterministically
enumerating the $2^h$ guesses costs at most $6v2^h-1$ in $B_2$.
The premise $v_U=\Theta(B_2)$ for arbitrary functions is unjustified.
Even a polynomial deterministic reverse simulation would put
$\mathrm{UP/poly}$ in $\mathrm{P/poly}$. Only the forward direction
is needed to transfer lower bounds. In particular the bound below
transfers to about $2n$ gates, well short of a superlinear result.

### 2.2 Nonlinear gluing and the obstruction at equality

Use the trace viewpoint of Track76Gluing and Track85Cluster.
On a total function fix the proposed full traces of the accepting
words, one per word, including exterior legs. Their projection at a
cluster includes its internal assignments and incident boundary bits.
The join of the cluster projections is exactly the full trace set for
any unit realization. Indeed any compatible choice gives actual local
tuples everywhere. Conversely at singleton vertices this condition
suffices, by using the projections themselves as tables. Thus for
each boundary string take the product of its local fibers. On
forgetting private wires, each nonempty product must map injectively
to exterior strings and the resulting boxes must be disjoint across
strings. Equivalently the sum of the products of local multiplicities
is exactly the target. On promises require this count only on specified
cells. Using just the projections of chosen YES traces is still a
valid test there, since removing unused entries retains every chosen
trace. Additional compatible joins over holes are harmless.

The linear rank-nullity cardinality inequality fails. Two four-state
sides with boundary-label fiber sizes $(3,1)$ and $(1,3)$ have
16 pairs of local views and six glued traces, with $16>2\cdot6$.
Both labelings are ternary tables and all local views occur. The
exact join, in contrast, detects the defect in the common-law example
of 25B. Remove the all-zero trace of that linear extension on more than
three inputs. Every vertex projection still contains its zero tuple
by a nontrivial kernel. Their join restores the rejected word, while
the disjoint fixed-boundary boxes and all separate cut decompositions
still work by the intersecting-differences argument there. This
separates the proposed **trace assignment**, not the OR function
from other graphs. Section 1 uses the stronger requirement of actual
compatible supports on each domain. An arbitrary mass on a common
extension could assign zero to the unwanted traces at will.

### 2.3 Peeling, followed by the case that resists peeling

Let $C$ be a binary linear code of length $n$, dimension $k$ and
distance at least $d\ge4$. For its total membership indicator,
$$
        v_+\ \ge\ 8n-10(n-k)-10n/d                                  \tag{3}
$$
when all coordinates vary. We give the proof also for a code with
constant coordinates by first projecting those away, as detailed below.
Only the support is used.

Reduce away components without exterior bits, loops, parallel
edges and vertices of arity at most two with an internal neighbor.
Trace a loop, contract parallel edges together, and absorb a bivalent
or unary vertex. Arity never increases past three. For positive
support these are Boolean existential contractions. For exact unit
reduction one can first use ordinary integer contraction then threshold
positive entries back to one, since every required one stays positive
and counts cannot increase. Prune tuples not occurring in any full
solution. For varying coordinates at distance at least four no isolated
component with at most three legs can remain, since its choice could
vary alone. Hence the reduced trivalent graph with $v$ vertices has
volume $(5v+n)/2$.

Work on successive nonempty affine sections. Whenever a coordinate
is constant, pin it and drop it. This preserves dimension and distance.
Always reduce and prune anew. Any varying coordinate can be fixed to
either value for a loss of exactly one dimension. There are two
types of step.

1. If two exterior bits share a vertex, its single remaining wire
   permits at most two pairs of values. For a given wire value two
   pairs would give words at distance at most two by using the same
   outside. Since both coordinates vary, fixing one fixes the other.
   Charge such a step to the loss of a redundant coordinate. There
   are at most $n-k$ of these steps. The shared site disappears
   and the only neighbor becomes at most bivalent, saving at least
   two vertices. Any isolated remainder of arity at most two has
   only fixed bits and can be dropped.
2. Now every exterior bit has a separate site. Its two nonempty
   two-by-two support slices are disjoint, or a single flip could
   preserve acceptance. If one slice is a rectangle, pin to that value.
   Delete the site and put the two unary factors on its distinct
   neighbors. Both neighbors become at most bivalent and disappear,
   saving at least **three** vertices. An isolated small component
   would have only fixed bits and can also be dropped. A nonempty
   nonrectangular binary mask contains at least two entries.
   Consequently if both slices resist, each has exactly two entries
   and they are the two complementary permutation matrices.

The first attempted induction would now pin a permutation slice and
lose just one vertex. Instead stop when every site resists. Each
exterior bit is the XOR of its incident wires up to a constant.
Two such sites cannot be adjacent, since toggling their common
wire and the two exterior bits works. Delete all $m'$ surviving sites,
leaving components of centers with $2m'$ ports in total. Choices in
different components are independent in the literal sense that **every**
combination is feasible, with the exterior then read off by the XORs.
Every port varies. A fixed internal wire could be split into unary
pins and reduced before the procedure, which we do throughout.
Changing component choices may in principle cancel at a site whose
two ends lie in that component. If a component changes no exterior
bit under any change of its local choices, all its ports must be
paired internally in this sense, since each varies. All those sites
would be constant, impossible. Components without ports can be removed.
Thus each remaining component can change a word on its own, so has
at least $d$ ports. A connected trivalent component with $p$ ports
has at least $p-2$ vertices. With residual dimension $k'$ this gives
$$
       v_{\rm residual}\ge3m'-4m'/d\ \ge\ 3k'-4n/d .
$$
The empty residual also satisfies the inequality. Summing the steps
yields $v\ge3k-(n-k)-4n/d$. Substitution proves (3).
If $c$ initial coordinates are fixed, drop them by pinning before
the trivalent count and apply the bound at $n-c,k$. This strengthens
the right side by $2c+10c/d$ for the projected problem.

For a deterministic family take $t=\lceil\log n\rceil$ and
$d=\lfloor\sqrt{n/t}\rfloor$ at large lengths. In $\mathbb F_{2^t}$
use $n$ distinct elements $\alpha$ and columns
$(1,\alpha,\ldots,\alpha^{d-2})$ expanded in binary. Any $d-1$
columns are independent by the Vandermonde determinant, and the
redundancy is at most $(d-1)t$. The field can be built in polynomial
time by trying monic degree-$t$ polynomials and trial division
through degree $\lfloor t/2\rfloor$. For existence, the distinct roots
of $X^{2^t}-X$ in a splitting field form a field by Frobenius.
Elements of smaller degree lie in the union of root sets
$X^{2^j}-X$ for proper divisors $j$ of $t$, too few to exhaust it.
This proves the asserted $8n-O(\sqrt{n\log n})$ in P.

### 2.4 Hostile controls

Parity has distance two, majority has adjacent accepting words, and
a mod-three weight test permits swaps at distance two. Inner product
and pointer lookup have free coordinates on suitable YES inputs.
These fail the distance hypothesis. A good linear code can satisfy
it but has redundancy to pay in (3). All deterministic examples
have exact joins by forward evaluation and equality copies. For
majority one can sum pairs of equally wide counts in a balanced tree
with $O(n\sum_{j\ge1} j/2^j)$ gates. Modulo three uses three running
indicators. Inner product uses pair ANDs and a parity tree. A bounded
number of lookups into a table uses a linear-size multiplexer per
output word in the table's bit length. Bounded-degree parity-check
codes have linear membership tests. Nothing here assumes that
arbitrary linear maps have linear circuits. The probe checks the
gates and small instances of all six controls, including a distance-four
code. The phase ensemble does not attach a lower bound to any
particular one of those circuits.

## 3. The effect of shortcut wires

### 3.1 A hard family for low width

Use the independent-set indicator of a fixed bounded-degree expander
on $n$ vertices. One may use the explicit graphs of 24B §2, taking
one bank, or the following version of the same recursion. It suffices
to work on an infinite sequence of lengths. Start with the complete
walk with loops on $D=d_0^2$ points for a sufficiently large constant
power of two $d_0$. On the binary group of size $D^4$ take $d_0$
translations with normalized nonconstant eigenvalues of modulus
$\le1/1000$. For independent choices each nontrivial character has
a mean of fair signs, with tail $\le2\exp(-d_0/(2\cdot10^6))$
by the exponential moment and $\cosh t\le\exp(t^2/2)$. The union
bound suffices, so a fixed exhaustive constant search works.
Use port labels with reverse labels for the walks.

To form the walk at index $j>1$, take simultaneous steps in the
walks at indices $\lfloor j/2\rfloor,\lceil j/2\rceil$, then square
the product walk. Its $D^4$ ports include reverse labels in reverse
step order. Replace each vertex by its ports. Take a translation
within the ports, rotate to the opposite port of the selected edge,
then take a translation there. This returns degree $D$.
Writing the translation step as $J+E$ with $J$ port averaging,
$\|E\|\le1/1000$. On mean-zero vectors $JPJ$ for rotation $P$
has norm at most the square of the larger previous mean-zero norm,
by diagonalizing the product and compressing to port constants.
The two mixed terms and the error square add at most
$2/1000+10^{-6}$, keeping the norm below $1/100$ by induction.
The sizes are $n=D^{5j-4}$, and rotation costs polynomial time
in $j$ by the four calls at half indices. Ignoring loops and repeated
edges gives a simple graph of degree at most $D$. For every
$n/3$ to $2n/3$ partition there are $\Omega(n)$ distinct crossing
edges, since directed crossing mass from a part of density $a$
is at least $(1-1/100)a(1-a)$ and multiplicity is at most $D$.

Greedily choose a crossing edge and exclude both ends and all their
neighbors from future choices. Each choice rules out at most
$2D(D+1)$ crossing edges. This gives an induced crossing matching
of size $\ge c n$ for an absolute $c>0$. Set all other bits to zero.
Selecting each left endpoint according to a word and each right
endpoint according to its complement gives $2^{cn}$ or more
acceptances. On distinct words some cross choice selects both
ends of an edge. A nonnegative cut needs at least $cn$ binary wires
because each boundary value gives only one rectangle. The same
argument works with any partition chosen after seeing the network.

Add terminal leaves to the realizing graph. If a vertex separator
leaves pieces with at most $2n/3$ terminals, make the separator
vertices singleton pieces too. Group pieces into a balanced split,
using one already balanced piece or accumulating smaller ones.
Only edges incident with the separator cross, at most three per vertex.
This argument counts a cut exterior wire by inserting an identity
if needed. For treewidth $w$ such a separator of size $w+1$ exists.
Assign each terminal to one containing bag, choose a weighted centroid
of the decomposition tree, and remove its bag. Connected bag subtrees
ensure the remaining components stay in separate branches. A centroid
exists by moving toward any branch with more than half the mass until
none exists. Thus treewidth and pathwidth are $\Omega(n)$ regardless
of volume. Deleting $k$ edges first adds at most $k$ to the crossing
bound. A feedback vertex set of size $a$ gives width at most $a+1$
by adding it to a forest decomposition. The excess edge count over
a spanning forest bounds the size of such a set by choosing one
endpoint per extra edge.

### 3.2 Planarity, crossings and the unrestricted collapse

For completeness here is the weighted planar separator bound used
here. A connected planar graph with $N$ vertices and nonnegative
vertex masses admits a separator of $O(\sqrt N)$ vertices with each
remaining component of mass at most half. Connect components by
auxiliary edges first if needed. Tiny graphs are immediate.

First suppose it has a rooted spanning tree of height $h$.
Simplify and triangulate by adding edges to a maximal simple planar
supergraph. This preserves the tree. In a plane triangulation the
dual edges complementary to the tree form a tree. There are $F-1$
by Euler, and a separation of the faces with no such dual crossing
would have a nonempty even boundary in the primal tree. Give each
vertex's mass to one incident face and choose a centroid face of
this dual tree. Delete the root paths to its three vertices.
Each branch at that face is separated by the fundamental cycle of
the corresponding nontree edge. Indeed the other cycle edges belong
to the tree, so only that dual edge connects its two sides in the
dual tree. These cycles are entirely deleted, and surviving connected
components can meet faces of only one branch. This costs at most
$3(h+1)$.

For general height use breadth-first layers and a median layer in
mass. Choose one layer strictly below and one strictly above it
within $\lceil\sqrt N\rceil+1$ levels on either side, each of size
at most $\sqrt N$, by averaging. Allow a missing layer just outside
the graph. Delete those two layers. The extreme regions already
have mass at most half each. For the middle, contract the connected
lower prefix through the lower chosen layer to a zero-mass root
(or keep the original root if there was no prefix), and discard
the upper chosen layer and above. The breadth-first paths give
height $O(\sqrt N)$. Apply the preceding argument to middle mass
only, ignoring any contracted root in the final deletion.

Consequently if removing $k$ internal wires gives a planar graph
with $X=0$, or more generally a drawing with $X$ pair crossings,
planarizing by a degree-four vertex at each crossing gives
$$
              cn\le k+O(\sqrt{V+X}),\qquad
              V+X=\Omega((cn-k)_+^2).                              \tag{4}
$$
An original wire crossing the induced split must either have been
removed or have a segment touching the separator. Draw terminal
leaves locally. For the upper bound test the $O(n)$ edge clauses by
a linear circuit and use (2). A generic straight-line drawing has
$O(n^2)$ crossings. At a crossing use a planar two-track swap by
three XOR updates alternating tracks, copying the unchanged bit
in each update. This is a bijective crossing relation with a unique
internal trace, even if the ambient network is cyclic. Thus planar
unit volume is $\Theta(n^2)$ and remains so for $k\le cn/2$.
Allowing $C n$ shortcuts suffices for $O(n)$ volume by designating
all internal wires of the original linear graph. In fact designating
all but $r$ of its $E$ internal wires gives an $O(n+r^2)$ upper
bound by drawing those $r$ first. Exterior stubs may always be kept
local. No single shortcut threshold coefficient is proved between
$c/2$ and $C$. The order $k=\Theta(n)$ is sharp for escape.

For a prescribed two-shore placement equality of $m$ bit pairs
across the shores gives the exact residual requirement $(m-k)_+$
ordinary crossing wires, by the diagonal fooling set and $m$
independent transmissions. This placement argument disappears when
the legs may move. In the expander example the high-width case
actually occurs for the small circuit. A dichotomy giving only
high width on that branch cannot amplify (4) to unrestricted
superlinear volume.

## 4. Which ambiguity hypotheses matter?

### 4.1 Three first attempts

Throughout this section use the path form of 24B §3. Each guessed
string gives a deterministic test and binary entry selectors. Enabled
paths have weights $\prod_{i=1}^k z_i^{e_i}$ with $z_i>0$ and
$e_i\in\{0,1\}$. Repeated factors may be given separate indices.
In the oracle version only this Boolean part has oracle gates, and
lengths are charged. The advice, including the positive factors, is
designated separately at each length.

* **LP thinning.** With one common variable per name, put one row for
  every $D$-subset of $R>D$ names, requiring weight one in that row.
  Subtract rows differing by an exchange to see that all masses are
  $1/D$. The unique point has full support. This refutes a shared
  reweighting shortcut only. The all-YES function is trivial.
* **Isolation.** For all pairs of three or more names a fixed selected
  bucket cannot pick exactly one member in every pair. A family of
  buckets can isolate in some bucket without identifying a canonical
  successful one. Guessing the bucket can multiply acceptances.
* **Estimation.** Flat $D$-path examples have residual-to-last-weight
  ratio $D-j$ after $j$ terms. Thus the $1/8$ stopping rule of 26B
  needs $D$ terms. Ordinary approximate counting with zero on NO
  lands in FewP with advice by 24B §3.2. It does not itself implement
  exact weights or a unique accepting certificate.

The following argument allows entirely different verifiers and
arbitrary real coefficients. It strengthens the oracle consequence
obtained simply by combining 23B §1.3 with 26B §5.

### 4.2 Calibration by few input names

**Lemma.** For a fixed path skeleton with $k$ positive parameters and
any fixed actual oracle and input length on which it computes Boolean
values, there are $O(k\log(k+2))$ YES inputs whose complete path
lists suffice to recognize complete lists on **all** YES inputs,
using only algebraic tests on the skeleton and the listed paths.
No efficiency of these algebraic tests is asserted. In particular
the list of *input names* costs polynomially many bits even at huge
ambiguity.

Let $D=8(k+1)$ and $h_d(W)$ be the dimension of the restrictions
to $W\subseteq\mathbb R_{>0}^k$ of polynomials of individual degrees
at most $d$. Use the zero-dimensional convention $h_d(\varnothing)=0$.
For every such $W$,
$$
       h_{D-1}(W)\ge (D/(D+1))^k h_D(W)\ge (7/8)h_D(W).
$$
To see this, order by one exponent at a time
and take the span of the remaining variables as coefficient space.
The increases from successive powers of $z_i$ are nonincreasing.
Multiplication by $z_i$ takes each preceding layer onto the next
modulo preceding powers, so gives a surjection on the corresponding
quotients. Removing the top power thus retains at least $D/(D+1)$
of the dimension. Apply this one coordinate at a time with the
other current bounds held fixed.

For any list $L$ write $Z_L$ for the equation that its path
monomials sum to one. Start $W$ at the positive orthant. Whenever
an actual complete YES list has
$h_D(W\cap Z_L)\le(3/4)h_D(W)$, record that input and intersect
$W$ with $Z_L$. The true weights always remain. The starting
dimension is at most $(D+1)^k$, proving the stated bound on the
number recorded. At termination accept a nonempty sorted list of
distinct enabled paths precisely when
$$
                   h_D(W\cap Z_L)>(3/4)h_D(W).                    \tag{5}
$$
Every full YES list passes. For a proper sublist $J$ its equation
is disjoint from the full equation on the positive orthant.
Multiplication by the polynomial for $Z_J$ takes independent
degree-$(D-1)$ restrictions on $W\cap Z_L$ to polynomials independent
there and zero on $W\cap Z_J$. Hence
$$
 h_D(W)\ge h_D(W\cap Z_J)+h_{D-1}(W\cap Z_L).
$$
The last term exceeds $(7/8)(3/4)h_D(W)$, which precludes (5) for
$J$. There cannot be a nonempty enabled list on a NO input.
The test is used as a fixed mathematical predicate once its defining
equations are fixed. No real parameters need be guessed for it.

### 4.3 A local obstruction for uniquely accepted marked rows

Use $N=2^n$ input rows. Each has $U=N^8$ cells, and independently is
empty or a uniform $K=N^4$ subset with equal probabilities. Test
nonemptiness. We need the following version of the 23B trigger argument.
For arbitrary fixed outside data, any nondeterministic test making
at most $N$ adaptive row probes per path fails the exact zero/one
accepting-count requirement with probability at least $1/100$
eventually. It can have arbitrary finite computation between probes.

Otherwise empty passes. Each accepting transcript, including its
guess, needs a nonempty positive set $P$ and a disjoint negative
set $Q$ with $|P|+|Q|\le N$. Ignore inconsistent transcripts.
Call presence of $P$ a trigger. On a uniform $K$-set $S$ some
trigger occurs with probability greater than $0.98$.
Use independent marks $R$ of density
$p=(1-\delta)K/U$, $\delta=N^{-3/2}$, coupled by taking initial
segments of a random ordering of cells of the appropriate sizes.
Except for probability $1/(\delta^2 K)$ by Chebyshev,
$(1-2\delta)K\le |R|\le K$. A selected trigger in $S$ then survives
in $R$ except for probability at most $2N\delta$. Thus no trigger
on $R$ has probability below $0.03$ eventually.

Greedily take a first group of transcripts until the chance of a
trigger in the group reaches $1/2$. It is at most $1/2+p$ by the
nonempty positives. No trigger in the remaining group has probability
at most $0.03/(1/2-p)$, by positive correlation of decreasing events.
The two groups trigger together with probability at least $1/4$.
These product-measure correlations follow by conditioning on the
last bit and induction, since covariance of conditional means is
$p(1-p)$ times the product of increments. Opposite monotonicities
give negative correlation.

In each group take its first triggered transcript. Conditional on
that choice, earlier failures are decreasing events on the bits
outside its positive set. Thus its negatives are hit with probability
at most $Np$, without conditioning on the other group. When filling
$R$ up to $S$, each such set incurs risk at most $NK/(U-K)$.
Subtracting both groups' losses and the size tail leaves probability
greater than $0.02$ of two true transcripts on $S$. They have
different guesses because the part after the guess is deterministic.
This contradicts the assumed error. The calculation only uses probe
bounds, so (5) is admissible in this argument.

### 4.4 Near-exponential required ambiguity against advice

**Theorem.** One oracle $A$ admits a language given by a flat rational
system with $2^{4n}$ paths on YES, for which every positive real
system of description and per-path resources at most $s=n^a$,
$a\ge1$, computing the language has more than
$$
                     B=\left\lfloor N/s^{10}\right\rfloor
$$
enabled paths on some input at arbitrarily large lengths. Include the
number of positive factors in the resource bound, and count all
Boolean advice in the description. Polynomial changes of encoding
just change $a$. Consequently the same oracle separates the
unrestricted rational class even from the union of all polynomial
ambiguity real systems.

Use distinct oracle rows indexed by an $n$-bit input and an $8n$-bit
cell index, with length determined by the tag and $n$. Guess a cell,
test its mark, and give the path weight $1/K$. This is a polynomial-bit
dyadic verifier. At a fresh length use the row distribution above,
fixing all other oracle data available to the test. Consider one
Boolean skeleton of length at most $s$ with any actual choice of
weights witnessing success and ambiguity $\le B$ everywhere.
If there is a choice, pick one calibration list of at most
$L=O(s\log(s+2))$ names. All paths on a calibration input together
read at most $sB$ rows.

Independently sample a uniform batch $I$ of $b_0=\lfloor s^5\rfloor$
distinct inputs. For a given skeleton and proposed list of calibration
names, compute **all** calibration paths discarding any path just
before it reads any batch row. These data use only outside rows.
Form (5) from the surviving equations. On each batch input guess a
sorted nonempty list of at most $B$ distinct enabled paths, with
canonical padding, and discard paths of the verifier that touch any
other batch row. Apply (5). This makes at most $sB\le N$ own-row
queries per guessed list. On arbitrary bad calibration data use this
same rule even if $W$ is empty.

Conditional on the batch and outside data, the tests are independent,
each with failure probability at least $\epsilon=1/100$. Thus the chance
of at most $\epsilon b_0/2$ failures is at most
$2^{\epsilon b_0/2}(1-\epsilon/2)^{b_0}=\exp(-\Omega(b_0))$
by taking the moment of two to the negative failure count.
Conversely on any successful full instance, the chosen calibration
paths are intact with probability at least
$1-LsB b_0/N=1-o(1)$. Discarding cannot create paths. For a selected
input the probability of losing any of its own enabled paths to
other selected rows is at most $sB(b_0-1)/(N-1)$, conditional on
selection. Thus by Markov, with probability at least $1/2$ both
calibration is intact and at most $\epsilon b_0/2$ inputs lose paths.
Every intact test has its required exact count, by the lemma.
This reasoning selects the calibration names before sampling $I$.

Union over fewer than $2^{s+1}$ skeletons and at most
$(N+1)^L$ calibration lists. The product bound absorbs both factors
and the factor two from batch selection. In particular some block
defeats every bounded system simultaneously, without a union over
real coefficients. Freeze through the maximum query length, filling
unrelated future rows empty if necessary. Cycle through exponents
at fresh lengths, each infinitely often. This constructs one oracle.
The same proof works if the complete list on each YES can be taken
from a **known** restricted path class which itself still gives exact
normalization. An arbitrary successful prefix with unknown tail
does not meet that condition.

### 4.5 Ordinary and relativized boundaries

At ambiguity one replace every positive entry by one on the same
graph. Every specified YES keeps its one assignment, and every
specified NO keeps none. The constrained real and rational minima
therefore equal $v_U$ exactly. For polynomial ambiguity the 26B §5
complete-prefix construction applies over arbitrary reals with
polynomial overhead. It also relativizes since the path predicate
and selectors can be called for each of the polynomially many
guessed paths. Both classes at polynomial ambiguity equal
$\mathrm{UP/poly}$ under the path convention. This does not assert
equal minima at ambiguity two. At unrestricted ambiguity 24B's
approximation and thinning still put the real class inside
$\mathrm{FewP/poly}$, also relative to an oracle. That containment
and an exact unit simulation have different consequences. Section
4.4 excludes a relativizing proof of the latter even for dyadic
input weights. It leaves ordinary equality and the unrestricted
ordinary real versus rational question unresolved.

## 5. Removing the query-length cap at level two

### 5.1 Statement and coding oracle

**Theorem.** For each fixed integer $a\ge1$ there is an oracle $O$
with $\mathrm{NP}^O=\mathrm{UP}^O$ and a language in $\Sigma_2^{p,O}$
outside $\Pi_2^{p,O}$ even with up to $\lfloor a\log n\rfloor$
advice bits. Time, query length and both quantified lengths have
arbitrary polynomial exponents. In particular the unadvised second
level separates. We do not get the full advice quantifier of 26B's
query-capped result.

Use the hidden-address format of 26B §6. Take an integer $D>a+3$.
Use free oracle cells $0xbz$ with three equally long strings of
length $n\ge1$. For the language on $x$ ask whether
$$
                   \exists b\ \forall z\quad O(0xbz)=0.
$$
The empty input is false. A code query consists of tag one, a
description $C$ of length $\ell\ge1$ and an $\ell^D$-bit address.
The total length determines $\ell$. Each row has one raw address.
Its only possible mark is there, and it is present iff the existential
oracle circuit $C$ accepts some guess. Invalid rows are zero.
Use explicitly listed gates with padding that bounds gate count,
guess length, query lengths and total query cost by $\ell$, counting
at least one per query. All malformed strings return zero.
Construction is by increasing length. Activity depends only on
shorter actual answers. Guessing the unique address decides circuit
existence unambiguously. Every polynomial-time nondeterministic
oracle computation has polynomial-time uniform unrollings into these
circuits, by recording configurations and guesses, evaluating each
possible query length at each step and selecting the actual answer.
This gives the claimed equality for every assignment of free data and
raw addresses.

Diagonalize at fresh lengths against clocked predicates
$\forall u\,\exists v\,P^O(x,u,v)$ with designated advice of the
stated size. At one stage fix a polynomial bound $s=n^c$, $c\ge2$,
large enough for all local costs on every history, with earlier
stages frozen through length less than $L=3n+1$. Increase $c$ as
needed for that machine. Fix all non-target free data through $s$
and all still unfixed raw addresses of rows with $\ell<L$ through
$s$. These code rows cannot depend on this block. Draw the remaining
raw addresses through $s$ independently and uniformly. There are
no previously fixed raw addresses among them.

There are two failed approaches. Switching every syntactic code layer
uses up target levels. Using one list for all $u$ fails even for
duplicate rows. A universal string can give both a row name and its
raw address, and the matrix can require a zero answer. In a world
with exponentially many inactive copies of a test of a single zero
cell, every one of the copies needs an exception in a simulation
that aborts at unproved matches. We use different lists for each
fixed existential test $F=\exists v\,P^O(x,u,v)$ and require each
list to work across a finite common family of worlds. The delicate
point is that changing the free world can make a previously inactive
address visible.

### 5.2 The finite family and address bands

Write $M=2^n$, $p=2^{-\lfloor n/3\rfloor}$. Independently in each
row $(x,b)$ choose a uniform singleton position and an independent
live flag of probability $p$. Fixed rows keep their singleton.
A live row can keep it or become empty. A live variable records
emptiness. With probability tending to one every $x$ has at least
$K=\lfloor pM/2\rfloor$ live rows, by the bound
$2^{pM/2}(1-p/2)^M$ on a lower tail via the negative binary moment,
and a union over $M$ inputs.

Include in $\mathcal W$ the world with no deletions and **all** worlds
obtained by deleting up to $B=2n^a$ live singletons, at most one
per input $x$. Then $\log|\mathcal W|\le O(Bn)=o(L^D)$.
This family is fixed before the raw addresses for the following
estimate. For the later switching estimate we will reverse the
conditioning. The draws are independent.

Put the long rows ($\ell\ge L$) in bands
$$
              L^{D^i}\le\ell<L^{D^{i+1}},\qquad i=0,1,\ldots
$$
through query length $s$. A circuit in a band cannot query its own
or any higher band since a query to its band costs at least
$1+L^{D^i}+L^{D^{i+1}}$. There are only constantly many bands for
fixed $c,D$. All constants in the polynomial bounds below may depend
on these exponents.

### 5.3 How to expose one band

Process bands from highest to lowest. A set $H$ of already processed
row names is kept for one $F$. Test their activities in increasing
length, then test $F$. A call to one of these tests is existential.
Use the following transcript rules inside a test, including within
any proofs it requests.

* Unprocessed rows, free cells and short rows are queried literally.
* In processed bands answer zero at off-address queries. At a match
  in $H$ use the previously computed activity. For any other matched
  processed row require a positive proof of activity, returning one
  if supplied and aborting the path otherwise. Invalid rows can
  always be answered zero.

Guess bits, answer bits and nested positive proofs constitute a
transcript. Use a fixed order on their complete descriptions,
independent of all raw addresses. The first feasible accepting
transcript is called selected. The rule is sound for ordinary
acceptance by induction on query length whenever the consulted
$H$ answers are correct. Each test uses at most $2s$ oracle queries
along one transcript including nesting. The sum of child costs
is at most half its parent budget because
$\ell/(1+\ell+\ell^D)<1/2$. For a fixed setting of earlier $H$
answers the same syntactic bound holds on hypothetical data.
Access to an earlier answer counts as one operation here.
Before any bands are processed the tests are exact.

Inductively suppose these tests give the actual activities of $H$
and the correct value of $F$ throughout $\mathcal W$. In the current
band collect all distinct names on which some selected transcript,
in some world and some successful test, queries the actual raw
address of an **inactive** row. Add these names to $H$. Their own
activities use only lower bands, so are exact at this point.
Previously selected proofs survive. Every other newly processed
match in them that needs a one has an ordinary positive proof from
lower bands, and every necessary matched zero has been added.
Off-address queries are unchanged. The same soundness induction
gives exactness on all worlds after the step. This does not require
preservation of earlier lexicographic choices from one band to the
next.

### 5.4 Why few names are added

Here is the compression argument. It uses the full selected proof
of **every successful earlier test** in a chosen world. Using only
the top proof could lose a needed positive dependency. Nor can
one assume selected proofs are independent of raw addresses just
because they did not read those addresses.

Fix the band, $F$ and a proposed $H$ of at most $R$ names in higher
bands. Fix all raw addresses outside the band, and all worlds.
The simulation of §5.3 is now a definite procedure for every filling
of the band. Even if $H$ is a bad proposal, run its tests in order
with the answers they actually compute in this procedure. Unprocessed
lower data are fixed. Current band activity in each world is fixed
independently of its raw addresses. Larger processed rows outside
$H$ use transcript proofs, never an implicit lookup of their actual
activity.

For each collected name choose one witnessing world. Draw a directed
edge to each other collected name read **positively** in that band
by any selected proof in this world across all $|H|+1$ tests.
The outdegree is at most $P=2s(R+1)$. There are no self edges since
the witnessed row is inactive. Among $m$ collected names there is
an independent set of size at least $m/(2P+1)$. Every induced
undirected subgraph has average degree at most $2P$, so repeatedly
keep a minimum-degree vertex and discard its neighbors.

Take $r$ of the independent names and suppose their raw addresses
are erased. The decoder knows the erased names and all remaining
addresses. To simulate a missing row return zero in every world,
even where it would be active. It suffices to prove that, with
any nonempty subset still missing, the simulations across
$\mathcal W$ contain a negative query on a missing row at its true
address. Such a query can be specified by a world, a test index
and a position in its selected transcript. This restores one
address. Repeat, using no record of the original proofs.

Indeed take the witnessing world of any still missing name. In
this world **none** of the original selected proofs used a positive
answer on any missing name. Compare the simulated sequence of
answers for $H$ and $F$ with its original sequence.

1. If some answer changes, take the first. All earlier answers
   agree. A true answer cannot become false, because its selected
   proof survives deletion of marks. Hence a formerly false answer
   became true. Its new selected proof was infeasible before. The
   only changed literal that can explain this is a negative query
   to an erased row at its actual mark. This provides a recovery.
2. Otherwise all original selected proofs survive. Any changed
   selection is earlier in the fixed order and was originally
   infeasible. The same negative query argument applies. If none
   changed, the original witnessed match itself is in the simulation.

In this comparison the transcript specifies all responses, also on
adaptive paths. Earlier answers are held equal when a proof is
compared. Other processed matches have fixed raw addresses and
require explicit proofs within the transcript. Thus no hidden
change in a longer oracle row is being treated as constant.
This last point is essential to the erasure argument.

For any fixed set of $r$ missing names of lengths $\ell_j$, after
conditioning on its complement, there are at most
$(|\mathcal W|P)^r$ fillings with the recovery property. Each record
decodes at most one filling. The conditional probability is bounded
by this count divided by $2^{\sum_j\ell_j^D}$. Union over ordered
name choices, even allowing repetitions in the numerical sum, to
obtain
$$
       \Pr[m\ge (2P+1)r]\le
       \left(|\mathcal W|P\sum_{\ell=L}^{s}2^{\ell-\ell^D}\right)^r
       \le 2^{-r L^D/2}                                           \tag{6}
$$
eventually for polynomial $R$. The comparison uses only the abstract
tests for fixed $H$. It does not condition on that set having been
chosen correctly.

Start with $R=0$. At each band take
$r=\lceil s^3(R+1)\rceil$ and replace $R$ by $R+(2P+1)r$ for the
next bound. This stays polynomial because there are constantly many
bands. At a step there are $2^{O(s(R+1))}$ choices of the list,
input, universal string and advice. Hence (6) works simultaneously
with probability tending to one, by a union over all proposals at
each band, including the ones chosen adaptively. The resulting
list for each $F$ is valid on **every** world of the family.

### 5.5 One switch, regardless of the number of bands

Now condition only on the raw addresses and fixed background,
without imposing the event from §5.4. For every final list within
the bound, every test and every assignment of its earlier list
answers, the completely expanded test is a fixed DNF on the free
block of width at most $w=2s$. Enumerate all accepting transcripts
and retain their signed free literals. This also describes answers
to off-address queries and aborts since raw addresses are fixed.
There are $2^{\mathrm{poly}(n)}$ formulas to switch, with no need to
count their terms. Taking **all** list-answer assignments here is
important because the final lists can depend on the projection.

For clarity the one-round switching estimate of 26B §6.3 is
$$
   \Pr[\text{canonical depth}\ge t]
       \le\sum_{j=t}^{t+w-1}
                \left(\frac{4w(w+1)p}{1-p}\right)^j.               \tag{7}
$$
Choose each singleton by a uniform subset of $w+1$ cells then a
uniform index in it. Condition on the subsets. For unanswered live
rows regard every address in the subset or empty as possible.
Take the first possible term, stopping if none or if forced true.
Query as one batch all its relevant unanswered live rows, in literal
order, using the actual address and answer on each. For a canonical
long path stop on finishing the batch that reaches $t$ queries.
Turn each queried row into a fixed singleton satisfying the selected
term locally, possible since at most $w$ negatives are present.
Record a literal position, old address index, answer and batch-end
bit for each row. The decoder finds the first possible term again,
restoring previous batches temporarily to their path answers.
Previously impossible terms remain impossible under further
restriction. The chosen term is still possible and later changes
cannot affect it. Recorded positions therefore recover the batch.
The map is injective at each total $j$, with $(4w(w+1))^j$
records and probability ratio $(p/(1-p))^j$. This proves (7).

Take $t=2^{\lfloor n/12\rfloor}$. The union bound over all formulas
tends to zero. By adding the exceptional probabilities from the
two different conditionings and the live-count test, fix common
data for which everything holds. For each $F$ pick one valid list.
Running its switched tests in order gives a decision tree of depth
at most $T=(R+1)t$ for its value throughout $\mathcal W$. The
procedure is fixed across worlds. This conclusion makes no claim
that one short list works across universal strings.

### 5.6 Final adversary and the advice boundary

Without advice start at the undeleted world. If the machine is
already wrong, use this world. Otherwise on any input it rejects,
fix one universal choice yielding a false existential test. The
decision path uses at most $T<K$ live rows. Delete the mark of an
untested live row at that input. This changes the target to one
while the same universal choice still rejects.

For the stated advice bound there are fewer than or equal to $B$
strings, including shorter ones. Start undeleted. While some string
is correct on every input at the current world, take it and a fresh
input whose target is zero. Preserve a false existential path as
above. Add all its queried variables to a protected set, and choose
the deletion on that input outside the entire protected set.
At most $BT<K$ variables are protected and $B<M$ inputs are used.
This advice string is now permanently wrong on a YES input. After
at most $B$ iterations no string works. Every world used belongs
to $\mathcal W$. Freeze the resulting data through $s$ and continue
at a larger fresh length. Enumerating machines and polynomial clocks
gives the theorem. No cap on their polynomial query exponents is
needed, since each stage absorbs its own finite number of bands.

There is a sharp warning against extending the last step on this
family of worlds. Given the **number** $j\le B$ of deletions,
a CNF on each input can test that at most $j-1$ deletions occurred
on other inputs, by forbidding every $j$-tuple of other deleted rows.
For $j=0$ use constant false. This computes the target throughout
that count layer by clauses of width at most $B$. It takes only
$\lceil\log(B+1)\rceil$ bits to supply the count. This countermodel
concerns the switched formulas on sparse worlds. It is not a uniform
algorithm on the original oracle. Enlarging the family to permit
exponentially many arbitrary deletions loses the address saving in
(6). Also, the lists here depend on the free projection, so treating
the assembled outer formulas as fixed before further switches would
need another argument. These are the gaps to arbitrary polynomial
advice and all higher alternations.

## 6. Reproduction and limits

Run from the repository root.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -W error -B rhofloor/sketches/blueprints/seam_27b_unit_trivalent_natural_join_and_superlinear_volume/probe_seam27b.py)
~~~

The probe uses only the Python standard library. It checks assertions,
the warning filter, bytecode setting, address space, CPU affinity
and niceness. All numerical proof checks use integers or fractions.
Seeded instances are controls for the algebraic and combinatorial
steps. The asymptotic claims are the arguments above. No finite
test decides an infinite class inclusion or verifies all graphs.

| Part | Scope of the finite check |
|---|---|
| Pair queries | 10,668 ordered candidate and answer tests through alphabet size 64 in the exact power-of-two cyclotomic quotient. All 32,640 pairs of four-symbol words of length four conflict. Seed 27001 checks 30 actual products and 15 modular cases through 65,536 bits, including the exceptional residue and signed wrap. |
| Translations and gluing | All ternary predicates by cofactors, all two-gate XOR-free obstructions, degree counts, 65,536 two-site joins, and 500 cyclic supports with seed 27002. The five-input full pair-test extension retains the zero tuple at every vertex after deleting zero. |
| Peeling | All disjoint nonempty binary slice pairs. Just two ordered pairs resist both pins. Coordinate sections of Vandermonde codes of lengths 7, 12 and 16, exhaustive at seven, total 2,011. One two-component XOR residual. All six small deterministic circuit controls evaluated on every word. |
| Topology | All 182 balanced cuts of the three-cube, induced-matching cross tests, the crossing swap and the prescribed-shore count. The small graph tests the matching argument, not asymptotic expansion. |
| Calibration | Common buckets and unique positive LP points on finite examples. Exact rational evaluation ranks on a grid and 472 candidate sublists. Dimension truncation on all downsets of a five-by-five box. |
| Local and batch estimates | All 5,460 pairs of two-trigger groups on four biased cells, conditional negative risks, filling bounds and 240 subset-sampling controls. |
| Hidden addresses | Seed 27107. 5,291 decodings with four rows and three addresses, including 329 changes in answer vectors and 647 changes to earlier proofs without answer changes. Six downstream changes occur with an earlier answer change. Seed 27113 checks 6,400 recursive list stages against literal oracle evaluation. |
| Projection | Seed 27008. Exact evaluation on every completion of the tested three-row restrictions, with 2,319, 1,098 and 177 inverse records at the three thresholds. |
| Final adversary | Seed 27013. 600 protected failures, 1,215 count-advice cells, and independent extraction on all 4,096 directed loopless graphs on four vertices. The conservative $BT<K$ scale test at $c=100$ fails at $n=2^{16}$ and passes at $2^{20},2^{24}$ for the three tested advice constants. This is an eventual bound. |

The main unresolved steps are to choose hard words efficiently
and deterministically in §1 or find a fixed-domain substitute,
to exceed the linear peeling bound on a deterministic explicit
family, to remove relativization in §4, and to handle dense free
worlds or more alternations in §5. In particular the sampled promise
result does not furnish a deterministic explicit superlinear circuit
lower bound in P.
