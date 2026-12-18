# Seam 31B · Sparse changes, three-trace gluing and stationary witnesses

## Verdict

There are three unconditional results with different restrictions. None
settles unrestricted superlinear size for an explicit polynomial-time
predicate, SAT outside polynomial positive volume, or P versus NP.

* **Cyclic shift, sparse changes.** A support realization whose wires
  have bounded average certificate cost after $n^{1-\epsilon}$ common
  advice bits needs $\Omega_\epsilon(n\log n)$ volume. The advice may
  be any function of the entire data word. A more general bound includes
  a Fourier energy term and errors. The proof resamples many coordinates
  together inside an advice fiber. A second proof extracts disjoint
  paths when a large part of each slice has local 2-CNF supports.
  It tolerates up to $(1-\epsilon)n$ arbitrary exceptional tables
  on average after the controls are fixed.
* **Cyclic shift, gluing three traces.** The change of local linear
  spaces across the selector cube costs $\Omega(n\log n)$ in total,
  averaged over the starting selector, if the joint entropy left outside
  the spaces is sufficiently small. Bounded average change per table
  then implies superlinear volume. Data mixing can be arbitrarily dense.
  A linear-size coding construction defeats a universal small-entropy
  premise. A separate Fourier example defeats charging every program
  change to a fresh table.
* **3-SAT, local stationarity.** If a trace declares a satisfying
  assignment and its distribution is stationary under random legal
  one-bit flips, certain polynomial-cost normalizations are impossible.
  In particular, with arbitrary nonnegative real tables, polynomial
  bit length for the **conditional** trace probabilities given a
  witness forces volume
  $2^{\Omega(N/\log N)}$ along a sequence of input lengths $N$.
  Another version allows irrational conditional probabilities and
  exponentially many traces per witness. It controls the size of
  connected pieces left after fixing the witness. Stationarity is
  extra structure. Bare decision has no such obligation.

All three proofs are independent of a network coding conjecture and of
external lower bound inputs. The [finite verifier](probe_seam31b.py)
tests the constructions and failure modes. It does not prove the
asymptotic statements.

## 0. Model and hypotheses checked

Each table has at most three binary ports. Internal wires pair ports,
exterior wires have one table endpoint, and volume $V$ counts all tables
and all wires. A trace specifies all internal bits. Sum its product of
entries over traces. Nonnegative tables realizing a total Boolean bit
give exactly its support by existential join. Unit tables with entries
in $\{0,1\}$ have one accepting trace on YES. A positive realization
can have many traces whose weights sum to one. Use base-two logarithms.

Write $n=2^d$ for the data length in the first two attacks,
$P_s x$ for rotation sending $i$ to $i+s\bmod n$, and
$$
 F(s,x,y)=[y=P_s x].
$$
There are $2n+d$ exterior bits. The graph contains an extra leaf at
each exterior end when measuring distances. The degree bound is three.
A deterministic binary circuit becomes a unit join by imposing gate
equations, copying repeated reads with equality trees and checking the
output. A multi-output circuit can instead check each output against
the corresponding exterior bit. Either compilation costs $O(S+n+d)$.
Consequently an unrestricted superlinear result here would transfer
to full-basis circuits. A restriction on the compiled trace needs a
separate proof before it transfers.

### Which prior statements apply

[Track 76](../../../RhoFloor/Frontier/Track76.lean) includes
[relational splicing](../../../RhoFloor/Frontier/Track76Gluing.lean)
and the two-transform shift construction. The explicit all-pairs
implication is [Track 77, product_afkl_log](../../../RhoFloor/Frontier/Track77Product.lean).
It takes a common causal order and a rate comparison for bounded-degree
product protocols. Parallelizing rotations gives independent data at
all ordered pairs. A cyclic existential join need not supply the
causal order. The [cluster gluing identity](../../../RhoFloor/Frontier/Track85Cluster.lean)
in [Track 85](../../../RhoFloor/Frontier/Track85.lean) has a linear
hypothesis. The [operational histories](../../../RhoFloor/Frontier/Track92Causal.lean)
in [Track 92](../../../RhoFloor/Frontier/Track92.lean) charge actual
transmissions. Neither hypothesis follows just by assigning nonnegative
entries to tables. The girth and latency conditions in the special
bounds also need justification.

Seam 28B §1 bounds the information in a single transition by the log of
the number of accepted words. A circuit graph can have large layout
width even with few exterior bits. The relevant ceiling is on what
counting those words can demand. The arguments below use changes of
whole traces, translations of three legal assignments, and exact
arithmetic across many different instances.

[Track 109](../../../RhoFloor/Frontier/Track109.lean) and its
[proof draft, §§1–2](../../frontier_tracks/track109_seam23b_nonneg_volume_n_closure_and_lower_bounds/PROOF_DRAFT.md)
distinguish designated advice and oracle constructions. In particular
the OR, XOR and complement separations used for hostile tests are
**relativized**. Ordinary nonclosure would already have major
consequences. Section 3 keeps that distinction.

## 1. Sparse resampling under a common observation

### 1.1 A metric inequality without causality

Select any one accepting trace $T_s(x)$ for every $x,s$, including
the exterior values in the trace vector. The tables may be ambiguous.
For $x,x'$ keep just the wires on which the two traces differ. If
$x_i\ne x'_i$, the component of the $x_i$ leaf must contain
$y_{i+s}$. Otherwise switch the two traces on that component.
Every table receives its entire tuple from a legal trace because
all edges leaving the component are equal in the two traces. The
selector stays fixed and the new word violates equality at that
pair. This proves the claim even in the presence of cycles.

For one flipped bit this gives a path. Adding these lengths over
coordinates overcharges a single parity wire by as much as $n$.
Instead use the following experiment. Take uniform independent $s,X$,
choose a uniform $m$-subset $I$ of data positions independently, and
let $Z_s(X)$ have entropy at most $m/4$ on average over $s$. Condition
on
$$
 D=(s,I,X_{\bar I},Z_s(X)).
$$
Draw $X'$ independently from the same conditional law as $X$.
Only coordinates in $I$ can change. Write $M$ for the expected number
of changed wires, counting each wire once per experiment. For
$1\le m\le n/512$ put $r=\lfloor\log_4(n/(128m))\rfloor$. Then
$$
                         M \ \ge\ mr/32 .                         \tag{1}
$$

Indeed, $H(X_I\mid D)\ge 3m/4$. For each coordinate in $I$ take its
conditional probability $q$ of one. The sum of expected binary
entropies is at least $3m/4$ by subadditivity, indexing $I$ in sorted
order. Outside $[1/16,15/16]$ the entropy is below $1/2$, as follows
from $16^{16}<2^8 15^{15}$. Thus on average at least $m/2$ positions
are in the interval. There the chance of a change is $2q(1-q)\ge
15/128$. The expected number changed is at least $15m/256$.

Discard an index of $I$ when its mate is at distance below $r$ or
another selected source is at distance below $2r$. A ball of radius
strictly below $a$ about a leaf has at most $2^a$ vertices. The mate
is uniform for each fixed source, and conditional on selecting that
source the other sources are a simple sample. The expected number
discarded is at most
$$
 m\left(2^r/n + 4^r(m-1)/(n-1)\right)\le m/64 .
$$
No independence from the change event is needed. For each surviving
changed source take the first $r$ edges of a simple changed path to
its mate. Two such prefixes sharing an edge would put their sources
at distance at most $2r-1$. These charges are disjoint, proving (1).

This is a family of necessary inequalities on one common trace map
at every scale, including after conditioning on arbitrary short global
information. Adding the right sides across experiments for free would
be invalid.

### 1.2 Upper pricing by local certificates and Fourier energy

For each wire $e$ allow a statistic $W_{s,e}(X)$ with any finite
alphabet, and a predictor for the wire. At each $s,x$ the predictor
value has a certificate $A_e(s,x)$ of data coordinates. This means
that the value is fixed among all words with the same $s,Z,W_{s,e}$
and the same bits on $A_e$. The certificate can depend on $x$.
Constants are allowed for $W$ or for $Z$. The predictor can err with
probability $\eta_e$ under uniform $s,X$. Set
$$
 C=\sum_e\mathbb E|A_e|,\qquad E=\sum_e\eta_e .
$$
For each $s,e$ expand the indicator $f_a=[W_{s,e}=a]$ in the
orthonormal parity basis on the uniform cube, with coefficients
$\widehat f_a(J)=\mathbb E f_a(X)(-1)^{\sum_{i\in J}X_i}$. Define
$$
 L_m=\mathbb E_s\sum_{e,a,J}\widehat f_a(J)^2
           \left(1-\frac{\binom{n-|J|}{m}}{\binom nm}\right).
$$
The upper bound paired with (1) is
$$
                  mr/32\ \le\ M\ \le\ 2E+(m/n)C+L_m .             \tag{2}
$$

Both endpoints have the same marginal law. Outside errors and
statistic changes a wire can differ only if $I$ meets its certificate
at $X$. The union bound gives the middle term. For a statistic the
conditional disagreement is one minus the sum of squared conditional
probabilities. Conditioning additionally on $Z$ can only reduce its
average, by convexity. Without $Z$, averaging a parity over the
resampled coordinates kills it exactly when its index meets $I$.
Squaring the conditional means, using orthogonality, and taking
the complement gives $L_m$. The union bound also gives
$L_m\le(m/n)L$ where $L$ replaces the parenthesis by $|J|$.
For a bit-valued statistic $L$ charges half its usual total influence.

**Consequence.** With $E=0$, $C+L\le kV$ and $H(Z\mid s)\le b$,
choose $m=\max(1,\lceil4b\rceil)$ in range. Then
$$
 V\ \ge\ \frac{n}{32k}
        \left\lfloor\log_4\frac{n}{128m}\right\rfloor .          \tag{3}
$$
For $b\le n^{1-\epsilon}$ and fixed $\epsilon>0$ this is
$\Omega_\epsilon(n\log n/k)$, hence superlinear for $k=o(\log n)$.
For $b=n/\log^c n$ with fixed $c>0$ and bounded $k$ it is
$\Omega(n\log\log n)$. The same orders follow when $2E\le mr/64$.
The estimate concerns average costs across all wires and settings.
There is no depth, girth, temporal order, routing or planarity
restriction.

For example, arbitrary Boolean functions of the shared summaries
and $k$ wire-specific data bits qualify. Decision trees may take
different paths on different inputs. In a binary affine slice the
wire-by-data matrix may equal a matrix of rank at most $b$ plus one
with at most $kV$ nonzeros, with the decomposition chosen separately
for each selector. Use the basis evaluations as advice and the
sparse rows as certificates. Even a dense parity copied to a linear
number of places can cost one advice bit. Thus charging the raw
number of dependencies would miss a class covered by (3).

### 1.3 Coding survives unit weights

For two data bits $a,b$ compute $h=a\oplus b$, transmit
$z=h\land\neg c$, and output $(b\oplus z,a\oplus z)$. This gives
identity for $c=0$ and swap for $c=1$. With crossed direct sides,
both intended directed paths in the identity setting use the neck.
In the collapsed graph with links $AC,BC,CD,DE,DF,AF,BE$,
demands $AE,BF$ can nevertheless be routed undirected. Send halves
along $ACBE,AFDE$ and $BCAF,BEDF$. There is no undirected rate gap
certified by this gadget.

For any stride $u$, the local identity
$$
        x'_i=x_i\oplus\big(c\land(x_i\oplus x_{i-u})\big)
$$
implements zero versus $u$ at linear cost. For the half-turn use
the shared neck above. The strides $1,2,\ldots,2^{d-1}$ in powers
of two give a full cyclic shifter with $O(n\log n)$ volume. The
verifier propagates the wired unit tables with the output bank left
free. Every data word and selector has one extension, so every
incorrect output has zero. All intermediate data wires are sparse
for fixed controls. The same compilation applies to any deterministic
XOR code with its Boolean operations and incidences charged. One-pass
local equations with unique solutions also work as unit joins.
An abstract rate statement with arbitrary packet operations need
not supply such a small bit implementation.

Thus exact unit checking allows the coding operation. This construction
does not give a linear all-shifts code. Replicating the two-choice
gadget for a logarithmic number of levels pays for every level.

### 1.4 Extracting disjoint paths from a large 2-CNF restriction

Here is a local sufficient condition independent of the description
cost in (3). Call a relation bijunctive if a conjunction of clauses
of width at most two defines it on its own ports. After fixing $s$,
restrict the support of each table to **any** bijunctive subset.
One may use different restrictions at every setting. Keep the
same physical wires. Suppose the resulting join realizes $M_s>0$
distinct data words. Let $h_s=\log M_s$.

**Packing lemma.** This slice has at least $\lceil h_s\rceil$
edge-disjoint paths between distinct prescribed pairs in the
original graph. For every integer $l\ge1$,
$$
                   V\ge l\big(\mathbb E_s h_s-2^l\big).           \tag{3a}
$$

To prove this, regard wires as Boolean variables in the global
2-CNF, including unit pins for the selector. Each binary clause gives
both contraposed implications and a unit clause gives the implication
from its negation. Discard
constant data bits. Group the others if their columns across all
solutions are equal or complements. If there are $a$ groups, the
data projection has at most $2^a$ words, so $a\ge h_s$.

Pick one $x_i$ per group. There is a directed implication path
from the positive literal of $x_i$ to that of $y_{i+s}$. Here is
the reachability argument. Starting with a solution where the
latter is false, force the former true and all literals reachable
from it true, retaining all unforced variables. This is consistent
since a solution with $x_i$ true exists. An implication with a
newly true antecedent is respected by propagation. One whose
consequent became false also has a false antecedent by contraposition.
All others hold as before. If the target were unreachable this
would contradict support soundness. On any such path, every literal
equals $x_i$ on **all** solutions, since the endpoints agree and
each step is an implication. Paths from different groups cannot
use the same underlying wire even at opposite polarities.

Consecutive wires of a path share a table, so the indicated
physical edges form a connected set between the corresponding
leaves. Extract a simple path within it. Summing the lengths of
these disjoint paths costs at most the number of wires. For a
uniform selector, the expected number of all prescribed pairs at
distance below $l$ is at most $2^l$ by the leaf ball estimate.
This proves (3a), regardless of which groups were chosen.

**Consequences.** Cover the data words at $s$ by $2^{b_s}$ such
restrictions, possibly overlapping. The largest has $h_s\ge n-b_s$.
In particular, one can branch on at most $b_s$ binary pins,
adaptively, as long as every surviving leaf has bijunctive local
supports and all data words remain covered. More generally, take
a uniform word and a label of a restriction that covers it.
It suffices that the entropy of this label is at most $b_s$.
Indeed the average conditional entropy of the word is then at least
$n-b_s$, and some label has at least that much log support.

Pin arbitrary common control values that preserve completeness
at $s$. With $t_s$ remaining non-bijunctive trivalent tables, pin
one port per such table, enumerating the values. Any relation on
the other two bits is bijunctive by forbidding its missing rows.
Thus $b_s\le t_s$. Shared pins can improve the bound. If
$\mathbb E_s b_s\le(1-\epsilon)n$, take $l=\lfloor(\log n)/2\rfloor$
to obtain $\Omega_\epsilon(n\log n)$ volume. Neither the way
the selector was encoded nor the data dependence of the chosen
pin values needs a locality bound. This allows linearly many
exceptions, arbitrary ambiguity and cycles. With no exceptional
tables, controlled equalities suffice to implement each binary
selection in a barrel shifter, using one ternary implication of
equality for each control value. Fanout uses equality trees. Thus
the regime contains an $O(n\log n)$ construction. The probe adds
XOR exceptions and tests the actual implication paths.

There is also a connection to (3). Delete exceptional tables and
observe all their incident bits as $Z$. Fix one baseline solution
of the remaining 2-CNF at $s$. Propagate the pins $x,y,Z$ and keep
unforced baseline values as above. This produces a valid extension
when the pins come from a legal trace. To decide if a given baseline
bit changes, test whether **some** pin literal reaches the opposite
literal. Reachability sets depend only on $s$ and the fixed clauses.
After the $Z$ tests this is an OR of fixed data literals, since
$y=P_s x$. Remove duplicates and simplify complementary pairs.
The unconditional expected number inspected before finding a true
literal or exhausting the list is below two. One may inspect the
data list even if a $Z$ test already succeeds, avoiding any
assumption of conditional uniformity. Thus the average certificate
bound is also available, though (3a) handles larger observations
in this particular case.

### 1.5 What a linear realization would have to do

Equation (2) excludes a linear realization whose **selected traces**
admit the sparse description. It cannot exclude inflating the
sensitivity of trace coordinates by inserting reversible mixers.
For a stronger obstruction, use the linear-size identity verifier
of §2.4 with its extra bit fixed. It contains a good binary
codeword on its wires. Every nonzero data
change flips a linear number of these wires. At the scales of (1)
the conditional experiment has constant probability of a nonzero
change, even after the allowed advice. Thus $M=\Omega(n)$ is
possible on a linear graph with a trivial exterior function.
A useful converse must discard irrelevant changes.

**Missing partial routing lemma.** For some fixed $\gamma>0$, in
every subcubic binary support join realizing a matching of $n$
independent bits, route a subset of at least $\gamma n$ pairs
fractionally at unit demand with maximum undirected wire load
$o(\log n)$, uniformly in the join. Even the version restricted
to $O(n)$ wires would suffice. This asks for neither all pairs
nor constant congestion. Apply the lemma separately at each
selector. At distance threshold $\lfloor(\log n)/2\rfloor$ at
most $\sqrt n$ prescribed pairs are short on average, even if
all are picked. The required average total path length is
$\Omega(n\log n)$, contradicting the proposed congestion in linear
volume. Equation (3a) supplies integral paths in the restricted
case. Section 2.4 explains why a universal proof cannot simply
pass to one large bijunctive restriction of the raw constraints.

## 2. Three-trace translations across all selector levels

### 2.1 Why hierarchical gluing needs fresh information

Even for a triangle, the constraints $u=v,v=w,w\ne u$ have full
one-coordinate projections, and each pair extends to a triple, yet
their join is empty. This distinction concerns consistency of local
choices. Once actual traces exist, gluing along *all* shared ports
is automatic. A second issue is payment. In a binary hierarchy
partitioning the vertices, every wire between leaves is first split
exactly once, at their least common ancestor. Inherited boundary bits
can appear at many descendants. If each child of size $n/2^j$ paid a
fresh proportional amount there would indeed be a linear total at
depth $j$. There is no general reason for this hypothesis. In the
simplest example place opposite ends of every equality wire on opposite
sides at the root. All refinements see the whole original boundary,
with no further first splits. In a support graph the ends can be
attached to binary equality tables with exterior ports.

We instead compare the same local tables in all settings, using two
traces from one setting and a third from another. A change is charged
according to the directions of local translations it disables.

### 2.2 A rank bill with an entropy allowance

One may group tables into disjoint regions in advance, existentially
eliminating internal wires of each region. Each remaining port belongs
to its region, including a copy at each end of an interregion wire.
Let $R_v$ be the resulting support at region $v$. Singleton regions
suffice. Choose a trace map $T_s$ as before. For each $s$ choose
one legal anchor $a_s$ of that setting and binary linear subspaces
$U_{s,v}$ on the local ports satisfying
$$
                      a_{s,v}+U_{s,v}\subseteq R_v .
$$
The spaces need not be maximal. Define the vector of local cosets
and its **joint** conditional cost at a fixed selector by
$$
 Q_t(z)=(z_v+U_{t,v})_v,\qquad
 B_s=H(Q_s(T_s(X))).
$$
This permits correlated residuals, even if the sum of individual
entropies is very large. Define
$$
 D_v(s,t)=\dim U_{s,v}-\dim(U_{s,v}\cap U_{t,v}).
$$
For every ordered pair of different selectors,
$$
 n-\gcd(n,s-t)
   \ \le\ H(Q_t(T_s(X)))
   \le\ B_s+\sum_v D_v(s,t).                                     \tag{4}
$$

**Proof.** Suppose $Q_t(T_s(x))=Q_t(T_s(x'))$. Add both traces
over the binary field to $a_t$. Each local difference is in the
corresponding $U_{t,v}$. Both ends of each shared bit still match.
Each region can be filled, so support soundness applies to the
result. The two occurrences of $s$ cancel. The change in data
is $x+x'$ and the change in output is $P_s(x+x')$. Since the new
selector is $t$, this also equals $P_t(x+x')$. Thus the coset
vector determines $(P_s+P_t)x$. Its rank is $n-\gcd(n,s-t)$
because a fixed word of the relative rotation is constant on each
cycle. The image of a uniform word is uniform on the image space.
This proves the lower bound. Given the $s$-coset, the $t$-coset at
one region has at most $2^{D_v(s,t)}$ possible values by taking
the quotient of $U_{s,v}$ by the intersection. Multiplying these
bounds proves the upper bound. No linearity of $T_s$ was used.

Now pair every setting with the one obtained by flipping selector bit
$j$, denoted $s^{(j)}$. These are matchings at all levels of the
binary selector hierarchy, grouping settings by their high bits.
Each comparison has $\gcd(n,s-s^{(j)})=2^j$. Write
$\bar B=\mathbb E_s B_s$ and sum (4) to obtain
$$
        \mathbb E_s\sum_{j=0}^{d-1}\sum_v D_v(s,s^{(j)})
            \ \ge\ d(n-\bar B)-(n-1).                            \tag{5}
$$
In particular if $\bar B\le (1-\epsilon)n$ and the left side is
at most $kV$, then $V=\Omega_\epsilon(n\log n/k)$ for large $n$.
This is superlinear for $k=o(\log n)$. The per-level demand is
linear at all but a bounded number of levels for fixed $\epsilon$.
The load condition measures the changes of possible translations.

Here is a concrete subclass. For each fixed setting, let each
table's attained local rows lie in an affine flat through its anchor
contained in the table support. Then $B_s=0$. If the **direction**
of that flat at each trivalent table is a function of a fixed subset of selector
bits, with mean subset size $k$ over tables, the left side is at most
$3kV$. Only direction changes matter. Arbitrary fixed linear data
encoders, decoders and XOR networks are allowed, as well as arbitrary
pure selector computations whose local rows are singletons at fixed
$s$. In particular no sparsity of data rows is needed. A selector
program can use a function of many bits with low total influence in
place of a junta, by summing the actual probabilities of a direction
change. The coded shifter of §1.3 has affine local data slices with
each programmable direction controlled by a single selector bit.
Equation (4) also permits non-affine behavior outside the selected
flats, paying only $\bar B$ each level.

### 2.3 Hostile test for repeated program charges

A linear-size controller can compute every linear form on a logarithmic
number of control coordinates. Build the list by prefixes, extending
each old value by one of a constant number of multiples of the next
digit. Total list length over all stages is geometric. In the binary
case each change of one input coordinate alters half the final list.
Copy trees charge only a linear number of incidences. Thus a small
controller can change a linear number of local choices at **each**
level.

The effect can actually act on data. This example uses translations
of $(\mathbb Z/3)^a$. This group is noncyclic for $a>1$. Let $h=3^a$,
and use $\mathbb F_4=\mathbb F_2[w]/(w^2+w+1)$ with two binary
coordinates. For binary $x$, take the transform
$$
 u_j=\sum_i w^{j\cdot i}x_i,\qquad
 v_j=w^{j\cdot s}u_j,\qquad
 y_i=\sum_j w^{-j\cdot i}v_j .
$$
Summing a nontrivial character gives zero and summing the trivial
one gives $h=1$ in the field. Hence $y_i=x_{i-s}$. The two fixed
transforms are binary linear and cost $O(h\log h)$ by length-three
lines in successive axes. The programmable part has $O(h)$ size
including all forms. Encode a trit by two bits, reject invalid
selectors and implement a controlled scalar by a bounded truth-table
circuit. It has a unique binary extension. At fixed control the
local graph of the scalar is a two-dimensional binary space. Two
different scalars have graphs intersecting only at zero, since their
difference is invertible. Grouping each cell and exposing its control
as fixed gives $D_v=2$ at every changed scalar. Any different pair
of selectors changes $2h/3$ cells.

So even all pairwise changes, with the correct action on data, can be
concentrated in a linear number of programmable cells. This example
still pays for the transforms. An argument that prices only changed
cells and ignores the common data computation cannot infer that price
by counting cells as fresh at every level.

### 2.4 Hostile test for small joint coset entropy

The following extension of the code construction in
[Seam 25B §1.1](../seam_25b_unrestricted_nonneg_volume_5cycle_lift_and_sat_ph/SEAM_REPORT.md)
defeats **every** choice of anchored local spaces at the individual
tables. First construct a length $L=2q$ binary linear code $C$ of
dimension $q$ and distance at least $\delta L$ with an $O(q)$-size
unique existential encoder. The construction is included for clarity.

Take $q$ checks. Each coordinate picks six checks independently with
replacement and is XORed into each, counting multiplicity. A kernel
word of weight $u$ touches at most $3u$ checks. For $3u\le q$ the
union bound is
$$
 \binom{2q}u\binom q{3u}(3u/q)^{6u}
             \le (54e^4(u/q)^2)^u ,
$$
where $e$ is the base of natural logs. For sufficiently small fixed
$\delta$, the sum through $2\delta q$ tends to zero, by splitting
at $\sqrt q$ and bounding each part by a geometric series. The
kernel has dimension at least $q$. Choose information coordinates
forming a basis of its dual, zero all but $q$ of these, and use the
remaining $q$ as input. This gives one codeword per word. Equality
and partial XOR trees implement all incidences with unique intermediate
bits in linear volume. Record each code symbol explicitly on a wire.

Choose $O(L)$ ordered pairs of coordinates meeting every rectangle
$A\times B$ with $|A|\ge\delta L/2$ and $|B|\ge\delta L$.
For $t$ independent pairs the miss probability for some rectangle
is at most $4^L(1-\delta^2/2)^t$. At each pair compute both the
AND and the XOR of the code bits. Use the parity of all these
outputs to mask an additional input $r$ and a second computation
of the same parity to restore it. Verify $(x,r)\mapsto(x,r)$.
This is a linear-size unit join. One can fix $r$ throughout.

Fix **any** anchor with data $a$. The binary graph of AND contains
no affine plane. In particular for two distinct local rows $u,v$
and an anchor row $z$, $z+u+v$ belongs to the graph only if
$z\in\{u,v\}$. Indeed the sum of its four rows is nonzero. Consider
$x\ne x'$ both different from $a$. Put
$A=\operatorname{supp} C(x+a)$ and
$B=\operatorname{supp} C(x'+a)$. Each has size at least $\delta L$
and the symmetric difference has size at least $\delta L$.
After interchanging the words if needed, $|A\setminus B|\ge\delta L/2$.
A tested pair goes from $A\setminus B$ to $B$. At that AND the
two local input pairs differ, and each differs from the anchor.
Their difference is forbidden as an anchored translation. Thus the
coset vector separates every two distinct nonanchor data words.
For uniform $x$ at most one doubleton can remain, and
$$
                  H(\text{coset vector})\ge q-2^{1-q}.
$$
If $r$ is free, condition on it to get the same lower bound on the
joint entropy. These tests can be put before a shift realization,
since they implement the identity. Inserting them does not demonstrate
anything about the minimal realization. It shows that an assertion
about **all raw trace maps** fails even for one identity slice.

The XOR tests obstruct the other attempted simplification. For any
three distinct data words, use one as anchor and the other two as
above. At a tested pair the three local input pairs are distinct.
The coordinatewise majority of three distinct rows of the binary
XOR graph violates XOR. Indeed XOR has even row parity, and the
majority of any three of its four rows is the complement of the
missing row. Every 2-CNF is closed under majority, since violation
of a clause by a majority would force one of the three assignments
to violate both literals. Consequently **no** bijunctive restriction
of these tables can cover three data words at fixed $r$. The
exterior relation itself has a simple all-equality implementation.
The obstruction concerns the supplied graph and local supports.

**Missing gluing lemma.** For a putative linear-size shift family,
find groupings, anchors and spaces with $\bar B\le(1-\epsilon)n$
and total change $o(V\log n)$ under the selector matchings in (5),
or derive the same two inequalities after a linear-cost simplification.
One may even choose other balanced selector matchings since every
nontrivial rotation has rank loss at most $n/2$ in (4). In that
version require $\bar B\le(1/2-\epsilon)n$. The code test shows why
grouping or simplification matters. The Fourier example shows why
a proof would have to see the cost of common data mixing. Equation
(5) gives the quantitative obstruction. The structural assertion is open.


## 3. Exact witness weights and local stationarity

### 3.1 A decision restriction with a local test

Consider 3-CNF satisfiability with repeated literals allowed, a
variable count, a clause count and fixed-width signed indices at
each size. The ordinary bit is the required exterior output. Impose
the following extra conditions on the implementation.

1. Some internal wires declare a satisfying assignment on every
   positive trace. A deterministic decoder of charged size can be
   included as part of the join. Witness bits are actual ports
   after this step.
2. Push the trace weights on a YES instance to the declared
   assignment. The resulting probability law is stationary for
   one step that chooses a uniformly random variable, flips it
   if the new assignment satisfies the formula, and stays otherwise.

There is no assumed uniformity between connected components of the
solution graph. Within one component the transition matrix is
symmetric. A maximum-mass vertex has the average of its neighbors'
masses including holding steps, so all its neighbors have the same
mass. Connectivity propagates equality. In particular a connected
$p$-solution instance forces witness mass $1/p$.

A further condition below concerns the hidden choices *within*
a witness. Two useful special cases are a single trace per declared
witness, or arbitrary numbers of traces with rational conditional
probabilities of polynomial bit length. The first is unambiguous
**given the witness** and permits many traces per YES.
Stationarity itself would rule out a unit realization on a connected
fiber with more than one witness. The nontrivial size question is
for general nonnegative weights.

### 3.2 Connected fibers realizing every count

For each $1\le k<2^m$ build a forest of implications whose satisfying
assignments are its downward closed sets. Start with no variables
and one assignment. Read the digits of $k$ after the leading one
from most to least significant.

* A new incomparable variable doubles the count.
* If the digit is one, add a new maximum with implications from
  it to every current maximum. When false it allows all the old
  assignments, and when true it forces every old variable true.
  This adds one.

Each vertex is used as a current maximum in at most one such
merge. There are at most $2m-2$ variables and at most that many
implications. Use $m\ge 3$. Pad to $2m$ variables by forcing unused ones false,
and to $2m$ clauses by repeating a clause. Repeat literals to
reach three slots. These formulas all have the same encoded length
$N_m=\Theta(m\log m)$, using a common header for the two counts.
Every nonempty ideal can remove a maximal included element by a
single legal flip, so all solutions connect to zero. The number
of satisfying assignments is exactly $k$.

Let $\mathcal P_m$ be the primes below $2^m$. For $u=2^m-2$,
$$
        2^u/(u+1)\le\binom{u}{u/2}\le u^{|\mathcal P_m|}.
$$
The lower bound uses the largest binomial coefficient. In its
factorization the exponent of a prime $p$ is a sum of differences
$\lfloor u/p^j\rfloor-2\lfloor (u/2)/p^j\rfloor$, each zero or
one. The entire $p$-power is therefore at most $u$. Thus
$|\mathcal P_m|=\Omega(2^m/m)$. No distributional theorem about
primes is required.

### 3.3 A multiplicative dimension argument with arbitrary real tables

Use **one network** for the full length $N_m$. For a prime instance
fix the all-zero declared witness. Its traces have total weight
$1/p$. Partition these traces into disjoint nonempty cells by
fixing additional internal bits. Different cells may fix different
bits, as at the leaves of an adaptive query tree. A cell must include
all positive traces satisfying its pins. Further fix any wires
constant on the cell. Remove fixed wires as connections and retain
their values as local parameters. Count isolated tables as
components. Suppose for every prime instance one can do this with

* at most $r$ tables per remaining connected component, and
* each cell's probability **conditional on the fixed witness**
  equal to a rational $a/b$ in lowest terms with
  $1\le a,b\le 2^B$.

This includes taking just the entire witness fiber ($B=0$).
Alternatively take individual traces ($r=1$). Only one witness on
each prime instance has to satisfy the condition.

**Theorem.** Every such stationary implementation satisfies
$$
          |\mathcal P_m|\ \le\ V\, 2^{O(r)}(2B+m+1).               \tag{6}
$$
For $r=o(m)$ and $B$ polynomial in $N_m$ this gives
$V\ge 2^{\Omega(m)}=2^{\Omega(N_m/\log N_m)}$. This includes
hidden random choices with arbitrary dependence when all individual
conditional probabilities have polynomial bit length. With one
cell per witness there is no rationality restriction on the
conditional trace probabilities at all. The number of traces can
be exponential in either version.

**Proof.** Every positive cell mass factors as a product of
component sums by distributivity. A connected set of $j$ tables
in the original subcubic graph can be specified by a root and
a traversal of a spanning tree of length $2(j-1)$, naming a
local port at every step. There are at most $V3^{2(j-1)}$ such
descriptions. At each of at most $3j$ ports record free, fixed
zero or fixed one. Internal pairings are already known. This
specifies the component sum, even if some wires internal to the
set were fixed. Hence all positive component sums used anywhere
belong to a single list of length at most
$$
                    K=V\sum_{j=1}^r 3^{2(j-1)}3^{3j}.
$$
All logarithms of positive cell masses lie in the rational linear
span of the logs of this list. Its dimension is at most $K$,
regardless of the heights or irrationalities of the entries.

For each $p$, the conditional cell probabilities sum to one.
Some reduced numerator is indivisible by $p$. Otherwise the
denominators are all prime to $p$ and clearing them contradicts
the sum. Pick such a cell. Its absolute weight $z_p=a/(bp)$
has reduced denominator divisible by $p$. The union of prime
supports of the selected rationals contains $\mathcal P_m$.
Represent a positive rational by its signed prime exponents.
The rank of these vectors equals the rational rank of the real
logs, since a rational relation can be cleared to an integer
product identity and unique factorization applies. Select at
most $K$ of the vectors forming a basis. Their supports cover
the union. Each uses at most $2B+m+1$ distinct primes by its
numerator and denominator bounds. This proves (6). It is
important to use support coverage here. Arbitrary extra factors
can make different rows dependent.

With just one cell per witness the selected absolute weights
are precisely $1/p$, so $|\mathcal P_m|\le K$ directly. For
one trace per witness the table entries themselves are enough
as the list, giving $|\mathcal P_m|\le 8V$. For ordinary rational
tables another argument handles unrestricted hidden components.
The product of all denominators of table entries clears the
weight of every trace and of every witness sum. It must be
divisible by every $p$ above. Thus the total bit cost of the
denominators alone is exponential in $m$. In the real-volume
model such bits are free, which is why (6) uses a different
argument.

There is a small constructive check on ambiguity. The probe
performs a comparison $w<k$, weights each legal $w$ by $1/k$
using an explicit lookup, and supplies independent conditional
two-bit choices with unequal atom weights depending on $w$.
On three-bit data there are 64 traces per declared witness.
Pinning a witness leaves components of size at most three.
Every component product agrees with full summation. The lookup
grows exponentially if enumerated this way, consistent with (6).

### 3.4 Limits of this use of witness multiplicity

The prime family itself is easy for decision. Even declaring an
actual satisfying assignment on the whole family is easy, since
zero always works. A deterministic SAT decider of polynomial size,
if available, could also produce a witness by prefix restriction.
Nothing in that construction would force stationarity. It is
incorrect to identify a nondeterministic verifier's natural
solutions with the traces of every network for its decision bit.

For a second test consider a comparator with $m$ primary witness
bits $w$ and a parameter $k$. It has exactly $k$ solutions $w<k$.
Tseitin equations for the successive prefix comparisons give unique
auxiliary assignments. This version need not preserve one-flip
connectivity, which is why §3.2 uses implications instead. For
$k>0$, put $b=\lceil\log k\rceil$. Draw $b$ unbiased bits as
an integer $t$. Return $t$ if $t<k$ and $t-k$ otherwise. The
largest and smallest positive witness masses differ by a factor
at most two. Every witness occurs. One can even use **one trace
per witness** with these same masses by checking $w<k$, assigning
a factor $1/2$ for each active random-bit position and multiplying
by two if $w+k<2^b$. The number of active positions is obtained
by a prefix OR from the high end of $k-1$. Comparisons and the
addition need linear size. Reject $k=0$ separately.

With $m+\ell$ random bits, reduction modulo $k$ instead gives
relative error below $2^{-\ell}$ on every witness, since preimage
counts differ from $2^{m+\ell}/k$ by less than one. Long division
by shift, compare and subtract uses polynomial size for polynomial
$\ell$. These are unit deterministic computations with nonnegative
coin weights. Exact Boolean acceptance on $k>0$ is preserved.
Thus full coverage and even very accurate approximate fairness can
miss the prime obstruction.

The **same forest formulas** used for (6) admit these two biased
samplers in polynomial volume on the promise. Recover the implication
forest from the clauses, ignoring duplicates and the forced-false
padding. The number of ideals below a root is one plus the product
of the children's counts. Give the last index to the all-included
case and use mixed radix on the child subtrees for all other indices.
Use mixed radix again across roots. This computes $k$ from the input
and gives both ranking and unranking with polynomially many operations
on $O(m)$-bit integers. The one-trace construction uses rank in place
of $w$, and the many-coin construction unpacks the residue as a
witness. The latter is arbitrarily close to stationary in the
following sense. Every probability is in $(1\pm 2^{-\ell})/k$,
and after one symmetric transition each is an average in the same
interval. Total variation between the two laws is at most
$2^{-\ell}$. This does not implement a general SAT decider.

### 3.5 Isolation, signed arithmetic and the actual closure issue

For a nonempty witness set $S$ of size $a$ among $m$-bit words,
take a random binary affine hash to $j=1+\lceil\log a\rceil$
bits and count zero-bucket hits $c$. Images of two distinct
words are independent uniform, by varying one differing coordinate
and the offset in each row. With $q=2^j$,
$$
 \Pr(c=1)\ge \mathbb E[c-c(c-1)]
           =a/q-a(a-1)/q^2\ge 1/8.
$$
The last bound uses $2a\le q\le4a$. Choosing the width uniformly loses
a factor $m+1$. For $N$ input bits, taking $8(N+1)$ independent
maps at **each** width makes the probability of any missed YES
at most $2^N(7/8)^{8(N+1)}<1$. Thus nonuniform polynomial advice
really can isolate at least once simultaneously for every YES.
The list has $O((N+1)(m+1))$ tests. This does not give a selector
of a successful test, or ensure that all other counts vanish.

For test counts $c_i$ the signed expression $1-\prod_i(1-c_i)$
therefore gives the exact bit. A nonnegative polynomial in the raw
counts with zero constant term and value one at $(1,0),(0,1)$
has value at least two at $(1,1)$, by disjoint monomial supports.
This rules out that pooling rule. Boolean gates on **computed**
bits can of course OR them deterministically. A general positive
verifier could use a different representation or a side computation
to choose a canonical branch.

[Track 104 §1](../../frontier_tracks/track104_seam21c_np_ph_trivalent_kill_and_3local_ac0/PROOF_DRAFT.md)
gives an explicit polynomial budget in input length, witness length
and verifier size. The independent-list implementation is of order
$O((N+1)(m+1)(S+m^2+1)+N)$ for a verifier of size $S$, using
the displayed dense hash cost. A uniform cubic bound in $N$ for
every NP verifier does not follow from that budget. Nor does a
failure of the simple positive pooling rule prove that all cubic
positive implementations are impossible.

For clarity, under designated advice let $\mathcal N$ denote
polynomial exact nonnegative volume. The relevant implications are
$$
 \mathrm{P/poly}\subseteq\mathrm{UP/poly}
   =\{\,\text{polynomial unit volume}\,\}
   \subseteq\mathcal N
   \subseteq\mathrm{FewP}_{O(N+1)}/\mathrm{poly}
   \subseteq\mathrm{NP/poly}.
$$
For unit volume guess the internal wires or compile the verifier
with its guesses. For the nonnegative inclusion use the precision
and ticket argument of Track 109, including
[linear_ambiguity](../../../RhoFloor/Frontier/Track109Thinning.lean).
It constructs a **new** advised verifier, with polynomial overhead.
The original graph need not have few traces. The new choices do
not have to implement a specified witness distribution. The step
cannot transfer a superlinear volume bound by preserving size.

If SAT belongs to $\mathcal N$, then $\mathrm{NP/poly}=\mathcal N$
by hardwiring verifier descriptions in SAT reductions and composing
with deterministic circuits. To spell out the reduction, add gate
variables and the clauses forbidding each incorrect gate tuple of
the advised verifier, pin its acceptance, and substitute the input
bits. The result is satisfiable precisely on members. One can fix
the reduction length by padding. In particular SAT membership
forces OR closure because advised NP is closed under a branch guess.
An **ordinary** failure of OR closure would therefore separate SAT.
The oracle example of [Seam 23B §1.3](../seam_23b_nonneg_volume_n_closure_and_lower_bounds/SEAM_REPORT.md)
does not establish that premise. XOR with the constant one gives
complement, whose failure alone would not contradict the one-sided
SAT implication without another collapse. Conversely, a size lower
bound just above linear need not separate any polynomial classes.
Even superpolynomial positive volume could in principle be proved
via exact normalization without separating NP from FewP/poly.

### 3.6 Exact remaining algebraic question

For $h$ guessed bits and a circuit of size $S$ producing an enable
bit $e$ and $t$ selectors $b_i$, ask whether there are nonnegative
constants $\lambda_i$ giving
$$
  \sum_{z\in\{0,1\}^h} e(x,z)
          \prod_{i:b_i(x,z)=1}\lambda_i
        =[\operatorname{SAT}(x)]\quad\text{for every }x.          \tag{7}
$$
A volume-$V$ network gives this form with $h+t+S=O(V)$ by testing
its local rows. Conversely a circuit for all selectors and the
enable bit gives a unit trace for each guess, with unary weights
$(1,\lambda_i)$ on the selected outputs, copies as needed and a
pin on enable. Unused bits are accounted for. This costs
$O(N+h+t+S)$. Thus excluding (7) at every linear budget is an
exact target for $\omega(N)$, and excluding it at every polynomial
budget would imply $\mathrm P\ne\mathrm{NP}$. For the latter claim
P would give polynomial deterministic circuits and hence unit joins.

A more specific sufficient missing lemma for this route would
extract, from any small (7), **many multiplicatively independent
positive cell sums of small component complexity**. Quantitatively,
if their logarithms span a rational space of dimension $D$, and
each is a product of component sums from at most $r$ tables per
component after pinning, then $D\le V2^{O(r)}$ by §3.3. Getting
$D$ superlinear after this loss, without stationarity or a marked
witness, would suffice. On the prime forest promise a one-branch
unit decider rules out this inference from solution counts alone.
The remaining issue is a structural requirement on simultaneous
representations of hard YES and NO inputs. There is no such
extraction here.

**Natural proofs audit.** Equations (2) and (5) test existentially
chosen internal descriptions. Equation (6) tests a weighted witness
law absent from the Boolean truth table. None supplies a large
property of truth tables decidable in polynomial time in table
length and useful against all polynomial-size circuits. In particular
these arguments neither invoke a pseudorandomness assumption nor
establish an evasion theorem for unrestricted circuits. The
restriction to particular implementations is doing mathematical
work. Any proposal to turn it into a constructive, large,
truth-table-only property would need a separate natural proofs
analysis.


## 4. Reproduction and scope of checks

Run from the worktree root.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 7 python3 -W error -B rhofloor/sketches/blueprints/seam_31b_unconditional_noncutwidth_superlinear_vplus/probe_seam31b.py)
~~~

The probe uses integer and rational arithmetic. It checks incidence
counts and solves explicit unit and weighted joins by propagating
forced bits and branching disjointly on free bits. For deterministic
networks it leaves the output exterior unconstrained, so a wrong
output and a second hidden extension would both be detected.

* The two-bit butterfly, the eight-bit one-stride network and the
  eight-bit full shifter give 8, 512 and 2,048 unique extensions.
  Directed path enumeration and undirected fractional loads use the
  collapsed butterfly. For the full shifter every changed component
  required in §1.1 is checked. With three positions resampled at fixed
  global parity the exact mean disjoint prefix charge, changed wire
  count and summed certificate intersection count are $677/112$,
  $687/14$ and $105$. This small example uses the actual distances
  and disjoint radii, outside the asymptotic parameter range of (1).
  All 256 Boolean statistics on three bits satisfy the resampling
  formula. Conditioning on parity gives a strict improvement in 248.
* Among 255 nonempty ternary supports the pair-projection test
  recognizes 165 bijunctive ones. The probe tests propagation from
  every baseline with every feasible partial assignment, 11,336
  cases. In the four-data-bit controlled equality network with two
  XOR tables, the 64 extensions split into 16 cells with two
  edge-disjoint prescribed paths extracted in each.
* Triangle joins and first separation counts show the two failures
  in §2.1. The eight-bit shifter gives ranks 4, 6 and 7 on 8, 16 and
  32 ordered pairs of distinct settings. Coset fibers are checked
  by translating actual local rows. The two-axis field calculation
  tests all 4,608 shifts of binary words and distance six between
  different programs. This last check evaluates the field formulas.
  It does not optimize a binary circuit for either transform.
* A seven-symbol, three-data-bit simplex code with 12 selected
  pairs verifies the identity construction with an extra masked
  bit. All 56 triples of distinct data words violate a local XOR
  under majority. Across all anchors, the AND test permits just
  the 56 pairs containing the anchor. The finite code illustrates
  the obstruction independently of the probabilistic construction.
* Comparator CNFs have the required counts on all 128 seven-bit
  parameters. The prime exponent matrices of the exact proper-subset
  masses and the biased first atom have respective ranks 31 and 1.
  The 127 positive counts are also checked on the connected forest
  family, including reconstruction from the clauses, biased samplers
  and transition balance. The stationary linear system has nullity
  one through count 24 by exact elimination. The conditional price
  example covers 18 primes by a basis of 17 rows.
* The probe enumerates all affine maps on three-bit witnesses
  through width four and all nonempty witness sets. The smallest
  singleton probability at the selected width is $15765/65536$.
  A separate simultaneous list has a miss, a singleton and a
  collision together on 174 witness sets, while the signed product
  returns the right bit on all 256 sets.

These checks test finite claims and counterexamples. The open steps
are partial routing beyond bijunctive restrictions, bounding repeated
changes while accounting for common computations, and forcing
independent exact weights without a stationary witness law.
