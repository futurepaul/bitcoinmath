# Seam 24B · Exact batches, adaptive separators and one-sided existence

## Decisions

| Test | Verdict | Result |
|---|---|---|
| Larger unrestricted gap | **ESCALATE** | A four-bit promise has **exact** ratio $17/7$ at every batch size, even with joint implementations and completely free values outside the Cartesian promise. |
| Amortizing 0x17A9 | **KILL** | Its positive minimum is exactly $17t$. The total-function ratio is $17/12$ for every $t$. |
| Unbounded ratio | **KILL** for bounded-width total sources, **MUTATE** in general | Total complex sources of treewidth $w$ have deterministic size $O(n)2^{O(w)}$. A planar linear-size generalization would already imply a circuit collapse. |
| Positive separators | **ESCALATE** | An OR of two unique edge hits has planar signed volume $\Theta(n)$ and planar nonnegative volume $\Theta(n^2)$. Every product transcript with small pieces, even with transcript-dependent partitions, reveals $\Omega(n)$ bits under one fixed law on single hits. |
| One-sided SAT | **ESCALATE** for parallel queries, **KILL** a relativizing route through coNP | One side gives $\mathrm{Few/poly}=\mathrm P^{\mathrm{NP}}_{\parallel}/\mathrm{poly}$. There is an oracle with uniform $\mathrm{NP}=\mathrm{UP}$ but $\mathrm{coNP}\not\subseteq\mathrm{NP/poly}$. |
| Exact scalars | **KILL** fixed-support rationalization, **MUTATE** class equality | A Boolean example forces the golden-ratio conjugate with independent local weights on prescribed supports. Algebraic weights suffice in general. Several exact rational simulations survive changes of network. |

No superconstant unrestricted ratio, larger **single-copy total** ratio, one-sided PH
collapse or separation of the ordinary real and rational language classes is inferred.
No priority claim. The prior [23B report][23] is cited at immutable commit
`1cfca174e0e6071c7e617c7b6567f07ed177ae3c` throughout. Its relative link is for a checkout
containing that report. Other starting points are [22C §2][22] and [21C §1][21].

### Convention

Each vertex is a tensor on at most three binary indices. Pair internal indices by wires,
multiply entries and sum over all internal bits once. Each exterior bit ends on one table.
Volume charges **all** vertices and wires including exterior legs. Minimize over arbitrary
topologies and entries in $\mathbb C$ or $\mathbb R_{\ge0}$ to get $v_{\mathbb C}$ or $v_+$.
A promise requires the prescribed values exactly on its domain. Tensor powers here specify
the product on the Cartesian power of the domain. A cut of $k$ wires gives at most $2^k$
products of the two sides, by summing over its bit strings. In the positive model each
product is supported on a rectangle avoiding all prescribed zeros. Logs are binary.

## 1. Unrestricted trivalent volume

### 1.1 Two exact direct sums

Read inputs $a,b,c,d$ in descending significance, using bit zero of a mask for 0000.
Let $f$ be 0x17A9, and $g$ be 0x1EE7 **with 1111 unspecified**. The matrices in $ab|cd$
order are
\[
 f=\begin{pmatrix}1&0&0&1\\0&1&0&1\\1&1&1&0\\1&0&0&0\end{pmatrix},
 \qquad
 g=\begin{pmatrix}1&1&1&0\\0&1&1&1\\0&1&1&1\\1&0&0&*\end{pmatrix}.
\]
For every integer $t\ge1$,
\[
\begin{array}{c|cc}
 &v_{\mathbb C}&v_+\\\hline
 f^{\otimes t}&12t&17t\\
 g^{\otimes t}&7t&17t .
\end{array}                                                     \tag{1}
\]
In particular a one-point hole changes what a signed **tree** can do. The nonnegative
tree conversion in [23B §2.4][23] assumes a nonnegative tensor on the entire cube.

**Upper certificates.** For $g$ take the dot product of the row vector selected by $ab$
from $((1,1),(1,0),(1,0),(0,1))$ and that selected by $cd$ from
$((0,1),(1,0),(1,0),(1,-1))$. This puts $-1$ in the hole. For $f$ use the cycle
$\sum_{ij}(A_a B_b)_{ij}(C_c D_d)_{ij}$ of [23B][23]. In row-major order its pairs are
\[
 (I,(0,-1,1,-1)),\ (I,(-1,-1,-1,0)),
 ((1,0,0,0),(0,1,1/2,-1)),\ ((1,-1,0,-1/2),(0,-1,1/2,-1)).
\]
For positive realizations encode a binary matrix by mask $\sum_{ij}2^{2i+j}M_{ij}$.
Use $\sum_{ijkl}L_{ab}(i,j)K_{ij}(k,l)R_{uv}(k,l)$. Each block is two vertices,
$U_x V_y$ by ordinary matrix multiplication. The four numbers give masks for
$U_0,U_1,V_0,V_1$ in that order.

| Table | $uv$ | $L$ | $K$ | $R$ |
|---|---|---|---|---|
| $f$ ([23B][23]) | $dc$ | 9,4,9,2 | 12,1,2,9 | 3,9,6,8 |
| $g$ | $cd$ | 2,9,9,4 | 2,4,9,4 | 9,2,13,11 |

Multiplication gives the displayed truth tables with the hole filled by zero. The tree,
cycle and last graph have respectively $(2,1),(4,4),(6,7)$ vertices and internal wires
besides the four inputs.

**Finite local tests.** A fooling set consists of specified ones such that each pair has
at least one specified zero at a cross corner. Each positive rectangle pays for at most one.
The following four facts hold separately for $h=f,g$. The first three use **support only**.

1. Each single-bit flattening contains the two by two identity. Every pair versus pair
   flattening contains a fooling triple.
2. No positive cycle with one bit at each of four vertices in any order realizes the
   specified support. Both fillings of the hole by a support bit are excluded.
3. In two different copies take ordered distinct positions $(a',c')$ in the first and
   $(b',d')$ in the second. For each of the four maps $\phi:\{0,1\}\to\{0,1\}$ impose
   $b'=\phi(a')$. The flattening with rows $(a',c',d')$ and columns the four untouched
   bits has a fooling set of size five on the resulting Cartesian-promise restriction.
4. For $f$ the three pair ranks are $4,4,3$ over $\mathbb C$.

Here and below the [probe][probe] supplies a reproducible finite proof. For clarity the full
algorithms needed for these facts follow. Test the two singleton columns by enumeration,
and compute ranks by rational elimination. For each prescribed flattening list all ones.
To find $k$ cells, return success at zero, otherwise try each cell in order and recurse at
$k-1$ on later cells having a zero cross corner with it. In test 3 loop over $12^2\cdot4$
choices, retaining a zero only when **both** copies are defined and at least one is zero.
This last proviso matters even for an apparently simple tensor product of fooling sets.

For test 2 let $H$ be the set of four-tuples of support masks of $U_xV_y$ for the four
lexicographic input pairs. Loop over all $16^4$ mask choices. Each half of a cycle is
exactly of this form, reversing the other half to match boundary order. There are 8,776
tuples. For each left half $l$ form the sixteen lists
\[
 D_q=\{m\in[0,15]:\ \sum_{i=0}^3 2^i [l_i\mathbin{\&}m\ne0]=q\}.
\]
For each permuted target with support columns $q_0,\ldots,q_3$, test every tuple in
$D_{q_0}\times\cdots\times D_{q_3}$ against $H$. There are zero successes. This exhausts
the orders and arbitrary real nonnegative weights, because any positive summand witnesses
support. The probe also generates $H$ independently as unions of two rectangles.

**Reductions.** Every copy is confined to a connected component even over the complex
numbers. Otherwise a nontrivial split has a product after pinning other copies to accepting strings,
impossible by test 1 even with complex entries (two nonzero corners force both cross
corners nonzero). A connected component with $q$ exterior legs and $v$ vertices has
at least $v-1$ internal wires, hence $v\ge q-2$ and volume at least $3q-5$. There are
at most $t$ components carrying inputs, giving $7t$.

In a minimum graph remove scalar components by absorption, trace loops, contract parallel
edges together, and absorb any vertex of arity at most two having an internal neighbor.
These operations preserve positivity where applicable. No isolated vertex can contain a
whole copy. All remaining vertices are trivalent. For $f$ over either system and $g$ over
the positive system no pair of exterior bits can share a vertex. Use the single-wire cut,
tests 1 and 4, and for different copies the product of two fully specified identity minors.
There are $4t$ vertices with exterior bits, called sites, and $b$ others, called centers.
Volume equals $12t+5b/2$, giving the remaining signed lower bound.

**Positive chains.** Three consecutive sites have a two-wire boundary. If mixed, their cut
has a fooling set of size at least six. Multiply a fooling triple by a fully specified
identity, or use three identities. If all three are from one copy, pin the others to accepting strings
and leave the fourth bit open. Contracting everything else gives the missing vertex of
the forbidden cycle. Site-only components would be cycles of length at least four and
are excluded. Thus chains between centers have length zero, one or two in sites.
A chain returning to its center would place one or two sites behind one wire, impossible
by test 1 (a length-zero loop was removed). In cut arguments one may subdivide a wire by
an identity for bookkeeping, with no change to the original count.

**A foreign tip cannot relay the fourth bit.** Take a center with prefixes of incident
chains of lengths $2,1,1$. Call the three sites furthest from the center tips.
Suppose three sites belong to copy $A$ and the fourth to copy $B$, with $B$ at a tip.
Remove that tip temporarily. What remains has three $A$ sites and a center, two ordinary
boundary wires $i,j$ and the wire $c$ to the removed tip. Let its support be
$G_c(u,i,j)$ for the three exterior bits $u$. The tip is a matrix $M_y(c,w)$ with exterior
bit $y$. Pin the remaining $B$ bits to enforce $y=0$ by test 1 and all other copies to
accepting strings. With $d$ the fourth $A$ bit the outside support is $R(i,j,w,d)$.
The positive output is the OR of $G_c M_y R$ over these four wires.

If either $M_y$ has a zero column, use pins enforcing
**that** $y$. The matrix must have some support and factors as a single rectangle.
Cut it into two unary factors. Suppression of the resulting bivalent vertex gives three
consecutive $A$ sites closed by a ternary table on $i,j,d$, violating test 2.
Indeed when the removed tip was on the long arm, its neighbor's exterior index can be
absorbed into the center, and otherwise the center becomes bivalent.

So every column of $M_1$ is nonempty. Use the pins enforcing zero. For fixed $i,j,d$
with some $R(i,j,w,d)=1$, at most one value of $c$ can have **any** $G_c(u,i,j)=1$
with $(u,d)$ promised. At least one value is killed by the forbidden output
at $y=1$ using that $w$. Consequently we may replace the inside by $\bigvee_c G_c$
and the outside by the indicator that some promised $u$ gives a positive term at these
$i,j,d$ with $y=0$. This preserves support on the promise, since all eligible inside
values use the same $c$. Again the wire to the tip has been removed, giving the
forbidden cycle. This argument never needs a zero at the hole.

**Mixed long arm.** In a $2,1,1$ prefix with two copies represented twice each, the
length-two arm cannot itself be mixed. Suppose its bits from center out are $a',b'$,
one from each copy. Let its center and far wires be $s,z$. Its support, viewed as a
map from $(a',b')$ to $(s,z)$, must be a permutation. Indeed test 1 pins the outside
to select each of the four rows privately, exhausting the four columns. Moreover
$s$ cannot depend on $b'$ alone. Otherwise the permutation property makes the four
pairs $(s,a')$ correspond bijectively to $(b',z)$, across the single middle wire of
the arm. That support needs four rectangles. Every balanced Boolean bit on two bits
is a projection or XOR up to complementation. Thus $z$ cannot depend on $a'$ alone
unless $s$ is an XOR. In that exceptional case the relation between $(s,a')$ and
$(b',z)$ is **also** bijective, impossible. Therefore fixing $z$ gives
$b'=\phi(a')$ for a map on both values of $a'$.

Under this restriction only that value of $z$ can occur. Absorb the arm at fixed $z$
into the center, retaining $a'$ as its exterior bit. The other two tips give $c',d'$
in the respective copies. The cut now has only two wires for the three row bits,
contradicting test 3. Equivalently this reasoning can be checked on all 24 permutations
by testing whether the middle support is a union of two rectangles.

**Accounting at a center.** Color sites by copy. For an arm $(a,b)$ from the center
out and singleton prefixes $c,e$, the preceding lemmas force
\[
             b=c=e \quad\text{or}\quad (a=b\ \text{and}\ c=e).     \tag{2}
\]
Indeed four sites with multiplicities $2+1+1$ or $1+1+1+1$ require at least 12 rectangles
by test 1 against capacity eight. For $3+1$ the exceptional color must be nearest the
center on the double arm. For $2+2$ the arm must be pure. If incident lengths sum to
at least five there are arms $(a,b),(c,d)$ and a first site $e$. Apply (2) to both
$(a,b,c,e)$ and $(c,d,a,e)$. Either alternative in the first forces $c=e$, and the
second forces $a=e$. Substitution forces $b=d=e$ too, impossible with four sites of
one color. Hence every center sees total length at most four. Summing counts every
site twice, giving $4b\ge8t$. This finishes (1), allowing parallel chains and arbitrary
joint tensors. A tempting shortcut multiplying two partial fooling triples is unsafe,
as illustrated by the eight-rectangle check in the probe.

### 1.2 Circuits, width and the role of totality

Let $S$ be the minimum deterministic binary Boolean circuit size, allowing any binary
gate. Translate a gate into its consistency relation, copy fanouts by equality trees,
use unary ones for unused inputs and pin acceptance. Every trace before pinning is unique.
Thus $v_+\le C(S+n)$ for an absolute $C$, also on promises. Since $v_{\mathbb C}\ge n$,
a diverging ratio requires $S/v_{\mathbb C}\to\infty$. Conversely a circuit lower bound
alone gives no positive volume lower bound.

**Total width theorem.** Suppose a total Boolean tensor on $n\ge1$ bits has any complex
realization of graph treewidth $w$. Then $S\le n2^{O(w+1)}$, independent even of the number
and description lengths of constants. A tree decomposition consists of a tree of bags
covering the vertices and edges, with connected occurrence sets for vertices and bag
sizes at most $w+1$. Attach identity leaves for terminals, increasing width to at most
$\max(w,1)$. Assign each terminal to a containing bag as a new pendant leaf of the bag
tree. Binarize high degrees by repeating bags, prune unused branches and suppress unary
steps. Each split of the resulting binary terminal tree is separated in the original graph
by a bag, allowing terminals in that bag to go to their assigned sides. Indeed vertices
outside the bag occur within one branch, with no edge between branches. At most three
wires per bag vertex cross. Every flattening at a node thus has rank at most
$R=2^{3(\max(w,1)+1)}$. The root has rank at most one.

Use the rows indexed by the node's inside strings. Save a row by its values at $r$ columns
giving a nonsingular minor of order the actual rank $r$. Since the entries of this minor
are bits, Cramer's rule expresses a row in a basis of actual rows with a common integer
denominator and $O(R\log(2R))$-bit numerators, computable from the saved bits by hardwired
cofactors. A parent saved bit is a bilinear combination of the two child coefficient
vectors with constants the actual table bits at the two basis strings and the specified
outside column. This follows by row expansion first in one child and then in the other.
Use schoolbook integer arithmetic and compare against the common denominator, at
$\mathrm{poly}(R)$ gates per node. Leaves use bit lookups. The zero tensor is trivial.
The proof uses only actual Boolean minors and makes no real-arithmetic cost assumption.

In particular cycles, cactus graphs and fixed-width signed sources cannot yield unbounded
ratios on total functions. A cycle has bags consisting of one fixed vertex and successive
pairs, and cactus blocks (cycles and bridges) glue at cut vertices. For hereditary
$O(V^\alpha)$ balanced vertex separators, $0<\alpha<1$, add the removed vertices to
every bag in child decompositions and join at their bag. Recursion on at most a fixed
fraction of the vertices gives width $O(V^\alpha)$ by a geometric sum. In particular the
planar deterministic bound is $n2^{O(\sqrt V)}$ by §2.4. A promise lacks the Boolean
basis guarantees. The theorem does not grant a linear simulation of planar sources.

Indeed a planar crossing can exchange two bits by three consecutive controlled XORs,
targeting the lower, upper, lower tracks. Each is a planar pair of a copy and an XOR
vertex, with unique extension. Draw a volume-$V$ graph with generic straight segments
(after subdivision if needed) and resolve $O(V^2)$ crossings. The crossing tensor is an
identity on the original pairs even inside an undirected contraction. For **total**
functions the assertion that all linear-volume planar signed families have linear
deterministic circuits is equivalent to $S=O(V)$ on all planar signed realizations,
by padding any sequence of counterexamples to $V$ inputs with dummy unary legs and
restricting them back. It would imply $S=O(v_{\mathbb C}^2)$ in general, hence
$\mathrm{NP}\subseteq\mathrm{P/poly}$ by [21C][21] or §3.2. This is a conditional
barrier. A specific quadratic phase given by $s$ Boolean monomials has a linear-in-$s+n$
XOR-of-products circuit (take the exponent bit). For two explicitly computed Boolean
witness predicates with combined circuit size $S_0$, their OR costs $S_0+1$, regardless
of the short signed inclusion-exclusion identity. Neither observation supplies such a
circuit for a general sum over guesses.

## 2. An adaptive information bound and planar separation

### 2.1 Two banks with a fixed input law

Here is a form useful for actual graphs. Take two edge-disjoint simple graphs on the same
$n$ vertices, with a bit per vertex. An edge **hits** if both ends are one. Promise at
most one hit in each bank, and output one iff some edge hits. We use families with
a distribution on ordered lists $M$ of $m=\Theta(n)$ edges per bank, jointly an induced
matching in the union. For some absolute $\delta,c>0$ suppose every **fixed** partition
of the vertices into pieces of size at most $\delta n$ satisfies
\[
 \Pr_M[\text{in either bank fewer than } 4m/5
             \text{ edges have ends in different pieces}]\le 2^{-cn}.        \tag{3}
\]
A construction is in §2.3. Fix any endpoint order for each edge.

Given $M$, set the exterior outside its endpoints to zero. On each ordinary edge choose
a fair owner (one endpoint), put a fair bit there and zero at the other. Choices are all
independent. To plant a hit overwrite both endpoints by one. Use distributions $10$ and
$01$ with a uniform hit in just the indicated bank, and $11$ with independent uniform
hits in both. Write $X$ for the exterior, and use the equal mixture of $10,01$ unless
indicated otherwise. The promise holds by inducedness.

**Theorem.** Consider any finite sum of nonnegative products
\[
       T(x)=\sum_w T_w(x),\qquad T_w(x)=\prod_{C\in\pi_w} t_{w,C}(x_C),
                      \qquad |C|\le\delta n .                          \tag{4}
\]
The partitions $\pi_w$ may be unrelated. Suppose $T$ is zero on promised zeros and
one on promised ones. Given $X$ draw $W$ with probabilities $T_w(X)$. Then
\[
                       H(W)\ge I(W;X)=\Omega(n).                      \tag{5}
\]
There is no restriction on other assignments, sizes of entries or number of terms.
In particular one cannot hide the necessary entropy in independent random coins.
The two singleton laws alone would admit a transcript naming a hit with $O(\log n)$ bits.
The proof uses the total available mass on double hits as well. It uses a pivot comparison
in the spirit of [rectangle corruption](https://www.bayesianestimation.org/paper/approxlp.pdf#page=11).
We give the full varying-partition argument.

**Information conventions.** Entropy is $-\sum p\log p$ with zero terms omitted.
Relative entropy $D(p\Vert q)=\sum p\log(p/q)$ is nonnegative by Jensen and infinite
at an uncovered atom. Grouping terms gives the log-sum inequality by applying this fact
within each group. Mutual information is divergence from the product of marginals, equal
to the drop in entropy upon conditioning by direct expansion. Conditional information is
averaged over the conditioning data. We use the chain rule obtained by factoring joint
probabilities, in particular conditional subadditivity of entropy.

**Cost of choosing a favorable partition.** Under $10$, $M\to X\to W$ is a Markov chain.
Let $p$ be the probability of the bad event in (3) for $\pi_W$. Under independent marginals
of $M,W$ its probability is at most $2^{-cn}$. Group by the event and use binary entropy
at most one. Thus
\[
             cn p-1\le I(W;M)\le I(W;X)=:I_{10}.                    \tag{6}
\]
The second inequality follows by computing $I(W;X,M)$ in two orders. The same holds under
$01$. Assume for contradiction along a sequence that $I(W;X)=o(n)$ for the mixture.
Conditioning on the sampled bank gives $(I_{10}+I_{01})/2\le I(W;X)$ by the same Markov
argument, since $W$ is conditionally independent of the bank given $X$. Under either singleton law a random edge of the opposite bank is therefore
split by $\pi_W$ with probability at least $4/5-o(1)$.

**Paying for a second hit.** Fix $M$, hit $i$ in bank one, candidate $j$ in bank two
and owners except at $i,j$. For term $w$ let $A,B,C,D$ denote its expectations over
the remaining ordinary fair bits with $i$ hit and endpoints of $j$ respectively
$00,10,01,11$. Write $L=(2A+B+C)/4$, the singleton expectation. If $j$ is split,
the two bits enter different factors of (4), and random bits in distinct pieces are
independent once owners are fixed. Thus $AD=BC$ and
\[
             D\ge L-\tfrac54(|B-A|+|C-A|).                           \tag{7}
\]
Indeed $D\ge A-|B-A|-|C-A|$ by reducing $B,C$ to at most $A$ when $A>0$,
with $A=0$ immediate. Now fix all owners $O$ on ordinary edges and use $U$ for
their independent fair bits under $10$. Given $M,i,O$ set
$q_w=\Pr(W=w\mid M,i,O)$ and $p_{wj}=\Pr(U_j=1\mid W=w,M,i,O)$, arbitrary if $q_w=0$.
When the first endpoint owns $j$, $|B-A|=2q_w|2p_{wj}-1|$, with $C$ replacing $B$
for the other orientation. Consequently, averaging also over uniform $j$ and all
remaining data,
\[
 \mathbb E\sum_w(|B-A|+|C-A|)
   =4\mathbb E\sum_w q_w |2p_{wj}-1|
   \le 4\sqrt{2\ln 2\ I_{10}/m}.                                   \tag{8}
\]
For the bound, $1-H_2(p)\ge(2p-1)^2/(2\ln2)$ by two derivatives at and around
$1/2$, where $H_2$ is binary entropy. Sum the entropy deficits over bank two.
Independence before conditioning on $W$ and subadditivity afterwards bound the sum by
$I(W;U\mid M,i,O)\le I_{10}$, since $X$ is determined by these data and $W$ is drawn
from $X$ alone. Apply Cauchy. No single global cut orientation was used.

**Disjoint charges.** For the same $M,i,j$ and remaining owners define $L'$ by exchanging
the singleton roles. We charge only terms that allow the opposite edge to be 00.
For each split $j$ with $L>0$ and $A=0$, discard this charge, costing
$L\le (|B-A|+|C-A|)/4$. For every remaining charge choose the first assignment with
$j=00$ using $A>0$. If $L'>0$, take a second assignment witnessing it, with some zero endpoint at $i$.
One of the two zeros at $j$ is in a different piece from
the chosen zero at $i$. Take those pieces from the respective assignments and all
other pieces from either one. Outside $i,j$ only the same owner can carry a one, and
the induced matching excludes other edges. This gives a positive term on a promised
zero, impossible. The symmetric rule discards $A'=0$ charges in the other direction.

Thus at most one retained charge uses $D$ from a given term. Summing (7), with the
discard loss absorbed by the same $5/4$ error bound, then using (8) in both directions,
gives
\[
 1=\mathbb E\sum_w D\ \ge
 \Pr_{10}(j\text{ split})+\Pr_{01}(i\text{ split})
 -5\sqrt{2\ln2/m}\ (\sqrt{I_{10}}+\sqrt{I_{01}}).
                                                                    \tag{9}
\]
The right side is at least $8/5-o(1)$ under the assumption, a contradiction. This
proves (5). More generally (9) holds for **any** distribution on such induced matchings,
with no size constraint on the pieces. In particular take a fixed matching crossing
a cut, with all edges split. This gives linear mutual information and log nonnegative
completion rank $\Omega(m)$ for two-bank intersection, improving the exponent in
[23B §§2.2,3.1][23]. A different single-hit distribution is used here. Each bank's
hit count has one positive witness at most, and the signed completion has rank
$O(m^2)$ by adding the two counts and subtracting their product.

**Robust variant, including leakage on zeros.** Suppose instead that a sum (4)
takes values at most $\varepsilon$ at promised zeros and in $[1-\varepsilon,1+\varepsilon]$
at promised ones. For example $0\le\varepsilon\le1/50$ suffices for the same
$\Omega(n)$ bound on the log number of terms. This is a pointwise statement
on the promise. Divide each summand by $1+\varepsilon$, making their total at
most one. In the singleton experiment complete the index law by a dummy symbol
for the deficit. Equations (6) and (8) still apply, omitting the dummy from
the left of (8) and using an inequality there. Its probability is at most
$2\varepsilon$ and we give the symbol the singleton partition.

Here is the replacement for disjointness. In a term charging both directions
($j$ and $i$ split), compare $A$ with its reverse $A'$ where the roles of
$i,j$ are exchanged. Their product is the product of two other conditional
term expectations. Indeed swap the local input patterns of the piece containing
the **first** endpoint of $i$ between the two assignments. The remaining random
bits have independent laws by piece at the fixed owners, so this identity
holds after averaging within the pieces. In the first resulting pattern $i$
has a zero, and $j$ still has a zero since it is split. No other hit can occur.
Since $i$ too is split, that piece cannot contain its other endpoint.
There are at most three ordered pairs of resulting patterns, according to
which, if any, end of $j$ it contains. Grouping terms by this choice and using Cauchy in each
group gives $\sum\min(A,A')\le3\sqrt{\varepsilon}$ over doubly charged
terms, since the totals for the two patterns are at most $\varepsilon$ and one.

For a split $j$ charge $L-5(|B-A|+|C-A|)/4$, truncated below at zero. It is
at most **both** $D$ and $A$ by (7) and the formula for $L$. Do the same for
$i$. The sum of the two charges is at most $D$ plus the overlap just bounded.
If the index information were $o(n)$, (6) and (8) would now give
$1\ge 8/5-4\varepsilon-3\sqrt{\varepsilon}-o(1)$, impossible in the stated
range. Thus even the completed channel has linear information. In particular
the volume bounds from fixed graph separators survive these errors.

### 2.2 Actual graphs and simultaneous cuts

Given a nonnegative tensor network, choose internal wires adaptively by a binary
decision tree, stopping only when, after the fixes, the remaining factors separate into
pieces with at most $\delta n$ exterior bits. Factorizations of residual local tables
are allowed. The choice and stopping rule must depend only on the recorded answers.
For a leaf, sum over all remaining internal wires. This is a term of (4), with scalar
pieces absorbed, and the leaf events partition the internal assignments. Hence under
the single-hit law and the actual conditional path weights the expected number of
queries is $\Omega(n)$, since the entropy of the leaf is the sum of the probabilities
of visiting internal nodes times the binary answer entropies there. For a sum of
$2^U$ public alternatives followed by such trees the same bound holds for $U$ plus
the mean queries. This includes cycles, zero entries, overlapping cuts, different
partitions at different leaves, and free exterior placement. It is a lower bound on
**every** such decomposition. It imposes no premise that hidden bits are independent.

There is also a strict consistency obstruction even when separate cut tests all pass.
On the four-site cycle every nontrivial cut has at least as many crossing wires as
terminals on the smaller side, also allowing terminal leaves. For leaves, moving a
terminal away from its site changes the required minimum by at most one and costs
one wire. Thus every cut can separately encode the smaller assignment in full and
give the exact positive factorization of $f$, with its associated conditional law.
No common positive tables exist by §1.1. The same holds for disjoint cycles computing
the product, by taking products of separate factorizations.

**Even conditional independence alone can fail.** On a five-cycle with one exterior bit
per site require the uniform law on the twelve words of weights $0,3,5$. Again every cut
has capacity at least the smaller side. There is no joint extension to the five internal
binary wires such that for **each** bipartition, given the crossing wires, variables
inside the two sides (including their internal wires) are independent. Such independence
would follow by separate normalization of the two products in a positive graph under
uniform exterior input conditioned on acceptance.

Indeed no two words differ in just one bit. At a single-site cut the other four exterior
bits determine this bit, so conditional independence forces it to be a function of its
two incident wires. Extend each function arbitrarily on unseen pairs. Each is nonconstant.
For an edge $i$ index the sites so site $i$ sees wires $i,i+1$ modulo five. If two
supported wire strings agree at $i-1,i+1$ but differ at $i$, flipping $i$ in either
string must give another supported string, by the cut isolating sites $i-1,i$.

Here is the full finite obstruction, implemented in [the probe][probe]. Loop over the
$14^5$ lists of nonconstant two-bit truth tables. Compute the map $Y$ from the 32
wire strings to the five exterior bits. Exactly 2,624 lists have image containing all
twelve required words. For each, take the strings which are **unique** preimages of
required words. Among them some pair agrees at the neighbors of some $i$, differs
at $i$, and flipping $i$ in one of them gives a word under $Y$ of forbidden weight.
There are zero survivors. Unique preimages have positive probability, so this uses
only the stated conditional independences. The law is symmetric under terminal
permutations. This answers the joint-versus-separate question on actual trivalent
graphs. It leaves open the power of joint constraints on the particular expander
socket construction of [23B §3.1][23], or as an unrestricted superlinear method.

### 2.3 Explicit graphs and a planar signed construction

We detail one strongly explicit construction to avoid paying a large address lookup
in the signed graph. The recursion follows the
[Reingold–Vadhan–Wigderson zig-zag construction](https://annals.math.princeton.edu/2002/155-1/p04).
Use regular undirected multigraphs described by an involution on vertex-port pairs.
Allow loops and repeated edges. The walk matrix takes the uniform port and returns
the neighboring vertex. Its norm on the mean-zero space is called $\lambda$.

Take a sufficiently large constant power of two $d$, $D=d^2$. On the binary vector
space of size $D^4$ take a fixed list of $d$ translations giving a walk $H$ with
$\lambda\le 1/1000$. Such a list exists. The binary character signs form an orthogonal
basis by pairing opposite signs, and each nonconstant eigenvalue is an average of $d$
independent fair signs for random translations. Its tail at $a$ is at most
$2\exp(-da^2/2)$ by $\cosh t\le\exp(t^2/2)$ and Markov, so a union bound suffices.
Use the first successful list in lexicographic order. All this is a constant search.

Start with the complete walk including loops on $D$ points. From $G$ form
$F=(G\otimes G)^2$ with $D^4$ ports. For simultaneous steps use the two rotation
maps, and for two successive steps return the reverse ports in reverse order.
The next graph on $(v,p)$, $v$ in $F$ and $p$ a port, takes an $H$ step on $p$,
rotates in $F$, then takes another $H$ step on the new port. It again has $D$ choices
and the reverse labels in reverse order implement the involution. Its walk is $K P K$
for port walk $K$ and rotation permutation $P$. Write $K=J+E$ with $J$ port averaging,
$\|E\|\le1/1000$. On mean-zero vectors $JPJ$ has norm at most $\lambda(G)^2$,
by identification with $F$ on port constants and diagonalizing the tensor product.
Expansion gives norm at most $\lambda(G)^2+2/1000+10^{-6}\le1/100$ inductively.
For $N$ vertices the next size is $N^2 D^4$. Vertex bit length thus at least doubles,
while computing a rotation uses four calls to the previous one and polynomial work in
bit length. Rotation and testing adjacency by trying all constant ports cost
$\mathrm{poly}(\log N)$. To keep consecutive sizes within a constant factor,
use the same recursion for every positive index $k$, starting at $k=1$ with
the complete walk. At $k>1$ use the product of the graphs of indices
$\lfloor k/2\rfloor,\lceil k/2\rceil$ before squaring. The norm estimate takes
the maximum of their two bounds for $\lambda(G)$. Sizes are $N=D^{5k-4}$
by induction and rotation still uses polynomial time in $k$ by branching four
ways to depth $\lceil\log k\rceil$.

On $n=5N$ vertices $(v,a)$ with $a\in\mathbb Z/5$, take the product of $G$ with
steps $\pm1$ in bank one and $\pm2$ in bank two. Forget multiplicities. Banks are
edge-disjoint with bounded total degree and no loops. In either bank sample a uniform
directed occurrence including multiplicity. For any partition into parts of size
$\le\delta n$, $\delta=1/1000$, the chance both ends lie in one part is at most
$5\delta+1/100$. Indeed for two linked layers let the fractions of a part in them
be $p,q$. Its transition mass is at most $pq+\sqrt{pq}/100$ by subtracting the two
means and using the norm bound. Sum over parts using $q\le5\delta$ and Cauchy.

Choose $m=\lfloor\kappa n\rfloor$ such edges successively in each bank, conditioning
each draw on neither endpoint lying at or adjacent to any previously selected endpoint
in the union. Choose the absolute constant $\kappa>0$ so the excluded probability is
always at most $1/2$. Indeed both endpoints are marginally uniform before this
conditioning, and at most $4m(1+\Delta)$ vertices are unavailable for total degree
bound $\Delta$. The matched edges are jointly induced. For a fixed partition the
conditional probability of an internal edge is at most $0.03$. By a union bound over
$k=\lceil m/5\rceil$ specified times, the chance of at least $k$ internal edges in a
bank is $\le\binom mk 0.03^k\le(5e\cdot0.03)^k$. This proves (3). At intermediate input lengths use the largest fitting
graph and ignore the surplus inputs. The active fraction is at least $D^{-5}$,
so reducing $\delta$ by that factor preserves the claim (restrict partitions
to active vertices). Constants in $m$ and (3) adjust by fixed factors.

**Planar signed upper bound.** For numbers of hits $c_1,c_2$ use
$c_1+c_2-c_1c_2$. Guess a branch and the ordered-by-label endpoint pair for each
active bank. Check adjacency, order and selected ones, pin inactive choices and
apply the sign. Each eligible edge is counted once even with repetitions in the
walk. Here is a linear planar way to perform the access. For each of four selectors
supply a free mark bit per actual input site. A balanced binary interval tree
aggregates whether there are zero, one or more marks, whether the marked bit is one
in the unique case, and the relative index of that mark, canonical zero when absent
or multiple. Require exactly one for active selectors and zero otherwise. Pad to
the next power of two with unavailable leaves. At height $j$ a node has $O(j+1)$
ports and gates to combine these records by concatenating the child index with
a side bit and using elementary Boolean tests. The root also runs the above
$\mathrm{poly}(\log n)$ checks. Use an embedded tree of disks and ribbons with
parallel lanes and any needed reordering inside each disk. Resolving every crossing
inside by §1.2 costs $O((j+1)^2)$ per ordinary disk and polylogarithmic cost at the
root. The sum is $O(n)$ since $\sum_{j\ge0}(j+1)^2 2^{-j}<\infty$.
All gates and fanouts are trivalentized before drawing. The deterministic internal
assignments are unique given the choices. Each bank separately therefore even has
a linear planar unit realization on the promise.

### 2.4 From graph separators to volume

For clarity here is a separator argument with the dependence on orientable genus
$g$ (compare [Gilbert, Hutchinson and Tarjan](https://ecommons.cornell.edu/entities/publication/703aaace-92f1-462c-9ce8-d2e4255f6735)).
A graph with $v$ vertices on this surface has a vertex separator of size
$O(\sqrt{(g+1)v})$ leaving components of size at most $v/2$. Use the trivial bound
for $g+1\ge v$, and handle only a component above half if disconnected.

First, a connected graph with a rooted spanning tree of depth $r$ admits a separator
of $O((g+1)(r+1))$ for arbitrary nonnegative vertex weights, with each component
of weight at most half. Use a cellular embedding of genus $g'\le g$ by thickening
and capping boundary circles. Triangulate by adding a zero-weight vertex and spokes
in each face, allowing parallel edges, increasing tree depth by at most one. Tiny
edgeless cases are immediate. In the dual choose a spanning tree avoiding the primal
tree edges. Such edges connect all faces, as contracting a primal tree leaves one
vertex and connected dual (paths between face interiors can avoid vertices).
By Euler's formula exactly $2g'$ edges belong to neither tree. Assign each weight
to an incident face and take a centroid face of the dual tree, walking to a
heavier-than-half branch until none remains. Remove the primal root paths of its
corners and of both ends of the $2g'$ remaining edges.

For a surviving vertex all incident faces are connected within the dual tree minus
the centroid. Indeed its descendants also survive. Traverse the incident faces
around the vertex starting on one side of its parent edge and ending on the other.
Each transition crosses a dual tree edge or bypasses a child edge using the same
claim at the child, by bottom-up induction. There is no exceptional edge or centroid
corner there. Adjacent surviving vertices share a face. Hence component weights
satisfy the bound. Restricting to original vertices suffices.

Now delete a smallest residue class of breadth-first layers modulo
$k=\lceil\sqrt{v/(g+1)}\rceil$, costing $\le v/k$. If a component above half
remains, it lies in a band of fewer than $k$ consecutive layers. For the first band
use the original root, otherwise contract all preceding layers into a root, keeping
the band and deleting higher layers. Preceding layers are connected. Every band
vertex has a descending path of length at most $k$ to the root. Apply the depth
bound with weight one on the heavy component only. Discard the artificial root
from the separator if present. Paths of the heavy component use only band vertices.
This proves the claimed estimate, also for subgraphs.

Attach identity leaves at exterior legs and count those leaves as terminals. In any
hereditary family with separators of size $K v^\alpha$ leaving at most a fixed
fraction $\rho<1$ of the vertices per component, $0<\alpha<1$, recursively separate
only components with more than $\delta n$ terminals. At any depth at most $1/\delta$
need work, and vertex counts are at most $\rho^j O(V)$ at depth $j$. The sum of
separator sizes is $O_{\rho,\alpha,\delta}(K V^\alpha)$. Assume this separator
hypothesis on the leaf-augmented graphs, as holds for genus. Expose all incident
wires of removed vertices, at most three per vertex. Remaining components and
isolated sites yield (4), retaining singleton terminal factors even on removed
leaves. Thus (5) forces
\[
         K V^\alpha=\Omega(n),\qquad
         V=\Omega(n+n^2/(g+1))\quad\text{in genus }g.               \tag{10}
\]
The second statement uses the genus bound directly. The unrestricted deterministic
circuit tests every edge in $O(n)$ gates. Planarization costs $O(n^2)$, proving the
claimed tight planar volumes. An exponential planar lower bound for this problem
is thereby excluded. A fixed sublinear **power** separator yields a superlinear
bound for fixed $K$. A restriction by width $w\le C\log(2+V)$ forces exponential
positive volume here by the same decomposition using terminal-balanced bags
($O_\delta(1)$ bags suffice). No such restriction is needed for (10).

### 2.5 Fidelity on graphs with cycles

For a normalized nonnegative mixture $Q=\sum_w q_w Q_w$ use
$F(P,Q)=\sum\sqrt{P Q}$. For arbitrary product laws on the pieces at leaf $w$,
if $F(P,Q_w)\le 2^{-h_w/2}$ then
\[
 1-\|P-Q\|_{\rm TV}\le F(P,Q)
 \le \sum_w\sqrt{q_w}\,2^{-h_w/2}\le\sqrt{\sum_w2^{-h_w}}.         \tag{11}
\]
Use minima for the first bound, subadditivity of square root, then Cauchy.
Normalization here is of the whole exterior law, including errors on invalid strings.

* For the symbolic equality tensor of [23B §3.2][23], $P$ uniform on matching bit
  pairs, use the number of split pairs as $h_w$. Within each piece sum out valid
  unsplit pairs by Cauchy at cost $2^{1/2}$ per pair times square root of the marginal
  on split ends. Sum products of those square roots with split ends identified.
  Each shared bit occurs twice, so eliminating it by Cauchy replaces each incident
  function by its pointwise two-norm on that bit. The final norms are one. The
  uniform prefactor proves the bound. To make the graph consequence explicit, take
  $N$ old positions with bounded-degree demand graph having $\Omega(N)$ crossing
  edges for every partition into pieces of size $\le\delta N$ (one bank of §2.3
  suffices), and $B$ matched bits per edge. On a bounded-degree host of $v$ vertices
  with one mark per position and bounded marks per vertex, allow each position's
  half-strings in a connected subgraph containing its mark, with bounded overlap on
  edges. Use arbitrary local tables and links of at most $G$ bits. Apply §2.4
  with marks in place of terminals. Cutting $s=O(K v^\alpha)$ links disrupts
  $O(s)$ subgraphs. Moving those positions can lose only $O(Bs)$ split pairs.
  Thus if $s=o(N)$, $2^U$ alternative hosts with the same bounds give
  $U+Gs\ge\Omega(BN)+2\log(1-\epsilon)$ at TV error $\epsilon<1$, using the
  common upper budget $s$. If $s$ is not small one should retain the explicit
  loss $O(Bs)$ in the main term. This extends the tied-position calculation to
  hosts with cycles. It does require the ties.
* There is also an **untied total** test. Take the first binary linear code of
  dimension $k=\lfloor n/4\rfloor$ and minimum distance above $n/8$, for all
  sufficiently large $n$. For a uniform binary generator matrix each nonzero
  message maps uniformly. The probability of low weight is at most
  $2^{-n(1-H_2(1/8))}$ by weighting the binomial sum with Bernoulli parameter
  $1/8$. A union bound gives existence, including injectivity. Let $P$ be uniform
  on this code and choose $k$ independent generator columns as information
  coordinates. For any term with piece sizes at most $n/32$, take pieces in
  decreasing density of information coordinates until total size first reaches $n/16$. Their union $S$
  has size $\le3n/32$ and density at least $k/n$, so it contains at least
  $k/16$ information coordinates. Projection on the
  complement is injective by distance, and every fiber at a fixed $S$ value
  has size at most $2^{k-k/16}$. The square-root probability matrix across
  this split has disjoint row supports with row norms at most $2^{-k/32}$.
  Pairing it against two unit vectors from the product law proves (11)
  with $h_w=k/16$. In the exact case each product has at most one supported
  codeword, since changing any one piece cannot preserve validity. Equivalently
  the transcript determines the whole uniform codeword.

  In particular (10) holds at every fixed normalized TV error below one for the
  code test under arbitrary terminal placement. No fixed partition is required
  across alternative hosts or adaptive leaves. The exact code example has a
  large ordinary rank across the indicated split as well. The signed-versus-positive
  separation comes from §2.1, whose promise controls no off-domain TV mass.

## 3. One-sided SAT and the coefficient boundary

### 3.1 Models and exact scalars

Write $\mathcal N$ for total characteristic bits with polynomial nonnegative real
volume per length, $\mathcal N_{\rm alg}$ for real algebraic entries,
$\mathcal N_{\mathbb Q}$ for arbitrary nonnegative rationals, and
$\mathcal N_{\mathbb Q,\mathrm{bit}}$ for polynomial-bit rationals. No algorithm for
finding entries is required. Throughout, a slash permits **designated** polynomial
advice per length. Correctness, uniqueness and ambiguity promises are imposed only
at those strings. In a relativized model use the following path form with polynomial
Boolean circuits allowed adaptive deterministic base-oracle gates, paying query lengths.
\[
 T(x)=\sum_{y\in\{0,1\}^h} e(x,y)\prod_{i=1}^k \lambda_i^{b_i(x,y)},
       \qquad \lambda_i>0.                                          \tag{12}
\]
The enable and selector bits come from the circuit, and $h,k$ are polynomial.
Read internal bits as $y$, select one entry per site and disable zeros. Conversely
compile the circuit by unique traces, pin enable, sum guesses and attach unary
$(1,\lambda_i)$ factors. Pin unused private bits of inactive branches. This proves
the normal form including the stated coefficient restrictions.

Consequently
\[
 \mathrm{P/poly}\subseteq\mathrm{UP/poly}\subseteq
 \mathcal N_{\mathbb Q,\mathrm{bit}}\subseteq\mathcal N_{\mathbb Q}
 \subseteq\mathcal N_{\rm alg}=\mathcal N
 \subseteq\mathrm{FewP}_{O(n+1)}/\mathrm{poly}\subseteq\mathrm{NP/poly}.
                                                                    \tag{13}
\]
Unit weights give UP/poly. The bit-bounded rational model gives exactly a #P/poly
count equal to $0$ or the same positive polynomial-bit integer $D_n$ on every YES
(the positive length-target convention of [22C][22]). Clear all denominators once,
including the denominator for every unselected entry in the path numerator, and
guess an integer smaller than that numerator. Conversely attach the scalar $1/D_n$.

For algebraicity use the specialization argument of [22C §2.1][22]. At fixed length
take a transcendence basis from the finitely many positive parameters and adjoin
the rest successively by monic minimal polynomials over the preceding fields. Their
roots are simple in characteristic zero. Express coefficients in the successive
power bases with rational functions of the transcendence basis. Near the original
point continue the chosen real roots by the implicit function theorem, avoiding
zeros of the finitely many denominators. Reducing the output identities by the monic
equations backwards leaves identically zero rational functions by basis independence
and algebraic independence. These identities therefore persist. Specialize the
basis to nearby rationals keeping all positive entries positive. The continued
entries are algebraic, with identical topology and zeros. This gives no degree or
height bound.

**A fixed-support counterexample with untied entries.** Take rows $0,\ldots,5$,
columns $0,\ldots,6$ and output one on the union of the seven boxes below and zero
elsewhere, padding to eight by eight by zeros. Require one rank-one nonnegative
product per box with the indicated supports. The value on $A$ is written as a
matrix in displayed order. All other boxes have one active line with the listed
constant, and the parallel line consists of ones.
Here $x=(\sqrt5-1)/2$.

| Box | Rows | Columns | Active line and value |
|---|---|---|---|
| $A$ | 0,1 | 0,1 | $((1,x),(x,x^2))$ |
| $B$ | 0,2 | 1,2,3 | row 0, $1-x$ |
| $C$ | 0,1 | 2,4 | column 2, $x$ |
| $D$ | 1,3 | 2,0 | row 1, $1-x$ |
| $E$ | 0,4 | 3,5 | row 0, $x$ |
| $F$ | 0,1 | 5,6 | column 5, $1-x$ |
| $G$ | 1,5 | 5,1 | row 1, $x$ |

All inactive lines and $A_{00}$ are private, so must have value one. Rank one
then forces the active lines constant. Write $x=A_{01}$. Successively the overlaps
at $01,02,12,10$ force $B,C,D,A_{10}$ to equal $1-x,x,1-x,x$ on the indicated
cells. The overlaps at $03,05,15,11$ force $E,F,G,A_{11}$ to equal
$x,1-x,x,1-x$. Rank one of $A$ gives $x^2=1-x$. Conversely these values satisfy
every cell by the table. The positive solution is irrational since five is not a
rational square.

Implement the boxes by a three-bit internal link bundle carrying a box label,
with one Boolean lookup on each side accepting precisely valid incident labels
and row or column membership. Use disjoint unique-trace circuits with these three
links as the entire interface. Store the positive rank-one factors on their sides
by selected unary weights. If **every** table entry may be reweighted independently
while preserving local support, the two contractions at a label still have exactly
the indicated supports. Rational local entries would give rational box products,
impossible. This is an exact trivalent obstruction without tied parameters.
Changing the support or the implementation is a different question. The six-bit
Boolean function itself has a unit lookup circuit.

**Unbounded degree and height can be forced locally.** More generally for each
$k\ge1$ use variables $0<t_0,\ldots,t_k<1$ and $k$ disjoint two-by-two boxes
on fresh row and column pairs. In box $i$ the prescribed pattern of values is
$((1,t_i),(t_i,t_{i+1}))$ for $0\le i<k$. We now enforce all identifications
by supports alone.

For each variable allocate a fresh row $R$ and an anchor row, with a two-row
box over one new column $C_e$ per occurrence, all such columns distinct.
The anchor row has private ones and the active row consequently has one common
value $s$. A link between two cells in the same row is a box on those two
columns and that row plus a fresh private anchor row. It contributes the same
amount at both cells. Use the transpose for cells in the same column. For each
occurrence at $(r,c)$ use two links along
\[
                    (r,c),\quad (r,C_e),\quad (R,C_e).
\]
At successive overlaps the two contributions sum to one, so the original
occurrence has value $1-s$. Repeated occurrences use different columns even
when in the same original row. Distinct anchor lines and fresh coordinates
prevent any other overlaps. The top left of each multiplication box is private.

To impose $t_j=1/2$ give its variable box two extra columns. From the two
new active cells take two links each, first vertically to a common fresh
row, then horizontally to a common cell there in a fresh column. Each last
link contributes $s$ there, so $2s=1$. Only the union of all boxes is declared
one, and the rest zero. These constraints are also sufficient by assigning
the stated values, since rank one in each multiplication box is precisely
$t_{i+1}=t_i^2$. All active values and complements are strictly positive.

Pinning the last variable forces $1/t_0$ to have degree $2^k$, since
$X^{2^k}-2$ is irreducible by Eisenstein at two (monic integer factors would
both reduce to powers of $X$, forcing their constant product divisible by
four). Pinning the first instead forces $t_k=2^{-2^k}$. In either construction
there are $O(k)$ boxes, rows and columns. Use the same two lookup circuits
with a binary label bundle, of polynomial volume in $k$, with arbitrary
independent reweighting on their prescribed supports. The first forces the
**joint field** of all entries to contain $t_0$, without requiring that one
entry have that degree. The second precludes polynomial-bit rational entries
on this fixed support family, since the denominator of any partial contraction
or box product divides the product of all local entry denominators on both
sides. To measure in exterior length one may pad to $\Theta(k)$ bits by
dummy variables on one side and fix them in the lower bound. Unrestricted
lookup after changing supports stays polynomial. These examples explain why
a polynomial degree or height bound on the given support cannot be assumed.

**Exact simulations after changing the network.** Each of the following sufficient
conditions on a polynomial family in (12) has a direct proof.

* If there are polynomially many used incidence vectors $b$, replace their path
  values by independent unknowns. Each YES equation is linear with integer
  coefficients at most $2^h$. A nonnegative solution with minimum support has
  independent columns, since along a dependence one can move to a first zero.
  Solve an invertible row minor by Cramer's rule. This gives polynomial-bit
  rational weights, implemented by comparing $b$ to the advised list. Nonmembers
  have no enabled path. This applies also to polynomially many **computably
  classified types** (classification by polynomial-size advised circuits) with a common weight per type, for example a fixed finite
  alphabet grouped by occurrence counts.
* More generally suppose all enabled weights have coordinates in a common
  polynomial-dimensional rational vector space of reals with basis beginning
  with 1, given by a polynomial-size advised circuit computing polynomial-bit
  rational coordinates from $x,y$. Require a common polynomial-bit denominator
  for those coordinates. The sum vectors on YES equal the first unit vector
  by independence. Choose a linear functional with first coefficient 1 and
  nonnegative values on all enabled vectors. Evaluation in the reals is feasible.
  To obtain a polynomial-bit rational functional, minimize squared norm under these
  constraints. At the minimizer the vector lies in the span of tight normals,
  else a small orthogonal decrease is possible. For independent spanning tight
  rows $A$ with right sides $d$ it is $A^T(AA^T)^{-1}d$. Clear row denominators
  and expand determinants. The bound depends on dimension and row precision,
  regardless of the number of paths. The resulting path values have a common
  polynomial-bit denominator and the ticket construction applies. In particular
  this works for number fields of polynomial degree with polynomial-bit rational
  structure constants and entry coordinates. Use multiplication matrices with
  a common denominator obtained over the polynomial list, and at most $k$
  multiplications. Matrix norms and denominators then have polynomial **bit**
  growth. No independence between paths is required.
* Even when heights are unrestricted, if every enabled product is rational,
  $\mathcal N_{\mathbb Q}$ suffices. Here is an elementary lattice proof. Let $L$
  be the integer span of all used incidence rows, of rank $r\le k$. Project to
  $r$ columns independent on the span, an injection there. The image lattice
  contains $d\mathbb Z^r$ for $d$ the absolute determinant of any invertible
  projected row minor, by the adjugate, $1\le d\le r!$. Take a triangular
  lattice basis by choosing the least positive first coordinate, then recursing
  in its zero-coordinate kernel. Subtract multiples of the later basis rows
  to reduce all later coordinates to nonnegative residues below their pivots.
  Pivots are at most $d$ since $d$ times every unit vector is available.
  These rows generate by successive division. Lift them uniquely into $L$.
  The value of the multiplicative character $u\mapsto\prod_i\lambda_i^{u_i}$
  on each lift is positive rational, because it is a product and quotient of
  rational path values. Coordinates of any used row in this basis are integers
  of polynomial bit length by triangular solving or determinants. Advise the
  projected basis and the rational character values raised to powers
  $\pm 2^j$ for the polynomially many bit positions needed. Boolean arithmetic
  computes the integer coordinates on enabled rows, selecting the indicated
  constants in (12). The empty basis costs nothing. The powers can have enormous
  denominators, so this conclusion uses the unrestricted rational convention.

One cannot assume those hypotheses for a given representation. For example,
on $n$ independent binary guesses use probabilities $p_i,1-p_i$ with $p_i$ in
$(0,1)$ algebraically independent over the rationals. They exist inductively
since the algebraic closure of a countable field is countable. The resulting
$2^n$ products are rationally linearly independent. A rational relation would
be a polynomial identity, and evaluation at the Boolean corners isolates
each coefficient. No product is rational for $n\ge1$. The total is just one.
Nor does the algebraic specialization above bound the dimension polynomially.
We leave $\mathcal N_{\mathbb Q}=\mathcal N$ and the effect of unrestricted rational
height unresolved. A negative class answer would separate a subclass of NP/poly
from P/poly by (13). Monotone binary circuits
translate by unique traces, whereas even a negated input is a positive unary table
and cannot be computed with only increasing gates on unnegated inputs. Polynomial
acyclic nondeterministic branching programs with at most one accepting path lie
in P/poly by propagating reachability in topological order, and also have
unambiguous verifiers by guessing a canonical path. This says nothing about an
efficient deterministic evaluator for general cyclic positive sums.

### 3.2 One-sided consequences and advice

**Near-regular counts.** We include the needed thinning argument of [23B §1.1][23]
to track precision and advice. For any inverse-polynomial $0<\eta\le1/10$,
(12) gives a #P/poly circuit with zero paths on NO and $(1\pm\eta)D$ on YES,
where $D=O((n+1)/\eta^2)$ is common at the original length. In particular (13)
follows. All counts are over padded fixed-length guess strings.

Take logs of the positive weights. Every enabled incidence row has log value
at most zero. Put $H=h+\lceil\log(256/\eta)\rceil$ and choose a dyadic power
$\gamma\in[\eta/1024,\eta/512]$. For every row with log above $-H$ require the
new log to remain in its closed grid cell of width $\gamma$ (choose the lower
endpoint at ties). For all others impose only the upper bound $-H$. The minimum
norm argument of §3.1 gives polynomial-bit rational logs satisfying this system
(with the zero solution if no tight normals). Drop reconstructed logs $\le-H$,
round retained ones down to the grid and use an advised power-of-two lookup
rounded down to multiples of $2^{-H}$. Dropped mass is at most $2^{h-H+\gamma}$,
retained multiplicative distortion before final rounding lies in
$[2^{-2\gamma},2^{2\gamma}]$, and total final rounding loss is at most $2^{h-H}$.
This gives within $1\pm\eta/4$. Name each numerator ticket by a path and a smaller
integer, scaling the common denominator $D_0$ up by a power of two if needed.

Let $k=2(n+1)$ and take $D$ a power of two in
$[1024k/\eta^2,2048k/\eta^2]$ with $D_0\ge D$. Select tickets with probability
$D/D_0$ and $k$-wise independence. A random degree-below-$k$ polynomial on a binary
field large enough for names and $D_0$ suffices by interpolation, testing leading
bits for zero. The roots of $X^{2^l}-X$ in a splitting field form a field of that
size by simplicity and Frobenius. Advise basis-pair multiplication and coefficients.
For a YES count $Z$ with mean $\mu=(1\pm\eta/4)D$, the centered $k$th moment
agrees by expansion with that of independent selection. For independent selection
the centered exponential moment is at most
$\exp(\mu(e^u-1-u))\le\exp(\mu u^2)$ at $|u|\le1$ by multiplying the factors.
Average the signs and use $u=\sqrt{k/(2\mu)}$. The even moment is at most
$k! e^{k/2}(2\mu/k)^{k/2}\le(2e\mu k)^{k/2}$. Hence deviation at least $\eta D/2$
has probability at most $(8e\mu k/(\eta D)^2)^{k/2}<2^{-k}$.
A union bound fixes the selection at this length. This is an approximate common
target with exact zeros, without subtracting rejecting paths.

**Parallel-query characterization under SAT membership.** FewP uses nonzero
accepting count bounded by a polynomial on all inputs. Few allows an arbitrary
polynomial-time predicate of the input and one such count. Write
$\mathrm P^{\rm NP}_{\parallel}/\mathrm{poly}$ for nonadaptive polynomially
many NP questions with arbitrary deterministic postprocessing and advice
(often $\Theta_2^p/\mathrm{poly}$). Then
\[
 \mathrm{SAT}\in\mathcal N\quad\Longrightarrow\quad
 \begin{cases}
 \mathcal N=\mathrm{FewP}_{O(n+1)}/\mathrm{poly}
            =\mathrm{FewP/poly}=\mathrm{NP/poly},\\
 \mathrm{Few/poly}=\mathrm P^{\rm NP}_{\parallel}/\mathrm{poly}.
 \end{cases}                                                       \tag{14}
\]
The first line uses gate constraints with existential guesses to reduce any
advised NP verifier to a padded SAT formula. Precomposition is deterministic
and all required lengths fit in the advice. Apply thinning at the original
input length. Even a family of polynomially many predicates indexed at the
same length can use one thinning on the pair of input and padded index.

For the second line, Few asks in parallel whether at least $j$ distinct guesses
accept, for every $j$ up to the polynomial bound. Conversely let $q=q(n)$ be
the number of SAT questions, padded to a fixed polynomial, and $c$ the number
of true answers. Use the following $2q+1$ NP/poly predicates.
\[
 A_j=[c\ge j]\quad(1\le j\le q),\qquad
 B_j=[\exists\ j\text{ distinct certified YES answers whose indicator vector
 makes the postprocessor accept}]\quad(0\le j\le q).
\]
Use instead of $B_j$ the predicate $C_j=B_j\vee[c>j]$. At $j=c$ only the
actual vector can be fully certified. Thus the total number of true predicates
is $2c+b$, where $b$ is the output bit. Apply the common thinning to the indexed
predicate with $\eta=1/(10(2q+1))$, guess the index once and sum the counts.
This is **one** polynomially bounded count. Dividing by $D$ and rounding gives
$2c+b$ exactly, so parity in the final deterministic predicate suffices.
This use of normalization avoids assuming a known common YES count from a bare
FewP witness. In particular polynomial Boolean combinations of NP predicates have
a single such census. The argument relativizes to existential oracle circuits.

**Signed and adaptive comparisons.** Always
$\mathrm{FewP/poly}\subseteq\mathrm{Few/poly}\subseteq\mathrm{SPP/poly}
\subseteq\oplus\mathrm P/\mathrm{poly}$, where SPP means a difference of
#P counts equal to the bit. For a predicate $p(x,c)$ of a count $c\le b$ use
\[
    \sum_{j=0}^b \binom cj\sum_{i=0}^j(-1)^{j-i}\binom ji p(x,i).
\]
Interchanging sums leaves only $i=c$ by binomial cancellation. Increasing lists
of accepting guesses count the outer binomials and the remaining signed
multiplicities have polynomial bit length. Reduction modulo two removes signs.

In fact $\mathrm{PH/poly}\subseteq\mathrm{SPP/poly}$ unconditionally, by the
isolation construction of [21C][21]. Given a bit represented as a signed gap
on $(x,w)$ with $m$ witness bits, take $8(n+1)$ independent affine binary
hashes at each output length $1,\ldots,m+1$. For a nonempty set of size $s$,
$k=1+\lceil\log s\rceil$ gives singleton probability at zero at least
$s2^{-k}(1-(s-1)2^{-k})\ge1/8$ by pairwise independence and the union bound.
Fix a simultaneous list for all inputs by $2^n(7/8)^{8(n+1)}<1$.
For the filtered counts $c_j$ the gap $1-\prod_j(1-c_j)$ is the existential
bit. Signed sums and polynomial products are gaps by expanding paths and
tracking sign, including filtered sums over witnesses. Complement by $1-g$.
Iterate a fixed number of times. Thus deriving PH in parity with advice from
(14) would miss the unconditional inclusion.

Write $\mathrm P^{(\mathrm{FewP/poly})}/\mathrm{poly}$ explicitly for an
advised machine querying a language with its own designated advice. Under
(14) this equals $\mathrm P^{\rm NP}/\mathrm{poly}$. SAT is available in
one direction and in the other take the oracle verifier advice for all
reachable lengths and send ordinary SAT queries. This gives no conversion to
a uniform FewP language on pairs containing **arbitrary** advice. The latter
would require an ambiguity bound on those inputs too. Smart PromiseUP queries
can implement a descending census. Ask for increasing lists of accepting guesses starting at the bound
and descending until the first yes. Every query actually asked has zero or
one accepting guess. This computes the count, also inside adaptive computations.
There is no free negative certificate in this procedure.

Even $\mathrm{PH}\subseteq\mathrm P^{\rm NP}/\mathrm{poly}$ would already
collapse PH uniformly to level three. Indeed for a $\Pi_3$ statement
$\forall u\exists v\forall w\ R(x,u,v,w)$ take the advised deterministic
NP-oracle decider for whether a prefix of $v$ can be completed for the
given $x,u$. Guess the advice at all required lengths. For all $u,w$ compute
a candidate $v$ by prefix extension with those deterministic queries and check
$R$. Correct advice works on true instances, and no advice works on false
ones. The deterministic NP-oracle matrix is in $\Pi_2$ by guessing transcripts
and certificates for the complementary computation and universally checking
negative answers. Merge quantifiers to get $\Sigma_3$, then complement and
induct. This applies a fortiori to a purported PH simulation in
$\mathrm P^{\rm FewP}/\mathrm{poly}$. An oracle for a polynomially bounded
**acceptance** problem and a general #P oracle play different roles here.
The one-sided premise does not supply that prefix decider by our arguments.
Even uniform NP = UP implies the premise. Compare
[Fortnow, open oracle problem 6.1](https://lance.fortnow.com/papers/files/open-oracle-survey.pdf#page=4)
and the stronger [unique selection of original solutions](https://epubs.siam.org/doi/10.1137/S0097539794268315).

### 3.3 A one-sided oracle barrier even against designated advice

There exists an oracle $O$ with
\[
 \mathrm{NP}^O=\mathrm{UP}^O,\qquad
 \mathrm{coNP}^O\not\subseteq\mathrm{NP}^O/\mathrm{poly}.             \tag{15}
\]
The first equality gives one-sided membership even with unit entries for existential
oracle circuits. Thus the implication to two-sided membership, or even to the negative
NP/poly certificates used by the two-prover argument in [23B §1.4][23], cannot
relativize. In particular (14) can hold with a strict gap between FewP/poly and Few/poly.
The oracle also excludes a deterministic advised decider for its existential problem
since complementation would contradict (15). It does **not** establish infinite PH.

**Rows.** At each $n\ge1$ use free queries of length $2n+1$ tagged 0, specifying
$x,z$ of length $n$. Independently per row $x$, take it empty with probability
$1/2$ and otherwise mark one uniform cell $z$. Also use a tag 1 for every
$l$-bit description $C$ of an existential oracle circuit. Each gate's full query
length is paid and their sum is at most $l$, by padding the syntax if needed.
The code row has $4l$ address bits, total query length $5l+1$. Independently
assign each row a uniform hidden address, whether or not it will be used. A
valid row is marked there iff $C$ has a satisfying guess in this very oracle.
Invalid rows are empty, other queries return zero. This is well-defined by
increasing length. Guessing the address is unambiguous. Every NP oracle machine
reduces uniformly to this existential circuit problem by time unrolling with
nondeterministic bits as inputs, using query gates for possible query lengths
and selecting the applicable answer. Padding costs polynomial size, giving the
equality. The language of **empty** free rows is in $\mathrm{coNP}^O$.

Fix a polynomial bound $s=s(n)\ge 2n+1$ on encoded advised nondeterministic
circuits, query lengths summed over gates, and guess lengths, enlarging it for
syntax as necessary. Work at one length, $M=2^n$ free rows. All data needed are
finite through length $s$. Here are two distinct conditionings in the proof.

**First expose actual answers.** For every circuit and every input accepted
choose one canonical accepting computation. Recursively expand each positive code
answer by a canonical satisfying guess and computation of its circuit, then do
the same for its positive code answers. No negative answer is expanded. Query
length summed over children of an expanded query is at most one fifth of the
parent length. Consequently at most $2s$ queries appear per proof tree, even
counting repetitions. Canonical choices use only actual answers.

Conditional on the free data and actual oracle table, unused addresses of all
inactive code rows remain independent uniform. In increasing order a row's
activity is forced by shorter answers, and conditioning on zero activity puts
no constraint on its address, including via later answers. For a fixed advised
circuit consider all its selected trees together. At most $2sM$ queries can
coincide accidentally with addresses of inactive rows with $l\ge 2n+1$.
The probability that at least $r$ **distinct** such rows have coincidences is
bounded by
\[
                 (2sM)^r 2^{-4(2n+1)r}.
\]
Choose $r=s^2$ (or enlarge the encoding bound to cover descriptions). Even
after the union bound over fewer than $2^{s+1}$ binary descriptions the error is
summable in $n$. Except on this event every description has a list of fewer
than $r$ exceptional inactive rows covering all those coincidences.

**Now fix raw addresses and all free data except the length-$n$ block.**
These are independent of that block. Do not condition on the success of the
first test. Enumerate every description and every candidate exception list of
at most $r$ row names of length at most $s$. For each, build a nondeterministic
query procedure with unlimited fixed background data but only $2s$ queries
to the random block on any path. Use actual answers for code descriptions
shorter than $2n+1$, since they cannot depend on the block. At longer code
rows, answer zero off the raw address, on invalid rows, and on listed rows.
At an unlisted valid address match **require** a guessed satisfying computation
by the same recursive procedure and return one, rejecting that path if the
proof fails. All remaining choices and queries are simulated literally.

On any actual block for which the list is a true exception list of inactive
rows, this procedure is sound by induction on query length. A supported one
really has a satisfying guess and all zeros returned are true zeros.
The expanded trees retain all the chosen accepting paths because
every negative address match that would have needed a proof has been listed.
Thus a successful advised emptiness circuit, unless in the first exceptional
event, yields a successful member of this second enumeration. No soundness
on blocks with false lists is needed. This is why one can union-bound over
lists independent of the block, without revealing its active code answers.

**Bound on any fixed procedure.** Put $q=2s$ and
$k=\lfloor M/(1000q)\rfloor$. Independently select $k$ input rows uniformly
without replacement. Suppress paths just before querying any *other*
selected row. Conditional on the selected set and outside data these restricted
tests are independent. Each fails with probability at least $1/3$ eventually.
Indeed if it rejects on empty it errs with probability at least $1/2$, and
otherwise one accepting path on empty survives the random singleton except
with probability at most $q/M$. For the total failures $F$,
$\Pr(F\le k/8)\le2^{k/8}(5/6)^k=\exp(-\Omega(k))$ by the moment of $2^{-F}$.

Conversely on any globally successful block choose one accepting path for
each empty row. Conditional on selecting its row, that path is suppressed
with probability at most $q(k-1)/(M-1)$. Rejecting rows stay rejecting.
By Markov at least half the selections give $F\le k/8$. Thus global success
has probability at most $2\exp(-\Omega(k))$. This works even for unlimited
background data independent of the block. There are only $2^{\mathrm{poly}(s)}$
enumerated procedures for fixed background, so the total probability is
summable. Adding the first exceptional probability and taking tail sums shows
almost sure eventual failure of every fixed polynomial bound. Intersect over
countably many bounds. This proves (15).

In particular there is no inference here that PH collapses or stays infinite
under the one-sided hypothesis. A universal quantifier could range over every
hidden address. The small family of chosen proof trees is specific to the
NP/poly target. This obstruction is compatible with the two-sided result and
with the different oracle separating $\mathcal N$ from FewP/poly in [23B §1.3][23].

## 4. Reproduction and limits

Run [the stdlib probe][probe] from the repository root with assertions enabled.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -W error -B rhofloor/sketches/blueprints/seam_24b_unrestricted_nonneg_volume_amplification_and_sat/probe_seam24b.py)
~~~

The script checks for one pinned CPU and at most one GiB of virtual memory.
The deterministic seeds are 240326 and 240327. No files are generated.

| Section | Checks and observations |
|---|---|
| 1.1 | All entries by exact sums, both systems and both gadgets. The 8,776 halves give 2,896 candidate right preimages across 24 distinct permuted targets, none feasible. All 1,152 sliced two-copy tests have fooling sets of size five. |
| 1.1 | Twelve of 24 mixed-arm permutations pass the middle support test. All 3,125 five-site colorings, 2,772 relay cases and the partial three-by-three counterexample with an eight-rectangle square cover are checked. |
| 2.1 | All 485 nonempty zero-avoiding product supports on four pivot bits over all partitions, 10,000 weighted rank-one squares, 1,140 conditional swaps and a 191-term normalized example with varying partitions. There are 88 oriented overlaps if one drops the 00 safeguard. |
| 2.2–2.5 | Five-cycle map obstruction with prefix pruning, crossover, grid cuts, tree cost series, small two-bank truth tables, 360 varying product laws in 60 mixtures and a 64-bit systematic code of distance 16 under 20 partitions. |
| 3.1 | All 64 entries of the quadratic-field example (22 ones), eight private-line overlap constraints, a rational functional on complete products and a failure on separate factors. Four even-parity lattice products and 24 symbolic box layouts through twelve squarings. |
| 3.2–3.3 | All 2,122 truth-table and answer-vector pairs through three parallel queries, 2,048 finite differences, and 288 tiny oracle computations over 20 conditional fibers, 88 affected by hidden-address coincidences. |

The finite proofs are the local tests in §1.1 and the five-cycle obstruction in §2.2.
The other checks are falsification controls. The three-row oracle toy uses one-bit raw
addresses to make collisions frequent and checks the recursive abort rule, without
modeling the asymptotic length budget. Entropies, fidelity and their numerical bounds
use floating point with tolerance. Support, rank, coefficient and counting
certificates use exact arithmetic. The tiny graph tests do not certify a spectral
gap or the separator theorem.

The main remaining gap is unrestricted growth. The information estimate forces
linear cost for an adaptive decomposition into small pieces. A linear-size expander
can already afford linear cost. The five-cycle obstruction detects incompatible
joint laws even with enough capacity separately, but supplies no amplification to
a superlinear lower bound on arbitrary topologies. The decision and coefficient
questions in §3 remain distinct from both geometric tests.

[23]: ../seam_23b_nonneg_volume_n_closure_and_lower_bounds/SEAM_REPORT.md
[22]: ../seam_22c_nonquadratic_compressors_and_noncancellative_volume/SEAM_REPORT.md
[21]: ../seam_21c_np_trivalent_escape_and_avoidable_selector/SEAM_REPORT.md
[probe]: probe_seam24b.py
