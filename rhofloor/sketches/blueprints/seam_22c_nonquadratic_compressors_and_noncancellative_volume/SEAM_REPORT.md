# Seam 22C · Splitting positions, exact positive sums and fixed maps

## Decisions

| Attack | Verdict | What survives |
|---|---|---|
| 1a | **MUTATE** | Fractional *mass* alone admits zero backward energy. Counting the sources of each column, or charging dispersion, restores a sharp exponential obstruction. Free incidence splitting loses the old tensor. |
| 1b | **KILL** for the dual full-ball method | For width power $p$ and conjugate $r$, the sharp asymptotic necessary ratio without extra dispersion is $k/\nu\ge\max(2,r)$. This includes a second, Euclidean test when $p>2$. |
| 1c | **ESCALATE** | A simultaneous random flattening forces $G=\Omega(q^2)$ for bounded-degree symbolic forests with few different placements and $O(P_0)$ public bits. No moment or backward hypothesis. The first term of 21B (14) alone gives only a sufficient budget. |
| 2a | **ESCALATE** | Even unbounded positive real entries give at most FewP/poly, by rounding **path log weights** and thinning. Both inclusions between UP/poly, this model and FewP/poly can be strict relative to one oracle. |
| 2b | **MUTATE** | Uniform parity gives $\oplus$P, signed integers give SPP. Exact complex encodings matter. Uniform hardness on SAT would separate P from NP. |
| 2c | **ESCALATE** | For $m,S=O(n)$, signed integer volume $O(n^3)$ with linear-volume hash graphs, and binary field volume $O(n^2\log(2n))$ with only $O(n)$ tests. |
| 3a | **KILL** sparse occurrence counting, **MUTATE** shared encoders | A geometric series replaces the dense factor. Even very sparse lists pay $b$ per bit in a full base. Shared circuits have a different conditional frontier. |
| 3b | **KILL** generic triangularity, **MUTATE** to a circuit restriction | Even minimal AND histories and balanced nonlinear predicates can carry the obstruction. A cut-rank condition on the actual affine history gives a concrete bypass. |

All claims below are mathematical arguments or explicitly delimited inputs.
I do not decide ports, the optimal unrestricted rate of $H$, SAT membership
in the positive model, or an unrelativized class separation.

### Conventions and inputs

Logs are binary unless written $\ln$. A bit tensor has one binary index per leg.
Multiply the entries and sum over each internal wire once. Count vertices and
wires including named exterior legs, with at most three legs per vertex. A
batch is the product on separate exterior inputs, with arbitrary joint networks.
A Boolean circuit of $S$ binary gates and $n$ inputs has a network of volume
$O(S+n)$ by gate consistency tables, equality trees, acceptance pins and unary
ones for unused inputs. There are at most two input uses per gate and a unique
extension before the output pin. This works in every model below. Uniform
families require uniform descriptions of the circuits being compiled.
MC counts binary ANDs over $\mathbb F_2$ with affine operations free.

The local starting texts at `01a19ff` are
[21B §§3–5](../seam_21b_breaking_sqrtlog_and_ports_clock_wall/SEAM_REPORT.md#L363),
[Track 103 §3](../../frontier_tracks/track103_seam21b_lp_sqrtlog_highgirth_and_coarse_p/PROOF_DRAFT.md#L165),
[20B §§3–5](../seam_20b_compressor_wall_and_qp_clock/SEAM_REPORT.md#L267)
and [21C §1](../seam_21c_np_trivalent_escape_and_avoidable_selector/SEAM_REPORT.md#L16).
I use the polynomial-clock predicate bound of 21B §4, the no-ports Fourier
bound of 20B §6 and the **fixed-aspect** rank upper theorem as quoted in
21B §5.2 only for comparisons. Their upstream geometric and complexity
inputs are not re-proved here. The new obstructions and finite constructions
below do not require trusting a matrix multiplication exponent lower bound.

## 1. Widths, positions and tree parity

### 1.1 Which power goes backwards?

Use positive edge masses $m_e$ summing to one at each block boundary.
Write $D$ for oriented differences. For $1<p<\infty$ put
\[
 r=p/(p-1),\qquad W_p(w)=\sum_e |w_e|^p/m_e^{p-1},\qquad
 E_r(f)=\sum_e m_e |D_e f|^r .
\]
The support function of $W_p\le1$ on nonnegative lengths $d$ is
$(\sum m_e d_e^r)^{1/r}$ by Hölder, attained by $w_e\propto m_e d_e^{r-1}$
unless all lengths vanish. Allow signs for scalar differences.

Take a finite history law $h$ and row-stochastic kernels $A_h$ from old
vertices to final sites. Entries are nonnegative. A whole-position history
has one 1 per row. Test
\[
 F=\mathbb E_h A_h f_h,\qquad E_r(F)\le\Theta\,\mathbb E_h E_{r,h}(f_h)
                        \quad\text{for all real assignments }f_h.       \tag{1}
\]
The child graph and functions may depend on the history. Conditioning
backwards composes kernels by multiplication and multiplies uniform bounds
on the factors. Intermediate laws can depend on all past choices.

For precision the least $\Theta$ equals the following quantity raised to $r$.
For each $W_p(w)\le1$ minimize $(\mathbb E_h W_{p,h}(u_h))^{1/p}$ subject to
$D_h^T u_h=A_h^T D^T w$ for each positive-probability history, then take
the supremum over $w$. Infeasibility gives infinity. Indeed the functional
$\mathbb E_h\langle A_h^TD^Tw,f_h\rangle$ must vanish on the joint difference
kernel. On its image with the weighted $r$-norm extend the functional
without increasing the norm by finite-dimensional Hahn–Banach. The full
dual consists exactly of pairings $\mathbb E_h\langle u_h,D_h f_h\rangle$
of the indicated norm. Taking both suprema gives the formula.
This is a signed divergence problem, with no requirement of simultaneous
positive paths for every commodity.

Here is the full-ball analogue of 21B (8). Before grouping, suppose the
old demand metric $r$-energy is at most $H$ times the supply one on the
averaged lifts. This is an assumption, also for any fresh roles. A supply
edge of mass $a_e$ retained in slots of total mass $s_{he}$ pays
$(a_e/s_{he})^{p-1}$ times its former width energy under proportional
splitting. A killed edge costs zero and has zero lifted difference. Slots
are disjoint. The guarantee that some layout costs at most $b$ on every
unit supply ball gives a law with
$\mathbb E_h {\bf1}_{\rm kept}(a_e/s_{he})^{p-1}\le b$ for every edge,
by finite minimax on the shares $|w_e|^p/a_e^{p-1}$. Conversely average
and select. Weighted Hölder then gives
\[
 a_e|\mathbb E_h\Delta_{he}|^r
 \le b^{1/(p-1)}\,\mathbb E_h s_{he}|\Delta_{he}|^r.
\]
Thus $\Theta=H b^{1/(p-1)}$ suffices. The dual conversion budget is
$H^{p-1}$ on width energy by the support function calculation. With
$\tau=H^{p-1}b=2^{-p\nu}$ the backwards factor is $2^{-r\nu}$.
Larger certified factors can include slack. This calculation neither
constructs a nonquadratic tensor conversion nor proves (1) for a selector
proof that tests only correlated feasible terms. If one simply postulates
a *metric* power $p$ with factor $2^{-p\nu}$, the next two subsections
with $r$ set to that power give $k/(p\nu)\ge\max(1,2/p)$ under the
support bound. This is a different convention from putting $p$ on widths.

### 1.2 Two simultaneous obstructions

Use an input with $N$ positions, one orientation of each edge of a simple
$\Delta=2d$ regular graph, $d\ge2$, with uniform edge mass, girth $>M$.
For existence, on reduced words of length at most $\max(M,2)$ extend
partial right multiplication by each of $d$ free generators to a permutation
by matching the unused domain and range. Inverses extend the inverse
actions. Every nonempty reduced word of that length or shorter moves
the empty word. The Cayley graph of the finite permutation group with
these positive generators has the required property, since a short cycle
would give a reduced relation. Disjoint lanes preserve it.

Put $a=\max(r,2)$ and $\alpha=r/a=\min(1,r/2)$. Equation (1) holds also
with norms in $\ell_a$ raised to $r$. For $a=r$ sum coordinates. For
$a=2$ use the same standard Gaussian linear functional on all sites and
histories, integrate and divide by the positive absolute $r$-moment of
one standard normal. Rotational invariance gives the identity.

**Whole positions.** If every fiber has size at most $M$, then
\[
                 \Theta\ge (1-1/d)^r M^{-\alpha}.                   \tag{2}
\]
Use the vector of indicators of the fiber at each site. Child differences
have $a$-power at most $2M$. In the two endpoint coordinates the mean
difference has absolute value the separation probability $s_{uv}$.
Every partition has at most $N$ internal edges by the forest property.
Thus $\mathbb E_{\rm edge}s\ge1-1/d$, and Jensen gives (2).
The same proof with just coordinate sums gives $(1-1/d)^r/M$,
weaker when $r<2$. A random *function* chosen before the child assignments
obeys this result even if there is no common partition.

**Genuine fractional kernels.** Write $A$ for a realized kernel. For
each column $z$ choose a threshold $t_z\ge0$ so that
$u_v=(A_{vz}-t_z)_+$ is supported on at most $M$ vertices. Let
$\eta=N^{-1}\mathbb E_h\sum_{z,v}(A_{vz}-t_z)_+$. Then
\[
        \boxed{\quad \Theta\ge (c\eta)^r M^{-\alpha},\qquad
 c=\frac{4(b-1)}{b^2}\frac{(1-2/\Delta)^2}{2},\quad b=a/(a-1).\quad}       \tag{3}
\]
For a nonempty truncated column use the nonnegative vector
$f_z=u^{b-1}/\|u\|_b^{b-1}$ of $a$-norm one, and zero otherwise.
Child differences have norm at most $2^{1/a}$. With $P$ the simple walk,
\[
 \langle A_{\cdot z},(I-P)f_z\rangle
 \ge \langle u,(I-P)f_z\rangle \ge c\|u\|_b
 \ge c M^{-1/a}\|u\|_1 .
\]
The first inequality follows edge by edge by monotonicity of both the
clipped remainder and $f_z$. For the second, Cauchy on the integral of
$t^{b/2-1}$ between $x,y\ge0$ gives
$(x-y)(x^{b-1}-y^{b-1})\ge4(b-1)(x^{b/2}-y^{b/2})^2/b^2$.
For $g=u^{b/2}$ integrate the forest boundary inequality over levels of
$g^2$ to obtain
$(\Delta-2)\sum g^2\le\sum_{uv}|g_u^2-g_v^2|
\le(\sum_{uv}(g_u-g_v)^2\,2\Delta\sum g^2)^{1/2}$.
Divide by $\Delta$ in the Dirichlet form. Finally the average over both
orientations $(v,w)$ of $F(v)_v-F(w)_v$ is the expected sum of the
column pairings divided by $N$. The two endpoint coordinates and convexity
give mean edge $r$-power at least $2^{r/a}(c\eta M^{-1/a})^r$.
This proves (3). No sharp finite prefactor is claimed there.

Several cases follow for a block with $\kappa=2^k$ at depth $\ell$.

* Bounded **support** $\kappa$ per column gives $M=\kappa^\ell,\eta=1$.
  As in 21B, require inputs of the stated girth at every depth, with the
  input size allowed to depend on depth. The same requirement applies
  to the larger $M$ in the dispersion bounds below.
  Taking roots in (2) or (3) gives $\theta\ge\kappa^{-\alpha}$ for a
  repeatable (1) with $\Theta=\theta^\ell$. In width notation this is
  \[
                 k/\nu\ge\max(2,r),\qquad
                 k/(p\nu)\ge \max(2,r)/p.                          \tag{4}
  \]
  In particular $p>2$ can lower the second ratio below one in this
  relaxation. The clock still pays the first ratio.
* Column **mass** at most $\kappa$ and at most $s$ positive entries
  per row give $M=\lceil2(\kappa s)^\ell\rceil$ by taking
  $t_z=1/(2s^\ell)$, since column mass and row support bounds multiply.
  At most half the total mass is lost. Replace $k$ in (4) by
  $k+\log s$. More generally any subexponential row dispersion in the
  final kernels is harmless in this argument. For example, if for a
  uniform vertex and random history the average row entropy is $o(\ell)$,
  the mass on entries below $2^{-\epsilon\ell}$ is $o(1)$ by Markov on
  self-information. Threshold at half this value, take
  $M=\lceil 2\kappa^\ell 2^{\epsilon\ell}\rceil$ and let $\epsilon\downarrow0$.
* With only column mass, send every row uniformly to the same $N/\kappa$
  sites. Then $F$ is constant and $\Theta=0$ works. This is an actual
  counterexample in the averaged-kernel model. Sampling a function
  first and allowing the child assignments to see it changes the test.
  There is no faithful tensor interpretation of averaging away all data.
* A free routing of incidences can instead put each edge's two ends at
  its own site, for zero separation and load two, or pack several such
  pairs together. Even $N/\kappa$ sites suffice when divisible, with
  $d\kappa$ pairs per site and fractional load $\kappa$ charging
  $1/(2d)$ per incidence. This ignores the vertex factor. A two-bit
  equality has rank two and cannot be represented as a product of two
  disconnected unary factors. A sum of layouts, paid ties or another
  consistency mechanism needs its own proof. Section 1.5 prices one
  such interface independently of (1).

### 1.3 Sharpness in the backward problem

For each integer $\kappa,s\ge1$ put $L=\kappa s$. Whenever $L\mid N$,
partition the vertices uniformly into labeled groups of size $L$.
Give each group $s$ distinct sites and send each of its members uniformly
to those sites. Every row uses $s$ and each column has mass $\kappa$.
On *any* regular input one can get
\[
                         \theta\le C_r L^{-\alpha}.                 \tag{5}
\]
The child graphs can have constant degree and uniform mass. Thus (3)
has the correct power even when $s$ grows, and the $\log s$ price cannot
in general be deleted. This is an upper construction for (1) only. Its
layout law can have enormous description cost.

Here are details. On each child set use 16 permutations as directed
arcs so that every set of size $j$ at most half the order $n'$ has at
least $j$ outgoing arcs. For independent permutations the chance of
any failure at size $j$ is at most
$\binom{n'}j\binom{16j}j(j/n')^{15j}
\le(16e^2(j/n')^{14})^j$ by choosing the required internal hits,
sampling without replacement. Summing gives less than one. For either
positive or negative part $g$ about a median, integrate the cut bound
over $g^r$ to get
$\sum g^r\le\sum_{uv}|g_u^r-g_v^r|
\le r(\sum_{uv}|g_u-g_v|^r)^{1/r}(32\sum g^r)^{1-1/r}$.
This controls distance from the mean in uniform $r$-norm by $O_r(E_r^{1/r})$,
using the triangle inequality and Jensen to replace the median.

Pair $F$ with an arbitrary mean-zero vector $y$ in uniform $p$-norm.
The adjoint averages $y$ on each group and repeats that average at
its $s$ sites, since the measures are uniform. Its $p$-norm over
histories and sites is at most
$C_p L^{-\min(1/2,1/r)}\|y\|_p$.
Indeed sampling $L$ without replacement costs no more in $p$-moment
of the sum than sampling with replacement. To see it, first choose the
uniform $L$-subset. Draw the equality pattern of $L$ independent indices
from $N$ and inject its distinct labels uniformly into the subset.
The unconditional sample is iid and its conditional expected sum is
the subset sum. For iid centered draws subtract independent copies
by Jensen, then randomize signs of the independent symmetric differences.
For $p\le2$ the conditional $p$-moment is at most
$(\sum |x_i|^2)^{p/2}\le\sum |x_i|^p$. For $p>2$ expand the next even
moment $2h\ge p$. Only even multiplicities survive, yielding at most
$(2h)!(\sum |x_i|^2)^h$, then use
$(\sum |x_i|^2)^{p/2}\le L^{p/2-1}\sum |x_i|^p$.
Divide by $L^p$ and take roots. Subtract child means in the pairing,
use Hölder and the child estimate, and dualize (center an arbitrary
test vector at cost at most two). On the input the edge $r$-norm is
at most twice the vertex norm about its mean, proving (5).

Repeat with independent partitions, taking the initial size divisible
as needed and using degree 16 throughout (loops and multiplicities
allowed at intermediate stages). For example, with $p=2$ and $s>C_2$
this has $\theta<1/\kappa$. Hence **yes** to a numerical escape with
persistent fractional spread. There is no corresponding saving in a
whole-factor forest proved by this example.

There is even a finite violation with nonconstant pullback. Take two
disjoint copies of the point-line incidence graph of the projective
plane of order three, $N=52$, $\Delta=4$, girth six. Split a random
partition into two groups of 26 as above with $\kappa=2,s=13$.
Give the child graph the independent uniform pair law. At $r=2$ the
mean square adjoint group average of a centered $y$ is exactly
$(N-L)/(L(N-1))$ times its mean square, by expanding the square and
using $\sum_{i\ne j}y_i y_j=-\sum_i y_i^2$. The input edge energy is
at most four times vertex variance and child energy is twice variance.
Thus $\theta=2/51$ suffices, violating $2\theta\ge(1-1/2)^2$.
Functions nonconstant in just one history can give nonconstant $F$.
This example bounds column mass by two, with support 26.

### 1.4 What moment truncation actually buys

This subsection is conditional on the layer estimates. Let $P_i=P_0\kappa^{-i}$,
$q=2^{\nu\ell}$, $B\asymp q$, $0<\nu<k$, and
$\mathcal L_{i+1}\le2^{-p\nu}\mathcal L_i+O(B^p P_i^p)$ for width
energy $W_p$, with $\mathcal L_0=O((BP_0)^p)$. This is the power analogue
of the coarse public units of 21B (11). All constants are fixed, including
$p$ and the number of local substeps. Summing the geometric series of
ratio $2^{p(\nu-k)}<1$ gives $\mathcal L_i=O((BP_0)^p2^{-p\nu i})$.
Hölder bounds the final total width by $O(BP_0/q)$. With masses
$\asymp1/P_i$, bounded multiplicity and node loads $f_v$ bounded by
a constant times $B$ plus a bounded list of nearby widths as in 20B (10),
\[
 \sum_{v\text{ at }i} f_v^p\lesssim P_i B^p+\mathcal L_i/P_i^{p-1}
 \lesssim P_0B^p R^i,\qquad R=\kappa^{p-1}2^{-p\nu}.                  \tag{6}
\]
An index shift by a fixed number of layers changes only constants.
Expose every node above $G$ and condition on the exposed strings.
Postorder tabulation of the residual sums conditioned on parent arguments
takes at most $2^G$ assignments per node. A repeated exposure is checked
for equality. The total exposed width is at most $G^{1-p}$ times the
sum of (6). For an $O(P_0)$ bill this gives the sufficient scale
\[
 G_{\rm mom}\asymp(q^p\sum_{i=0}^\ell R^i)^{1/(p-1)}
 \asymp
 \begin{cases}
 q^{k/\nu}&k>r\nu,\\
 q^r(1+\log q)^{1/(p-1)}&k=r\nu,\\
 q^r&k<r\nu .
 \end{cases}                                                       \tag{7}
\]
This recovers (14). A clock with $w=\lceil\log n\rceil$ can afford
$G=O(w)$ for polynomial-time tabulation. The higher-moment first term
$q^r$ can be below $q^2$, but (4) retains the quadratic floor.
A second moment alone does not imply (6) for larger $p$ at that rate.

Three falsification checks on necessity are useful.

1. With just (6) a level may have a fraction of order $(B/G)^p$
   of its initial nodes loaded at $2G$, the rest zero, for $G\ge B$,
   with arbitrarily large $P_0$. This makes Markov sharp up to constants
   for that abstract level. Real stack leaves have $O(B)$ loads.
   For a known bound $f_v\le C_0 B C^i$, $C>1$, the sum can start at
   the first level with $C_0 B C^i>G$. For $R<1$, writing
   $\delta=-\log_C R$, this yields a sufficient
   $G\asymp q^{1+1/(p-1+\delta)}$ since the retained sum is
   $O((G/B)^{-\delta})$ for $G\gtrsim B$. Thus even for $p=2$ the
   purported necessity of the *first term* in the hypothetical
   subcritical regime is false as an inference from that estimate.
2. Uniform loads $f_i=B(\kappa/2^\nu)^i$ saturate (6), including at the
   last level where the total is $\asymp P_0$. If $G=o(q^{k/\nu})$,
   take the earliest level above $2G$ (or level zero). Its distance
   from the last level tends to infinity and its total relative to
   $P_0$ grows like $2^{\nu(\ell-i)}$. Even exposing just the excess
   cannot work at this cap. Rounding up to integers costs a fixed factor.
   These deterministic loads have no upper outliers. They witness a
   limitation of a load-only guarantee, with no claim of term feasibility.
3. If instead the fraction above $x f_i$ is $\le C_1 e^{-c_1 x^\beta}$
   for every $x\ge1$ with fixed $\beta,c_1>0$ (including exponential
   and sub-Gaussian tails), then $G\asymp f_\ell$ suffices. Integration
   of the tail, including its boundary term, bounds the exposed cost by
   $O(P_0)\sum_{j\ge0}2^{\nu j}\exp(-c_2(\kappa/2^\nu)^{\beta j})$,
   finite for sufficiently large constant prefactor in $G$.
   This also follows from a bounded exponential moment by Markov.
   At equality this removes the log penalty in (7). There is no
   independence assumption on execution histories that gives this for free.

The next theorem rules out a genuine faster **symbolic forest** even
with an arbitrary nonlinear potential, entropy accounting or perfect
deterministic truncation.

### 1.5 Simultaneous rank cuts through a forest

Take an undirected cubic graph on $N$ old positions with at most $5|S|/4$
internal edges whenever $|S|\le M$. Use a bundle of $B$ independent
bit equalities per edge. The terminal tensor has a separate open string
at **each end** of each bundle. Think of this as the coefficient kernel
before inserting arbitrary old factors. Let it equal a sum of at most
$2^U$ terms over a field. For each term, after public choices, require
the following.

* There is a partition into pieces of at most $M$ old positions.
  There are at most $D$ **distinct partitions** over the terms.
* Fixing at most $Z$ further binary indices makes the term a product of
  arbitrary local tensors, one per piece, summed over those indices.
  All the half-strings of one position belong to its piece. It also
  suffices for at most $b_0$ positions per partition to be exceptions,
  as detailed below. Local sums, nonlinear checks and cancellation are free.

There are absolute $c,c'>0$ such that if $\log D\le c'N/M$ then
\[
                  U+Z\ \ge\ B(cN/\sqrt M-3b_0).                    \tag{8}
\]
For exceptions we use a nominal partition, then allow the $3b_0$
half-strings to move or split their bits among pieces. New pieces are
allowed. The factorization after fixing indices still has to hold.

**Proof.** Orient each original edge independently by a fair sign. Put
one end on each side of a flattening according to this orientation.
The entire kernel has rank $2^{B|E|}$ for **every** orientation.
For a fixed partition let $X_C$ be the number of left ends minus right
ends in piece $C$. Internal edges cancel, and $X_C$ is a sum of $h_C$
independent signs, where the boundary size $h_C\ge |C|/2$.
Hölder with second moment $h_C$ and fourth moment at most $3h_C^2$
gives $\mathbb E|X_C|\ge\sqrt{h_C/3}$. Consequently
$\mathbb E\sum_C |X_C|\ge N/\sqrt{6M}$. Reversing one edge changes
the sum by at most four. In the martingale of conditional expectations
the two equally likely next values differ by at most four. Thus each
centered increment has conditional exponential moment at most
$\cosh(2t)\le e^{2t^2}$ by the power series. Multiplication and
optimization in $t$ give lower tail $\exp(-u^2/(8|E|))$ at deviation
$u$. At half the stated lower bound on the mean, this is at most
$\exp(-N/(288 M))$. Union bound, for instance with $c'=1/600$,
gives one orientation for all partitions.

A product across pieces has rank at most the product of the smaller
local dimensions. Its log rank is at most
$B|E|-(B/2)\sum_C|X_C|$. Moving one bit can decrease the sum of
absolute bit imbalances by at most two. Summing the ranks over
public terms and further assignments gives (8) with $c=1/(4\sqrt6)$.
The cut separates half-indices even within a vertex. Their arbitrary
joint local tensor has already been charged by its smaller dimension.
A cut separating only entire vertices would miss this argument.

**Graphs in the right size range.** Cubic girth $>M$ suffices, using
three involutions on reduced words (prepend or cancel the corresponding
letter within the ball and fix unmatched boundary words), then the
Cayley construction. For a graph of prescribed even order $N=2m$ one
can take three independent matchings from one bank to the other and
permit parallel edges. For any fixed set of $j$ vertices and
$h=\lceil5j/4\rceil$ prescribed internal hits at distinct left incidences,
the probability is at most $(j/m)^h$ by sampling without replacement.
For $j\le\delta m$ a union bound over sets and hits is at most
$\binom{2m}j 2^{3j}(j/m)^h\le(16e(j/m)^{1/4})^j$.
Choose absolute $\delta>0$ small enough to sum to less than one.
Thus even $M\le\delta m$ is available. Disjoint copies preserve the
property. This avoids any exponential girth requirement at a logarithmic
or larger clock. Bounded padding of isolated dummy positions can be
discarded when counting pieces and their marked vertices.

**Forest corollary.** Consider a sequence $B\asymp q\to\infty$ with
$B^2=o(N)$, public cost $U\le C N$, and $\log D=o(N/B^2)$ for the
partitions used below. Suppose that after conditioning, the residual
network is a bounded-degree forest of local tensors, each connecting edge
having at most $G$ bits. Each old position marks a node holding all
its half-strings. Allow a bounded number of marks per node. Alternatively
an old position may occupy a connected subtree, with bounded vertex
and edge overlap, using one marker in it. Count every public shared bit
or exposed heavy assignment in $U$ along with the description of the
summand, including multiplicity. A forest may be disconnected.

Choose $M=\lfloor\epsilon B^2\rfloor$. Cut $O(N/M)$ tree edges so that
every piece has at most $M$ markers. Root each component. From the bottom,
detach a subtree when its remaining marker count first reaches
$\lfloor M/(2\Delta')\rfloor$, for a fixed upper bound $\Delta'\ge2$
on tree degree. Child remainders and the bounded local count give at
most $M$ markers for large $M$. Each cut removes $\Omega(M)$ markers.
The last root remainder fits. Use a fixed rule on each unweighted
skeleton so the count of partitions is bounded by the skeleton count.
Cutting through a connected representation disrupts only $O(N/M)$
old positions by the overlap bound. Thus $b_0=O(N/M)$ and
$Z=O(GN/M)$ by summing over the cut strings. Equation (8) implies
\[
              C+O(G/M)\ \ge\ cB/\sqrt M-O(B/M).
\]
Fix $\epsilon$ sufficiently small in terms of $C$ and then take large
$B$. This proves $G=\Omega(B^2)$. The same reasoning works on a fixed
original skeleton if exposure merely pins or deletes edges. One can
cut that skeleton and ignore the deleted links. A high-degree tensor
with *total* incident width at most $G$ can first be made trivalent
by carrying tuples up a binary tree of width at most $G$, keeping the
table at its top. This observation concerns connector arguments, and
does not license a free split of the marked exterior positions.

**Application and boundary.** In 21B the equality conversion precedes
inserting the original factors. Retain all original half-indices as
symbolic inputs of their local maps, as in 20B §4.3. A coarse history
has $O(P_0)$ bits by (12), and final shared bits and exposed heavy bits
are $O(P_0)$ at the targeted gain. The choice of forest uses only
$2^{O(\ell)}$ layout patterns. In a regular stack on a cubic graph,
one positive direction per edge suffices, and $N=\Theta(P_0)$ counts
real stacked positions, including lanes. With $B\asymp q$, choosing
enough positions so $B^2(1+\ell)=o(N)$ gives exactly the preceding
obstruction. It applies to any proposed replacement retaining these
properties. In particular $G=O(w)$ forces $q=O(\sqrt w)$ even if a
different potential certifies a faster block. Polynomially many positions
of sufficiently high degree in $n$ suffice for fixed polynomial $q$
in the graph construction (here degree in $n$ refers to the size bound).

The symbolic requirement matters. The proof does not charge the old
half-strings as ordinary public data. It requires the equality identity
as a tensor before the old tables are plugged in. A solver for a particular
closed scalar, arbitrarily many term-dependent partitions, freely scattered
parts of one vertex without connected ties, or an algorithm tabulating
a wider edge by some other method, is outside this corollary. It gives
no unconditional time lower bound for deciding a language.

## 2. Exact trivalent volume

### 2.1 Arbitrary nonnegative real entries

Write $\mathcal N$ for languages with one polynomial-volume network
per length over $\mathbb R_{\ge0}$ having value exactly the characteristic
bit. Advice may depend on length. We count volume, with no price on
precision. UP and FewP use respectively at most one and at most polynomially
many accepting paths on **every** input, with a positive count on members.
The slash convention allows polynomial binary advice.

**Exact normal form.** Membership in $\mathcal N$ is equivalent to
having polynomially many nonnegative parameters $\lambda_i$ per length
and a polynomial-size Boolean circuit on $(x,y)$ computing an enable
bit $e$ and subset bits $b_i$, with $|y|$ polynomial, such that
\[
 \sum_y e(x,y)\prod_{i:b_i(x,y)=1}\lambda_i={\bf1}_L(x).             \tag{9}
\]
Use one parameter per table entry, select its index by local lookup and
use the internal bits as $y$. Conversely use unique circuit traces and
a unary table $(1,\lambda_i)$ on each selector, summing $y$ once.
This also gives an arithmetic feasibility formulation with strictly
positive variables after disabling zero paths. There is no requirement
of one distinguished witness. For entries 0 and 1 the model is exactly
UP/poly. With polynomial-bit nonnegative rationals it is exactly
$\mathrm{LWPP}^+/\mathrm{poly}$, meaning a #P count equal to zero
or a fixed positive integer $D_n$ of polynomial bit length supplied with
the advice. Clear all table denominators by a common factor per vertex
and count the product of the selected integers by guessing a smaller
nonnegative integer, with zero multiplicity for zero. Conversely divide
the path count by $D_n$ with a scalar pin. See the
[positive length-target definition in Hemaspaandra et al., §5](https://arxiv.org/pdf/1711.01250#page=17).
One can realize the division also by constant unary tables with a pinned
input. Arbitrarily long rational descriptions do not qualify for this
particular argument.

**Real algebraic entries suffice exactly** without a change of topology
or zero pattern. No bit bound is asserted. At a fixed length put aside
the zeros and take a maximal algebraically independent sublist $t$
of the positive entries over $\mathbb Q$. Adjoin the remaining entries
in sequence by their monic minimal polynomials over the preceding field.
Each polynomial is separable in characteristic zero, so the chosen real
root is simple. Express its coefficients in the power basis of the
preceding tower with rational functions of $t$ as coefficients. Near
the given tuple all denominators stay nonzero and the chosen roots
continue as real continuous functions by the implicit function theorem,
one adjunction at a time. The finitely many identities giving the
required exterior values persist. Indeed reduce each polynomial identity
by these monic equations from the last adjunction backwards. The resulting
coefficients in the tower basis vanish identically as rational functions
by linear independence and algebraic independence of $t$. Avoid their
finitely many denominators as well. Choose rational $t'$ in this
neighborhood preserving positivity. The continued roots are now algebraic
by the tower construction. Thus (9) with arbitrary positive algebraic
parameters after zero disabling is also an exact characterization.

**Theorem.** Without any precision restriction,
\[
 \mathrm{P/poly}=\mathrm{RP/poly}=\mathrm{BPP/poly}
 \ \subseteq\ \mathrm{UP/poly}\ \subseteq\ \mathcal N
 \ \subseteq\ \mathrm{FewP/poly}\ \subseteq\
 \mathrm{NP/poly}=\mathrm{MA/poly}.                                \tag{10}
\]
For the randomized equalities, amplify by a polynomial number of independent
majority trials until error is $<2^{-n-h-1}$ for each fixed input and
Merlin string of length $h$ (take $h=0$ for BPP). For example with
error $1/3$ the probability of at least half failures in $l$ trials is
at most $(2\sqrt2/3)^l$ by Markov on two to the number of failures.
Union bound fixes all coins and leaves at most the Merlin guess.
RP is included by constant amplification. The deterministic and support
inclusions follow from traces. The substantive step is thinning (9).

**Rounding lemma.** For each length one can replace (9) by nonnegative
dyadic **path** weights computable in polynomial size with binary advice,
still zero on nonmembers and with total in $[0.98,1.02]$ on members.
More precisely individual path weights $w$ become weights $\widehat w$
with $0\le\widehat w\le 1.02w$ and $\widehat w\ge0.98w$ if
$w\ge 2^{-h-12}$, where $h=|y|$. Every subset of paths satisfies
$\sum\widehat w\ge0.98\sum w-2^{-12}$.
The total bound follows from the tighter constants in the proof.

Disable zero products. Put $l_i=\log\lambda_i$ for positive entries.
For each enabled monomial across all $(x,y)$ its log is $b\cdot l\le0$.
On the range $[-h-13,0]$ impose the closed grid interval of width
$1/256$ containing this value, with integer grid multiples of $1/256$,
using the left endpoint at a grid hit. Below the range impose just
$b\cdot l\le-h-13$. The resulting finite linear system has a solution
with polynomial bit lengths even if the original individual logs are
unbounded. Indeed take a feasible point of minimum Euclidean norm.
It lies in the row span of the active constraints or a small step
orthogonal to them would decrease its norm while preserving feasibility.
For independent spanning active rows $A$ and their right sides $d$,
this point is $A^T(AA^T)^{-1}d$, or zero if there are no active rows.
Clearing 256 and expanding determinants gives polynomial bit lengths
in the number of parameters and $\log(h+2)$, independent of the number
of inequalities.

Store that rational point as advice. Drop all values $\le-h-13$ of
the reconstructed log. A path with true log at least $-h-12$ stays.
Every retained log differs by at most $1/256$ from the true one,
and dropped paths have total at most $2^{-12}$.
Round the retained log down on the same grid and tabulate the
corresponding power of two rounded down to multiples of $2^{-h-24}$.
There are $O(h+1)$ table values. The log error is at most $2/256$ and
the last rounding costs at most a $2^{-10}$ relative fraction.
These bounds imply all the stated estimates. Computations on the
polynomial-bit rationals, comparisons and table lookups use polynomial
Boolean circuits. The lemma supplies no exact rational replacement.

**Thinning proof.** Give each $y$ exactly $2^{h+24}\widehat w(x,y)$
tickets, naming a ticket by $y$ and a fixed-length integer below this
bound. One extra bit avoids overflow. The ticket set of a member has
size between $0.98D$ and $1.02D$, $D=2^{h+24}$. Increase the denominator
by a common power of two so $D\ge 100(n+1)$ if necessary. Thin with
a random hash having $k$-wise independent uniform outputs, selecting
a fraction $\rho$ with $\mu=D\rho\in[100(n+1),200(n+1)]$ a power
of two. Take $k$ even with $k=2(n+1)$ for an upper tail, and use
independent repetitions for the lower tail as follows. Each thinning
has expected count in $[0.98\mu,1.02\mu]$ and variance at most its
mean by pairwise independence. Hence the probability of missing is
at most $1/(0.98\mu)$. For count $X$, the expectation of the falling
factorial $(X)_k$ is at most $(1.02\mu)^k$. Thus
$\Pr[X>16\mu]\le(1.02\mu/(16\mu-k))^k\le 10^{-k}$.
Use $n+1$ independent thinnings. The union bound
$2^n((0.98\mu)^{-(n+1)}+(n+1)10^{-k})<1$
fixes the choices for all inputs. Guess repetition and ticket and
accept on the hash condition. This is FewP/poly.

For existence of the hashes, encode the ticket injectively in a binary
field of degree at least the ticket length and the output bit length.
Evaluate a random polynomial of degree $<k$ and take the required number
of binary coordinates equal to zero. Interpolation gives independence
on distinct tickets. Binary fields of degree $j$ exist, for instance
the roots of $X^{2^j}-X$ in a splitting field form a field of that size
by Frobenius and the nonzero derivative. A multiplication table on **basis
pairs** costs $O(j^3)$ advice bits. This suffices here. In §2.5 we use
discrete logarithms of fixed elements for a smaller circuit.

A stochastic directed circuit with normalized independent random choices,
deterministic gates and an acceptance pin is a stricter interpretation.
If acceptance has probability exactly zero or one, fixing any positive
choice at each reachable conditional table gives a deterministic circuit
for the same bit. For a bounded-arity acyclic model these choices cost
linear advice in the table count. Arbitrary contractions do not have
this normalization. As one elementary example, for intersection of
two $j$-bit sets, the sum of the common-coordinate indicators counts
hits. To realize exact support with positive weights one can compute
the hit count $a$ deterministically, weight each hit by $1/a$ for $a>0$
using unary selectors, and sum. Or simply compute deterministic OR in
linear volume. Disjointness is its deterministic complement. Neither a
large nonnegative matrix rank nor many positive paths forces large
general network volume. Every nonnegative real network is already a
complex network, and (10) plus 21C gives signed integer and parity
polynomial simulations. There is no inferred converse.

### 2.2 Why the two inclusions are different even with advice

**Relativized theorem.** There is one oracle $O$ for which
\[
 \mathrm{UP}^O/\mathrm{poly}\ \subsetneq\ \mathcal N^O
                  \ \subsetneq\ \mathrm{FewP}^O/\mathrm{poly}.      \tag{11}
\]
Use (9) with ordinary polynomial-size Boolean oracle circuits for the
enable and selector bits. Oracle answers are deterministic and the
order of queries may be adaptive. Charge query lengths. This specifies
the relativization, including access by the verifier to *other* inputs'
rows. The proof of (10) works verbatim for this convention.

Use separate tagged blocks of rows indexed by $x\in\{0,1\}^n$, each
row a subset of a universe of size $M=2^n$, queried by its cell address.
The two test languages ask whether the corresponding row is nonempty.
Unassigned rows are empty. For one tag promise sizes $0,1,2$,
giving a FewP verifier. For the other promise $0,D$ with
$D=2^{\lfloor n/3\rfloor}$, giving a positive rational network
by division by $D$. We exclude, respectively, (9) and UP with advice.
The following two single-row tests use a deterministic path evaluator
for each guessed string and at most $s$ oracle questions per path,
$s$ polynomial in $n$ and at least one. All non-row data are fixed.

**Small row against positive sums.** Mix empty, uniform singleton
and uniform two-set equally. For fixed nonnegative path rules require
total zero on empty and total in $[0.8,1.1]$ otherwise. Failure has
probability at least $1/20$ for large $n$. Otherwise at least $0.85$
of singletons are good and the empty test holds. For a good singleton
$i$, each positive path must have queried $i$ affirmatively, since
the empty row gives zero. On adjoining a uniform different $j$ the
expected lost weight of these paths is at most $1.1s/(M-1)$.
Indeed only a query to $j$ could change the transcript. With probability
at least $1-0.3-o(1)$ both singletons in an ordered random pair are
good and each loses at most $0.1$, by Markov. Their surviving paths
are disjoint, since one transcript sees just $i$ positively and the
other just $j$. The pair then has weight at least $1.4$, a contradiction.

**Large row against unambiguity.** Mix empty and a uniform $D$-set
equally. Test for exactly zero and exactly one path, respectively.
Failure has probability at least $\epsilon=1/(32768s^2)$ eventually.
Otherwise empty passes and at least half the $D$-sets have one path,
with between one and $s$ distinct affirmative cells. Take
$t=\lfloor D/(4s)\rfloor$. Draw a uniform core of $D-t$ cells and
two conditionally independent uniform $t$-petals from its complement.
For the first union, conditional on a good set, the petal is a uniform
$t$-subset. It contains one designated affirmative cell and no other
affirmative cell with probability at least
$(t/D)(1-(s-1)(t-1)/(D-1))\ge1/(16s)$ for all large $n$.
Thus both unions are good with that property with probability
at least $1/(32s)^2$ by conditional independence and Jensen.

The collision probability is at most $t^2/(M-D)$, exponentially small.
So is the probability of either unique path querying the other petal, by a union bound
$2st/(M-D)$ up to an absolute factor, conditioning on its own union
and core. Keep a uniformly random $t$-subset of the combined $2t$ cells
when disjoint, resampling a uniform full set on collision. The recombined
$D$-set is uniform by permutation symmetry. With probability
$t(t-1)/(2t(2t-1))\ge1/6$ both designated cells are kept. Both paths
then survive with distinct affirmative transcripts, forcing failure.
The resulting lower bound including mixture weight is
$(1/(32s)^2-o(s^{-2}))/12$, larger than $\epsilon$ for large $n$.

**From one row to advice.** For either test take $\epsilon=1/(32768s^2)$.
Fix a polynomial size bound on oracle circuits, guessed bits, parameters
and advice, enlarging $s$ polynomially to cover all of these. Sample
the $2^n$ rows independently as above. For the positive model it suffices
to rule out each fixed *rounded* description with total in $[0.98,1.02]$
on members and zero otherwise. The rounding lemma provides one of
$2^{\mathrm{poly}(s+n)}$ binary descriptions for every possible successful
real circuit, even if its reals depend on the whole oracle. No extra
oracle queries are needed after computing the subset bits. For UP use
the actual description and unit weights.

Independently choose a uniform set $I$ of
$l=\lfloor2^n\epsilon/(1000s)\rfloor$ rows. For each $x\in I$ keep
only paths that never query a different row of $I$. This is implementable
by aborting such a path *before* reading that answer. Conditional on the
outside rows and $I$, the restricted tests are independent single-row
tests, each failing with probability at least $\epsilon$.
The probability of at most $\epsilon l/2$ failures is at most
$\exp(-\epsilon l/8)$ by applying Markov to $2^{-\#\mathrm{failures}}$,
since $1-\epsilon/2\le e^{-\epsilon/2}$.

Conversely, fix a successful oracle for this description. Conditional on
$x\in I$, each actual path touches another row of $I$ with probability
at most $s(l-1)/(2^n-1)$. Expected lost mass over the selected rows is
at most $1.02ls(l-1)/(2^n-1)$. Each failing restricted row must lose
at least $0.18$ in the positive case, or one for UP. Thus by Markov
at least half the choices of $I$ have at most $\epsilon l/2$ failures.
So success on the whole block has probability at most
$2\exp(-\epsilon l/8)$. The description union bound is less than one
for all sufficiently large $n$. This step is needed because the advice
may examine all rows before being chosen.

At successively fresh lengths defeat both tags in turn for increasing
polynomial size bounds. Choose each length beyond every query length
frozen so far, and freeze all other answers through the current query
length bound to their earlier values or to zero. Oracle machines with
polynomial time and advice unroll to the stated circuits of some polynomial
size by simulating their transitions and queries, padding unused choices
canonically. Each bound is defeated at arbitrarily large lengths.
This proves (11). In particular even a two-witness promise need not admit
an exact positive weighting by any relativizing construction in this model.
By the signed isolation proof with oracle verifiers the small-row language
does have signed polynomial volume relative to the same oracle.

**Unrelativized stakes.** SAT in $\mathcal N$ would imply
$\mathrm{NP/poly}\subseteq\mathrm{FewP/poly}$ and indeed
$\mathcal N=\mathrm{NP/poly}$. To see this, encode the advised verifier circuit on
each input into gate constraints with the witness free, pad to one size,
and prepend this deterministic reduction. Conversely a separation from
FewP/poly for one NP language suffices for the requested positive-volume
lower bound. A general simulation in BPP/poly would already put UP/poly
in P/poly. Neither that simulation nor the SAT question is settled here.
The oracle in (11) separates this model even from UP/poly simulation
relative to it. No oracle result by itself separates the ordinary classes.

### 2.3 Uniform signed models

A generator prints the entire network from $1^n$ in polynomial time
or deterministic logspace, including the specified encoding of its
entries. Use $\#\mathrm P$ for accepting-path counts, GapP for their
differences, SPP for characteristic functions in GapP and $\oplus$P
for decisions by parity. See [Fenner, Fortnow and Kurtz](https://www.cse.sc.edu/~fenner/papers/gaps.pdf)
for the gap classes. For length-dependent targets use
$\mathrm{LWPP}$ for gaps in $\{0,D_n\}$ with the nonzero integer
$D_n$ computed in polynomial time on $1^n$. Denote its logspace-target
variant by $\mathrm{LWPP}_{\rm L}$. Targets can be positive by a sign flip.

| Printed scalars | Logspace-uniform bit languages | P-uniform bit languages |
|---|---|---|
| $\mathbb F_2$ | $\oplus$P | $\oplus$P |
| $\{0,1,-1\}$, or explicit binary integers, also Gaussian integers | SPP | SPP |
| Explicit binary rationals, also Gaussian rationals | $\mathrm{LWPP}_{\rm L}$ | LWPP |

Guess the internal bits once and compute the product. Binary products
of polynomially many polynomial-bit entries have polynomial bit length.
In characteristic two count valid guesses modulo two. In characteristic
zero take the real component and split by sign, guessing an integer below
the magnitude to implement multiplicity. In the rational case first
multiply by the product of all positive denominators over all table
entries and components. This depends only on length. In logspace one
may use [Hesse, Allender and Barrington on uniform iterated multiplication](https://people.cs.rutgers.edu/~allender/papers/division.pdf)
and evaluate the constant-depth polynomial-size threshold circuit by
recomputing input bits and counting children with logarithmic counters.
Alternatively the exact characterization without this theorem uses
targets specified as products of a logspace-printed list of integers,
with the reciprocal implemented one factor at a time.

Conversely a fixed nondeterministic polynomial-time machine has a
logspace-printable time-by-tape tableau with one deterministic transition
circuit per step given its choice bits. Fix unused guesses to zero.
Loop counters name cells, times and bounded neighborhoods, and equality
trees can be printed by rescanning the list of uses. For gaps choose
one of two machines with a sign bit. This realizes GapP as integer
functions, hence SPP exactly on bits. For length targets pin a scalar
$1/D_n$ using the specified generator. Always $\mathrm{SPP}\subseteq
\oplus\mathrm P$ by reducing modulo two. The reverse is not assumed.

**Other complex conventions.** With a fixed finite complex alphabet
including $0,\pm1$, every uniform bit family has a gap representation
with target $d^{v(n)}$ for a fixed positive integer $d$ and $v(n)$ the
number of vertices. Indeed choose a transcendence basis from the finite
list over $\mathbb Q$. The generated field is a finite extension of
the rational function field in this basis (adjoin the remaining algebraic
elements one by one). Represent multiplication by each constant as a
fixed matrix in a basis beginning with 1. Clear a common polynomial
denominator and specialize the indeterminates at integers avoiding its
zeros, possible by induction on the variables. Identities of the network
with 0 or 1 are rational function identities by algebraic independence,
so they survive specialization. Each resulting matrix has integer
entries divided by a common $d$ up to sign. Guess intermediate basis
indices along the ordered product and take the first diagonal entry,
giving the claimed gap. For a fixed alphabet of algebraic integers
one can take $d=1$ because the ring generated over $\mathbb Z$ is spanned
by finitely many bounded monomials using monic equations, hence free
of finite rank as a torsion-free finitely generated abelian group.
The element 1 is primitive since a rational algebraic integer is an
integer, so it extends to a basis. Use the integral multiplication matrices.
Thus the latter model gives exactly SPP. If the alphabet includes $1/d$
for the common $d$, the scaled gaps with that base and polynomially
bounded exponent printable within the uniformity convention also have
the reverse construction. Consequently the **union** over fixed finite
complex alphabets containing $0,\pm1$ is exactly the union over fixed
integers $d\ge1$ of those scaled-gap classes. Counting printed vertices
is within the generator's space bound. With unspecified complex constants there is
no single uniform encoding. Printing a placeholder and allowing a fresh
unrestricted scalar at each length could even supply an arbitrary unary
language.

For any row of the table, a uniform polynomial-volume exclusion for one
NP language implies $\mathrm P\ne\mathrm{NP}$ by the deterministic
tableau. On SAT the exclusions for the first two rows are exactly
$\mathrm{NP}\not\subseteq\oplus\mathrm P$ and
$\mathrm{NP}\not\subseteq\mathrm{SPP}$ respectively, by deterministic
polynomial reductions on the machine side. No exclusion of P/poly follows
by this reasoning. In particular the deterministic languages in Tracks
101 and 103 have polynomial logspace-uniform traces. Their nonuniform
binary-field lower bounds apply also under uniformity at the **stated
sizes** and do not exclude larger polynomials. They do not automatically
give the same bounds over arbitrary complex or nonnegative entries.

### 2.4 Linear-volume isolation graphs over the integers

Let $V(x,y)$ have $n$ input bits, $m$ witness bits and $S$ binary gates.
We obtain signed integer volume
\[
                   O((n+1)(m+1)(S+n+m+1)).                         \tag{12}
\]
The advice consists of fixed finite graphs and bits. A key point is that
a hash need only have a **unique trace graph**. It need not have a fast
causal encoder. The proof below is self-contained.

**Sparse linear constraints.** For every $j\ge1$ there is a linear map
$C_j:\mathbb F_2^j\to\mathbb F_2^L$, $L=O(j)$, with relative distance
at least an absolute $\delta>0$, such that both it and its transpose
have binary constraint graphs of size $O(j)$ with unique extensions.
For the construction take $L=2j$ and $j$ checks. Independently connect
each column to six iid uniform check indices, counting multiplicities
modulo two. A kernel vector of weight $u$ must touch at most $3u$
checks. For $3u\le j$ the chance of any such vector is at most
\[
 \binom{2j}u\binom{j}{3u}(3u/j)^{6u}
       \le (54e^4(u/j)^2)^u.
\]
Choose $\delta$ so small that the sum over $1\le u\le 2j\delta$ is
less than one. Kernel dimension is at least $j$. Choose an information
set (independent coordinate restrictions spanning the dual of the
kernel), set its extra coordinates to zero and specify the first $j$
by the input. Retain an independent basis of original checks. Together
the checks and information coordinates form an invertible $L$-square
matrix $A$ with $O(j)$ nonzeros. Up to row order the encoder solves
$Az=(y,0)$. Its transpose solves $A^T w=z'$ and reads the first $j$
coordinates of $w$. XOR trees and copies give the required unique bit
traces in either direction, over the integers as well.

**Hash.** For $m\ge1$ encode the witness by $C_m$, append as many zeros
as code coordinates and sample, with replacement, a constant $a$ of these
positions independently per output of a preliminary vector $z$ of length
$L_k$ (the length of $C_k$). XOR within each sample. Return
$h(y)=C_k^T z+b$ with independent uniform $k$-bit offset. For distinct
witnesses the preliminary difference bits are independent with absolute
sign bias at most $(1-\delta)^a$ since relative distance after padding
is in $[\delta/2,1/2]$. Every nonzero character of the final difference
sees at least $\delta L_k$ such bits. Choose $a$ so
$(1-\delta)^{a\delta}\le1/2$. Expanding the zero indicator as the
average of the $2^k$ binary characters gives
\[
                 \Pr[h(y)=h(y')]\le 2^{1-k}.
\]
Each image is uniform, and conditioning one to zero leaves the distribution
of differences unchanged by the independent offset. This hash graph
costs $O(m+k)$ including the copies of all sampled bits. No count of
solutions of a singular linear system is being silently divided out.

For a nonempty set of $s$ witnesses choose $k=2+\lceil\log s\rceil$.
The singleton probability is at least
$s2^{-k}(1-(s-1)2^{1-k})\ge1/16$.
Use $16(n+1)$ trials at each $k=2,\ldots,m+2$.
A union bound $2^n(15/16)^{16(n+1)}<1$ fixes a simultaneous list.
For $m=0$ simply use the deterministic trace. If $c_i$ are the integer
numbers of verified witnesses passing the respective tests, then
$1-\prod_i(1-c_i)$ is exactly existence. Implement the outer subtraction
and each inner one by signed branch bits. In an inactive witness branch
pin $y=0$, run the deterministic verifier and unique hash graph, and
ignore their outputs. In the global constant branch force all inner
branches inactive. This gives exactly one inactive assignment, with
unary signs on the selected branches. Gate and copy counts give (12).
This retains the cancellation of 21C §1 and reduces over every ring.

### 2.5 Only linearly many tests in characteristic two

For $h=\lceil\log(2m+2)\rceil$ take a binary field of size $2^h$ and
the multilinear polynomial
\[
                    P_x(z)=\sum_{y:V(x,y)=1}\prod_{i:y_i=1} z_i .
\]
Distinct witnesses give distinct monomials, so nonemptiness is exactly
formal nonvanishing. On independent uniform field inputs a nonzero
polynomial of total degree $\le m$ vanishes with probability at most
$m/2^h$. Indeed expand in the last variable with leading degree $d$,
apply induction at degree $m-d$ to the leading coefficient, then the
univariate root bound. A random binary functional of a nonzero value
is one with probability half. Thus one test succeeds with probability
at least $1/4$. Fix $4(n+1)$ tests simultaneously by the same union
bound. For each test sum over $y$ the verifier bit times the functional
of its monomial. This computes the functional of $P_x$ **by parity**.
Compute the OR of those bits by the product-of-complements identity,
using private pins on inactive branches as above. No intermediate parity
bit has to be read by a deterministic gate.

The multiplicative group of the field is cyclic of order $N=2^h-1$.
Indeed for each prime power exactly dividing $N$ there must be an
element whose order includes that prime power, by the root bound for
$X^{N/p}-1$ for the corresponding prime $p$. Take powers to isolate
the prime-power orders and multiply the resulting elements, which
commute and have relatively prime orders. Fix a generator $g$.
Each test knows its $z_i$ in advance. Reject this monomial if a selected
$z_i$ vanishes. Otherwise sum the corresponding hardwired discrete
logarithms modulo $N$, counting an unselected factor as exponent zero.
Binary conditional selection, addition and one conditional subtraction
per step cost $O(h)$ gates, since each partial sum is reduced.
The bit table $a\mapsto\lambda(g^a)$ for the chosen functional $\lambda$
has $2^h=O(m+1)$ slots including a dummy. A binary multiplexer tree
including copies reads it at linear cost in that size. In particular
the empty product gives $\lambda(1)$. No algorithm for finding discrete
logs is charged in a nonuniform network. The bound is therefore
\[
       \boxed{O((n+1)(S+n+(m+1)\log(2m+2)))}.                       \tag{13}
\]
For short verifiers the extra $n$ inside can be replaced by the number
of used inputs, paying $O(n)$ once for ignored legs. This uses a
vector of parity tests, with no assertion of isolating a unique witness.
For example two passing monomials can give a nonzero sum in a field
extension. The fingerprint proof does not give (13) over the integers.

For batches multiply the upper bounds by $t$. A binary-field lower
bound $L_t$ on the same predicate thus forces
$S+n+(m+1)\log(2m+2)\gtrsim L_t/(t(n+1))$ for any such verifier.
At $L_t=\Omega_A(tn(\log n)^{\nu/k})$ this numerical constraint is
already covered by the input term. For $m,S=O(n)$ even a power lower
bound $tn^{1+\delta}$ with $0<\delta<1$ would be consistent with
(13), whereas a fixed $\delta>1$ would contradict this verifier regime.
For deterministic traces the sharper ceiling is always $O(t(S+n))$.
No conversion of parity volume to exact positive volume is used.

## 3. Paying for a fixed matrix

Here $q$ is a matrix side. Over $\mathbb F_2$ let $v_t(B)$ be minimum
trivalent volume for the graph $[Y=BX]$ on $t$ independent columns, and
\[
 H(q,T)=\max_{B\in\mathbb F_2^{q\times q}}\min_{1\le t\le T} v_t(B)/(qt).
\]
Exterior legs give $H\ge2$. Padding unused columns with zero on both
sides and repeating a best batch shows the cost at $T$ is within a
constant of the minimum for every $B$. Pins can be absorbed into
incident tables. Padding a smaller matrix costs no extra gates for
a restriction, and tiling by $q$-square blocks with copies and XORs gives
$H(Q,T)\lesssim\lceil Q/q\rceil H(q,T)$ for $Q\ge q$.
The reverse comparison $H(q,T)\le(Q/q)H(Q,T)$ follows by padding.
In particular bounded ratios change these thresholds by bounded factors.

### 3.1 What can be charged to shared encoders?

Use a rank decomposition for matrix multiplication with sides
$b,b,t_0=b^K$, $b\ge2$, integer $K\ge1$. For a fixed $B$ the only
variable linear maps are the right encoder and output decoder.
Let $D=bt_0$, rank $R$, and $E$ the sum of linear-work budgets for
these two maps on one fiber, including terminal uses and copies.
We may use ordinary circuits or exact trivalent graph realizations
of the linear maps. Every output is unique as a *tensor value*, so
substitution works even with internal cancellation. Precompute the left
coefficients of the fixed matrix for free in the nonuniform construction.
Pay $R$ slots for the diagonal multipliers, even the zero ones.

For $j$ possibly different bases define
$Q=\prod b_i\ge q$, $A=\prod b_i^{K_i}$, $t=\min(A,T)$,
$P=(Q/q)(A/t)$, $\rho_i=R_i/D_i$, $e_i=E_i/D_i$. A precise sufficient
arithmetic bill, up to absolute trivalent conversion constants, is
\[
 \boxed{H(q,T)\lesssim 1+P\left(
     \prod_{i=1}^j\rho_i+\sum_{i=1}^j e_i\prod_{h<i}\rho_h
                         \right)=:\mathcal F .}                    \tag{14}
\]
The notation $\mathcal F$ denotes the right-hand expression without
the implicit constant. Tensor product of the bilinear identities gives
the larger identity by expanding on matrix units. Apply the right maps
in order, decoder in reverse. The number of fibers at $i$ for both is
$\prod_{h<i}R_h\prod_{h>i}D_h$. The middle has $\prod R_i$ slots.
Pad to $Q,A$, ignore surplus outputs and compare $tq$ named bits.
These counts prove (14), also when one chooses fewer columns and pays
the corresponding padding. No assumption that $B$ itself factors is
used. For a common order shared by both sweeps (reversed for decoding)
the best order sorts $e_i/(\rho_i-1)$ decreasingly, since swapping two
neighbors compares $e_i+\rho_i e_j$ to $e_j+\rho_j e_i$.
Separate orders for the two maps can be optimized separately.

**Finite rank premium.** In binary characteristic
\[
                    \rho_i\ge 2-2^{1-b_i}\ge 3/2.                   \tag{15}
\]
Embed the $b_i$-dimensional space of scalar multiplications of the
binary field of dimension $b_i$ into the square left matrices. Every
nonzero member is invertible, thus has rank $D_i$ on right inputs.
Each rank-one term survives on at most $2^{b_i-1}$ of these choices
by its left linear functional, and contributes rank at most one.
Sum ranks over all nonzero choices. This gives (15) without a
rectangular exponent result. It is a bound on a full base decomposition.

In particular for a repeated base with $Q=b^j$ the bill is
\[
 1+P\rho^j\left(1+\frac{E}{R}
                  \frac{1-\rho^{-j}}{1-\rho^{-1}}\right)
             \asymp P\rho^j(1+E/R).                                \tag{16}
\]
A factor $j$ for charging every layer at the largest array size is
unnecessary. Using $t=A$ when allowed avoids a separate padding factor
$(Q/q)^K$. Using $t=q^K$ instead costs this factor. The source of the
dense penalty is $E/R=O(D)$, not the equality trees. The formulas give
achievable upper bounds for supplied data. They do not compute the
minimum circuit size after specializing and pruning.

### 3.2 Why sparse lists and shared circuits differ

**Unconditional obstruction to counting occurrences.** Suppose one
charges every nonzero in the two variable factor matrices, without
sharing intermediate sums. Each right input coordinate must occur
in at least $b$ terms. Fix that coordinate as a matrix unit. As the
left matrix varies, the product spans a $b$-dimensional space contained
in the span of the corresponding decoder columns. Each scalar output
also needs at least $b$ summands by rank of its length-$b$ dot product.
Thus each matrix has at least $bD$ nonzeros. Even the one-sided bill
has $e_i\ge b_i$.

Put $W=\log q$, $c=\log(3/2)$ and $L=\log\mathcal F$. Equations
(14)–(15) give $L\ge cj$ and $L\ge\log b_i+(i-1)c$ for each $i$.
Consequently
\[
 W\le j L-cj(j-1)/2\le (L+c/2)^2/(2c),\qquad
 L\ge\sqrt{2cW}-c/2.                                               \tag{17}
\]
This survives mixed aspects, different bases, and arbitrary orders of
the sweep paying the sparse occurrences. In particular the leading
constant $\sqrt{2c}>1$ already rules out beating the asymptotic
$1+\sqrt W$ floor by this billing scheme. The bound is on an upper
certificate, not a lower bound on the operations after sharing or
on $H$. Charging *only* nonzero summands **after** specialization
to a particular $B$ is a different convention. For a fixed full
decomposition without identically zero left factors, uniform $B$ on
the full square activates each summand with probability half, so worst
case still pays at least half the full list in that single base if the
lists are merely masked. This observation does not cover choosing a
different decomposition for each $B$.

**Unconditional upper comparisons.** Grouping a vector into chunks of
$\lfloor\log q\rfloor$ coordinates, generating all subset XORs per
chunk by adding one bit to a previously computed subset, then gathering
one partial sum per chunk per output, gives $H(q,T)=O(q/\log(2q))$
for all $T$ (handle $q=1$ directly). For a $D$-to-$R$ linear map the
same argument with chunks of length $\lfloor\log D\rfloor$ costs
$O(RD/\log(2D))$ since $R\ge D$. For the decoder partition its $R$
inputs into chunks of that same size. This gives the same cost.
Thus the dense coefficient in (16) can always be reduced by a logarithm.
For fixed $K$ the exponent theorem used in 21B §5.2 supplies, for every
$\epsilon>0$, a fixed base with
$\rho\le b^{1/(4K)+\epsilon}$. Taking $j=\lceil\log_b q\rceil$
gives $H(q,q^K)=O_{K,\epsilon}(q^{1/(4K)+\epsilon})$.
Letting fixed $K$ grow in this argument gives $q^{o(1)}$ when the
permitted aspect tends to infinity. There is no uniform finite-base
modulus in that deduction.

**Conditional frontier.** For a repeated real base the exact criterion
for (16) to be polynomial in $W$ is
\[
       \log P+j\log\rho+\log(1+E/R)=O(\log W).                       \tag{18}
\]
In particular even $E=O(R)$ does not help a fixed $b$, by (15).
For a book charge replace $\rho$ by
$\rho_*=\max(\rho,b^{1/(4K)})$, keeping the larger arrays in (14)
and padding with zero terms if integral ranks are required. Integer
ceiling raises the rank by a factor at most $1+1/R$, absorbable in
the same criterion by (15). The necessary conditions for this bill
include
\[
 j=O(\log W),\qquad \log b=\Omega(W/\log W),\qquad
 K=\Omega(W/\log W),\qquad P,\ 1+E/R\le W^{O(1)}.                    \tag{19}
\]
Indeed $j\log\rho_*\ge W/(4K)$. For $K\le\sqrt W$ this alone
is super-polylogarithmic. Even mixed bases still pay
$\sum_i(\log b_i)/(4K_i)\ge W^2/(4\log A)$ by Cauchy.
If $P$ is polynomial in $W$, this requires
$\log T=\Omega(W^2/\log W)$ for a polylogarithmic certificate.
This last restriction uses the book exponent. Finite rank alone
does not imply that growing-aspect estimate here.

For instance at $q=2^W$ take $j=1$, $b=q$, $K=\lceil W/\log W\rceil$
and $T\ge q^K$. If actual $\rho\le W^{O(1)}$ and $E/R\le W^{O(1)}$
then even the book bill is polylogarithmic. At $K\ge W$ bounded
$\rho,E/R$ would give $O(1)$. The no-ports Fourier input of 20B §6,
padded by a bounded ratio, forces $H(q,T)\gtrsim\sqrt W$ for every
$T$ in that branch. There **every** actual base with $q=b$ must have
$(R+E)/D\gtrsim\sqrt{\log b}$ by (14). So the last constant example
is incompatible with no ports. Neither the required fast shared
encoders nor a universal obstruction to polylogarithmic $H$ follows
from the supplied exponent theorem. A recursive encoder may use
(14) to justify its own $E$ only if it realizes that specific linear
map with every terminal paid. Small rank alone supplies no such bill.

### 3.3 What structure can remove the worst case?

A circuit with $s$ ANDs gives an affine history
$(x,p)\mapsto(L_1,R_1,\ldots,L_s,R_s,f)$ with operands at step $i$
using only $x,p_{<i}$. Given its full graph tensor, close
$p_i=L_iR_i$ and pin acceptance. For each input there is a unique
solution before the final pin by induction. This works on the tensor
of any batch, even when its realization uses cycles and cancellation.
For $s\le Cn$ this gives normalized minimum volume $O_C(H(n,T))$
by square padding, bit flips and the tiling comparison. No chronological
order on the proposed realization was assumed.

Conversely put $g_B(x,y)=[y=Bx]$ on $2q$ bits. Its conjunction of
$q$ affine bits costs $q-1$ ANDs and this is **minimal**. In the Boolean
polynomial ring the degree is $q$, since setting $x=0$ leaves
$\prod_i(1+y_i)$. Any circuit with $s$ products has degree at most
$s+1$. To prove this, start from the affine output in formal input and product bits,
substitute the last remaining product by its two affine operands,
and multilinearize. Each substitution increases degree by at most one
since a product variable occurs to power at most one. This also proves
the claim for a balanced binary conjunction tree of logarithmic
multiplicative depth. For $q\ge2$ the operands exposed as leaves of
that tree literally contain $B$ after setting $y=0$ and accounting
for the offsets. More generally, even if another history hides those
rows, closing its graph still realizes the hard tensor. Single Boolean
output, triangularity, minimality, logarithmic depth and a nonlinear
output polynomial therefore do not suffice.

Even imposing balanced output, non-affine accepting set, dependence on
every bit and degree proportional to input length together does not
bypass the barrier. Take
\[
 h_B(c,x,z,y)=c\ \oplus\ [\,y=Bx+z\odot x\,],
\]
with $q$ bits in each of $x,z,y$. Toggling $c$ balances. Every $x_i,z_i$
affects the result by choosing the other operand to make the change
in row $i$ nonzero and matching $y$ before the change. Every $y_i$
matters. The support is a graph in $c$ and cannot be affine since the
function determining $c$ is nonlinear (pin $x=0$ for degree $\ge q$,
$q\ge2$). It uses $2q-1$ products or fewer. Pinning $c=0,z=0$ recovers
$g_B$. Padding and pinning apply simultaneously to every batch.

For clarity, the following is the exact **common-window** dichotomy
behind these tests. For a nonempty target class $\mathcal C_n$ define
the maximum normalized minimum batch volume over its members with
$\mathrm{MC}\le Cn$ to be $J_C(n,T)$, using zero for the empty slice.
A bound $\Omega(tn f(n))$ for **all** $t\le T(n)$ is impossible along
any infinite linear-MC subsequence in this class iff
$J_C(n,T(n))=o(f(n))$ for every fixed $C$. This follows by passing to
a subsequence and choosing maximizers in the reverse direction. It is
a subsequence test, and does not provide hard completions on other
lengths or an efficient selector. For unrestricted predicates
$J_C\lesssim_C H$ and $J_1\gtrsim H$ by $g_B$ and bounded-ratio
padding. More generally the same obstruction holds for any class
containing a linear-MC embedding of every $B$ of side $\Theta(n)$
from which its graph can be recovered by a constant number of copies
at the same batch and $O(tn)$ extra volume. Indeed
$v_t(B)\le O(v_t(h_B)+tn)$, and exterior volume absorbs the additive
term on the right. This gives a concrete test to **reject** proposed
escape properties.

For all batches without a common finite cap one may replace each minimum
by an infimum in this fixed-length argument. For the distinct premise
“through $n^A$ for every fixed $A$, with constants depending on $A$”
one needs a **single** witness on the subsequence for all those windows.
For unrestricted families the obstruction is exactly an infinite set
$I$ with $\liminf_{n\in I} H(n,n^A)/f(n)>0$ for each positive integer
$A$. Necessity follows by closure. For sufficiency conjoin the maximizing
graphs at sides $\lfloor n/2^{i+2}\rfloor>0$ and limits $n^i$ for
$i=1,2,\ldots$. They fit in $n$ bits with linear MC. Pinning all but
block $i$ to valid zero pairs and tiling proves the required lower
bound for each fixed $i$. This construction requires closure under
packing or a suitable embedding when imposing a target restriction.
A single bound for much larger batches does not follow by letting $A$
depend on $n$.

**A sufficient circuit restriction.** Suppose the coordinates of the
history map can be ordered as a stream of input events and output
events such that outputs depend only on previous inputs. Include all
formal $p_i$ as input coordinates. At every cut suppose the submatrix
from past inputs to future outputs has rank at most $d$. Then the
affine graph costs $O((n+s)(1+d))$ even without batching.

Maintain coordinates of the past contribution in a fixed basis for
that cut's column space. On a new input append its column to the
basis if independent, and otherwise add its precomputed coordinates
times the input bit. On an output emit the indicated linear functional
plus the offset, then delete its row from the basis. The projected
columns lose rank by at most one. If dependent, drop one column after
adding its coefficient times its precomputed expansion into the
remaining independent columns. Unchanged coordinates are wires.
Each event uses $O(d+1)$ gates and additional uses, including all
copies, proving the bill. Feedback now gives the same trivalent bound
for the predicate. Thus any lower scale $f\to\infty$ excludes all
linear-MC histories of cut ranks $o(f)$, without an estimate of $H$.
This is a condition on the *actual* histories, not a consequence of
their triangularity. To get a general MC lower bound from it one
would have to force such a cheap representation for every putative
linear-MC solution of the target, or separately defeat those with
larger ranks. The joined predicate proofs currently supply neither.

## 4. Reproduction and limits

From the assigned worktree root run [the probe](probe_seam22c.py) with
assertions enabled.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -W error -B rhofloor/sketches/blueprints/seam_22c_nonquadratic_compressors_and_noncancellative_volume/probe_seam22c.py)
~~~

It checks CPU affinity and the virtual address limit. The standard-library
generator uses seed 220326. Observed finite coverage follows.

| Check | Result |
|---|---|
| Girth and splitting | 83,681 sets in one plane, 24 pullbacks over two lanes, 288 sampling tests. Column mass two permits the nonconstant $2/51$ comparison of §1.3 and a constant pullback at zero. |
| Powers and loads | 2,240 weighted Hölder comparisons, 84 caps, 36 excess-load examples and 12 truncated subcritical sums. |
| Cuts and parity | All 65,536 orientations of $K_{4,4}$ against 35 balanced partitions, best worst absolute imbalance two on one side. Sixteen rank-256 bundle permutations. All eight choices of exposed nodes on 128 random three-node trees preserve the sum. Ignoring the conditioning fails on 33 trees. |
| Actual trivalent contractions | All 16 assignments on two two-bit sets. Constructed volumes 20 for counting, 20 for fractional exact support, 15 for signed support and 9 for disjointness. Signed isolation with inactive pins has volume 37, checked also modulo two. |
| Hashing | 28 exact collision probabilities by both characters and direct enumeration, 576 fixed masks on all 256 subsets of three-bit witnesses, all 4,096 field tests per subset. Minimum nonempty nonvanishing rate $343/512$. All 4,096 monomial products match discrete-log lookup. |
| Path weights | 16 scales of extreme reciprocal factors in log coordinates, 16 factorial moment tests, 2,187 small-row recombination checks and 1,272 petal subsets. |
| Fixed maps | All 256 binary two-by-two product pairs, 240 powered products with fiber counts, 246 field scalars, 120 orders optimized against exhaustive permutations, 24 synthetic cost triples. |
| Histories | All 512 three-by-three maps, 4,096 streamed evaluations with rank updates, 32,768 feedback tests and 262,144 balanced pairs. |

The real-power comparisons use floating point with tolerance. The discrete
contractions, hashes and finite bills use integers or rationals where exact
equality is tested. The finite codes use tiny systematic sparse systems,
not an implementation of the asymptotic random ensemble. The finite graph
cut test uses degree four for a small exhaustive orientation example.
The path tests check local identities, without constructing the infinite
oracle or a general rounding algorithm. The powered rank-seven tests use
an actual decomposition. The large ideal encoder prices are hypothetical.
An initial test wrongly required Hölder equality for any all-positive
sample. Only the prescribed extremal vector is now tested for equality.
No finite run validates an asymptotic separation.

**Priority for further review.** First check the simultaneous symbolic
rank cut (8) at the interface where a proposed solver stops preserving
individual half-indices. Second check the real-advice elimination in
(10) and the cross-row argument in (11). The next constructive question
for MC is a cheap *shared* encoder in (18) or a proof restricting the
affine histories of the target. The generic spectral and sparse-list
estimates alone do not give that information.
