# Seam 55F · Repeated words in formulas and repairs without coordinate lists

Stage 1, base `9323d34`. [Standalone replay](probe_seam55f.py).
Predecessors [54F](../seam_54f_row_bit_universal_comp_past_half_k_and_dense_masks/SEAM_REPORT.md),
[53F](../seam_53f_cross_cut_mask_charging_and_universal_comp_past_half_k/SEAM_REPORT.md)
and [52F](../seam_52f_true_lf_multiplier_and_non_subadditive_b2_formulas/SEAM_REPORT.md).

## Proposed results

Use $N=2^k$, binary logs and variable leaves. All asymptotics are for
large $k$. These are research claims with proofs below, pending review.

* For a uniform Boolean table $g$ on the $k$-bit words, with probability
  $1-o(1)$ simultaneously for **all** $m\ge1$, every deterministic
  $U_m\diamond\mathrm{KW}_g$ protocol has raw-disagreement leaf count
  $T$ satisfying
  $$
            \log T\ \ge\ m+0.502 k-O(\sqrt k).                  \tag{A}
  $$
  This also lower-bounds communication. Keep the larger small-$m$
  bound of 53F where applicable. There is no local read hypothesis.
  The new estimate is for **literal events of positive-payload
  De Morgan trees**. It uses both a bound on the number of possible
  literals in a restricted tree and a degree bound for each event.
  A block equality on a repeated word needs a separate argument.
* For the explicit selector below, with full binary basis $B_2$,
  freeze masks costing at least $B$ payload leaves per bit of joint
  advice. Let $d\le k/8$ bound the payload certificates of the
  resulting clipped pieces as specified in Loop 5. With whole-cube
  certificates and **no restriction on the residual subtree count**
  $I$, the total size satisfies
  $$
     L=\Omega\left(\min\left\{N^{2+1/32},NB,
                    \sqrt{BN^3/(k d\log k)}\right\}\right).     \tag{B}
  $$
  In particular $B=\Theta(N)$ gives $\omega(n^2/\log n)$ for
  $d\log k=o(k)$, including $\Omega(N^2/\sqrt{k\log k})$ for
  constant $d$. With certificates **only at fiber points** replace
  $k d\log k$ by $k^2d$. This removes the entire $h^2$ penalty
  in 54F (15), with no dependence on the size of a conflict.
  Both statements allow simultaneous query-dependent freezing.
  They use different cuts. No claim that all formulas meet either
  certificate hypothesis is intended.

The explicit unrestricted record and general scalar composition remain
open here. No priority claim or complexity-class separation is inferred.

## Loop 1 · Price a literal event inside the tree

In the universal game the players have $m$ rows each. They must give
a differing raw bit, with rejection allowed if their vectors of row
labels agree. Use the same $g$ in every row. Remove empty branches.
A raw rectangle fixes an orientation, giving a literal true on Alice's
side. A reject rectangle has a single common name $j$, giving the
positive payload variable $P_j$. Use OR at Alice splits and AND at
Bob splits. Inductively the formula at a rectangle is at least the
named bit on Alice's side and at most the named bit on Bob's, for
every payload. At the root, applying both inequalities at the same
matrix $X$ gives $P_{g^m(X)}$. Only raw leaves cost address leaves.

**Attack.** Ignore the tree and apply a better moment to a partition.
With $r=\lfloor N^{0.502}/k\rfloor$ full rows use disjoint pairs of
blocks of $t=\lfloor r/(2k)\rfloor$ rows. Read a bit by testing for
a cross-block equality. Choose labels equal and constant for one
answer, opposite and constant within each block for the other. On
a balanced domain of size $D=N/2$, the equal case has collision count
of mean $2t^2/D$ and variance $(2t^2/D)(1-2/D)$ by pairwise
independence, even for shared endpoints. The other case has none.
Thus the error for up to $k$ bits is at most $kD/(2t^2)=o(1)$.
The sum of maxima can approach the cell count, as in 54F.
Even discarding all samples with triple collisions leaves this
problem, since their probability is $O(r^3/D^2)=o(1)$.

Take a piece with at most $s=\lfloor N^v\rfloor$ address occurrences,
$v=251/500$. Its downward holes have arbitrary constant fillings.
Write $C$ for this tree, monotone in $P$. The actual projection event
for $j$ has indicator
$$
          f_j(X)=C(X,e_j)\land\neg C(X,\mathbf1-e_j).          \tag{1}
$$
Indeed the two tests squeeze every payload. Thus the $f_j$ are
disjoint Boolean functions, each a De Morgan formula with at most
$2s$ leaves after substituting payload constants and simplifying.
This avoids false hits from a short code for the payload indices.

On fixing all but a set of rows with $a$ occurrences, **at most
$\max(1,4a)$ indices** occur anywhere on that slice. Retain the
$a$ leaves and their $a-1$ branch points if $a>0$. Each chain above
a retained vertex through just before the next, including the root
chain, is a unary function specified by two bits depending on $P$.
All outputs factor through the same $4a-2$ bits. Distinct projections
jointly take every bit pattern, proving the bound. In particular
there are at most $4s$ indices globally. The slice version matters
even when the total number of rows is huge.

### A degree estimate with its proof

For a De Morgan formula of size at most $2s$, approximate its bit
uniformly within $N^{-100}$ by a polynomial of degree
$O(k\sqrt{s})$. Here are details to keep the analytic input explicit.
The construction uses the span-program idea of
[Reichardt](https://arxiv.org/abs/0904.2759).

Use a two-terminal graph with one edge per literal, available when
true. Compose in series at AND and parallel at OR. Assign positive
conductances so that on true inputs an available unit flow has energy
$\sum I_e^2/c_e\le\sqrt a$, and on false ones a potential of terminal
difference one, constant across available edges, has energy
$\sum c_e(\Delta\phi_e)^2\le\sqrt a$, for subtree size $a$.
Begin at one. In series scale child $i$ by $\sqrt{a/a_i}$, send
unit flow through both on true, or put the full drop on a false child.
In parallel use $\sqrt{a_i/a}$, sending unit flow through a true
child or adding both potential costs. These choices prove both bounds.

Add a distinguished always available edge of conductance
$\alpha=1/(4\sqrt a)$ between the terminals. Let $e$ be its unit
coordinate, $B$ the incidence matrix with columns scaled by the square
roots of conductances, $\Pi$ the orthogonal projection onto $\ker B$,
$A$ the diagonal availability projection, $M=A\Pi A$. The spectrum
lies in $[0,1]$. On true inputs the flow closed by the new edge gives
a vector in both ranges with distinguished entry one and squared norm
at most $1+\alpha\sqrt a$ (divide currents by square roots, then
scale). Thus $e$ has mass at least $4/5$ at eigenvalue one.
On false inputs $u=B^\top\phi/\sqrt\alpha$ has $Au=e$, $\Pi u=0$,
$\|u\|^2\le1+4a$, choosing the orientation appropriately. For every
$x$, $|\langle e,x\rangle|^2\le\|u\|^2\langle x,(1-M)x\rangle$
by using $(1-\Pi)Ax$. Hence there is no mass at one and
$\sum_{\lambda<1}\|e_\lambda\|^2/(1-\lambda)\le1+4a$ by taking
$x_\lambda=e_\lambda/(1-\lambda)$.

For $b=\lceil 8\sqrt{1+4a}\rceil$, use the polynomial
$(1-T_b(2z-1))/(2b^2(1-z))$ with value one at one, where
$T_b(\cos\theta)=\cos(b\theta)$. It is between zero and one by
$|\sin(bx)|\le b|\sin x|$, and at most $1/(b^2(1-z))$ below one.
Its $e,e$ entry on $M$ separates $4/5$ from $1/64$ and has input
degree at most $2b$. Apply the binomial majority polynomial on
$O(k)$ independent trials to get the stated error by the exponential
tail bound (even $2^n(1/5)^{n/2}$ suffices). Constants need no graph.

For independent row variables with **any** product law use $\Delta_I$
for the alternating difference replacing each row in $I$ by an
independent copy, with all other rows common. For ordered distinct
tuples of $a\le32$ positions,
$$
      \sum_{I,j}\mathbb E|\Delta_I f_j|^2
                       \le N^{o(1)}s^{a/2}.                    \tag{2}
$$
Indeed expand in tensor orthonormal bases with first function one,
on the respective supports. Each term with row support $S$ contributes
$2^a$ times its squared coefficient when $I\subset S$, zero otherwise,
by independent centering. Above row degree $O(k\sqrt s)$ the squared
tail per cell is at most $N^{-200}$ since bit degree bounds row degree.
Multiply by at most $2^a s^a$ there. Below it use the degree to count
tuples and $\sum_j\mathbb E f_j^2\le1$. This estimate also holds
after arbitrary fixed rows are substituted. Absolute first powers
of integer differences are bounded by their squares.

## Loop 2 · Separate costly rows and center the rest

Work first with uniform balanced signs on any fixed $D=N/2$ words.
All references to uniform words below use this domain. A row of label
$z_i\in\{\pm1\}$ has density $1+z_i g$. Rename rows in order of first
appearance. There are at most $s$ of them. Call rows with more than
$H=\lfloor N^\gamma\rfloor$, $\gamma=1/200$, leaves in $C$ heavy.
There are at most $r_*=\lfloor s/H\rfloor$ such rows. Even heavy
rows are included in the size budget.

**A relative estimate.** For a fixed event $E$ on at most $r$ rows,
$p\ge2$ integral, $J=2^p-p-1$, $A=Jr$, outside fewer than $2^{D-R}$
balanced tables,
$$
 \max_z\Pr_z(E)\le
 [2\exp(A^2/(2D)+2RA/D)]^{1/p}\Pr(E)^{1-1/p}.                 \tag{3}
$$
$\Pr$ uses uniform independent rows. To prove this, take any family
of density $\mu\ge2^{-R}$ in the full sign cube consisting of balanced
tables, and a maximizing label per table. Average the product
densities to obtain $Z$. For two independent family members $g,h$,
fixed signs $w_x$ and $a\ge0$,
$$
 \mathbb E e^{(a/D)\sum_x w_xg(x)h(x)}
              \le\exp(a^2/(2D)+2Ra/D).
$$
Factor out $\cosh(a/D)^D$ and put $\rho=\tanh(a/D)$. The remaining
average is $\mu^{-2}$ times the inner product of the family indicator
and the $\rho$-noise average of its $w$-flipped indicator on the cube.
Split the noise into two independent steps of correlation $\sqrt\rho$
and use Cauchy and $\|T_{\sqrt\rho}b\|_2\le\|b\|_{1+\rho}$ for
nonnegative $b$. On one bit normalize to $1\pm x$. The average of
$(1\pm x)^q$, $q=1+\rho$, is at least $1+q(q-1)x^2/2$ by the even
binomial coefficients, giving $1+\rho x^2$ after raising to $2/q$.
Tensorize by applying the first-coordinate estimate to slices and
Minkowski to move the outer $L_2$ norm inside the $L_q$ norm, then
applying the remaining estimate. Now use $\ln\cosh y\le y^2/2$,
$\rho\le a/D$ and $\ln(1/\mu)\le R$.

In $\mathbb E Z^p$ expand each nonnegative row factor using independent
table replicas. Singletons vanish by balance. The other terms are
signed overlaps $V_I=D^{-1}\sum_x\prod_{j\in I} g_j(x)$, $|I|\ge2$.
Bound the product by $\exp(r\sum_I|V_I|)$ and by convexity average
$\exp(A|V_I|)$ over the $J$ choices. Condition on all but two tables
in $I$ and apply the preceding estimate with both signs. This gives
the bracket in (3) for the moment. Hölder on $E$ proves (3) by taking
the family of violators. No independence after fixing adaptive labels
was used.

Take $p=\lfloor\sqrt k\rfloor$, $r=r_*$, $R=\lfloor D/(Jr_*)\rfloor$.
Then $A^2\le D$, $R\gg ks$ since $2v-\gamma<1$. Thus with high
probability we may use (3) on heavy rows for **every** event below
of description length $O(ks)$, with any fixed implied constant
needed here. There are at least $2^D/(D+1)$ balanced tables.
In particular we may replace heavy label probabilities by uniform
ones at a factor $2^{O(\sqrt k)}$ plus additive $N^{-100}$,
splitting at uniform mass $N^{-200}$. This holds also for bounded
nonnegative integer functions by summing level events. The events
will be a cell, activity of a cell somewhere in a specified slice,
or a level of an absolute or squared difference with specified words.
Encode (1) in prefix order after simplification, naming at most $s$
rows and $k$ positions, plus the fixed words, marked rows and level.
The existential slice test enumerates all completions of its marked
rows without specifying an answer. All descriptions fit, even if
chosen after $g$. The additive errors stay negligible after any sums
below (at most $O(s^{33})$ terms with bounded factors when normalized).

**Attack.** Use the same relative estimate for *all* rows. Now
$r=s$ fails $A^2\le D$, and $R$ is too small to pay for the tree.
Use a path only on light rows. For each cell choose its own maximizing
full label $z=z(j)$ and write $P_j(t)$ for its probability with
heavy labels fixed in law, light rows independent of densities
$1+t z_i g$, $0\le t\le1$. These probabilities are polynomials.
At zero, (3) and disjointness give $\sum_j P_j(0)\le2^{O(\sqrt k)}$.
Taylor expand at zero through order 31, retaining the integral
remainder with weight $(1-t)^{31}/31!$. At derivative order $a$
sum over ordered distinct light rows $I$. The term up to the sign
$\prod_{i\in I}z_i$ is
$$
   \mathbb E_X\mathbb E_Y
       \left[\prod_{i\in I}g(Y_i)\ \Delta_I f_j(X;Y)\right].     \tag{4}
$$
Here $X$ has the current product law including the marked positions,
$Y$ is uniform independent, and differences use replacement minus
base. Every term missing any replacement vanishes by balance.

Group the $Y$ positions by their **exact equality partition**. Write
$u$ for singleton count, $l$ for pair count, $b$ for positions in
larger blocks, $e$ for number of those blocks. Thus $a=u+2l+b$,
$e\le b/3$. Assign independent uniform words to the blocks, requiring
distinctness by an indicator and paying
$D^{-l-b+e}$. There are only constantly many patterns. We next give
the two savings used on top of this price.

### Singletons

Fix all other replacement words and the base. Uniformly over the
choices with high probability over $g$, integrating the $u>0$
singletons including their signs and distinctness costs at most
$$
       N^{o(1)}(H/D)^{u/2}
         \left(\mathbb E_{Y_{\rm single}}|\Delta_I f_j|^2\right)^{1/2}.
                                                                    \tag{5}
$$
For independent signs the left polynomial has degree $u$, with
squared norm at most $u!D^{-u}$ times the indicated mean square
by grouping permutations of each distinct set. The $2q$ norm
is at most $(2q-1)^{u/2}$ times its norm at two. For clarity,
$\mathbb E_\pm|x\pm y|^{2q}\le(x^2+(2q-1)y^2)^q$ follows by
$\binom{2q}{2i}\le\binom qi(2q-1)^i$. Induct on the signs by
splitting off the last, using this inequality and the $L_q$
triangle inequality on the squares. Take $q=\lceil k^2 H\rceil$
and Markov at twice this bound. Fixing all unmarked rows leaves
at most $2aH$ variable leaves in (1), so $O(kH)$ bits describe
the simplified slice and all marked constants. After the union and
conditioning on balance the failure probability is at most
$(D+1)2^{O(kH)-2q}=o(1)$. Inactive cells
contribute zero. We always apply (5) **before** averaging over the
table-dependent bases. Distinctness from other blocks is part of
the fixed coefficient mask. The remaining distinctness indicators
can be dropped after taking absolute values.

For low orders at zero, sum (5) by Cauchy over tuples, cells and
remaining randomness. The sum of activity probabilities is at most
$N^{o(1)}s^a H$ by (3) on heavy rows and the slice range in Loop 1.
The sum of squares inside (5) is at most
$N^{o(1)}s^{a-u/2}$. Indeed transfer on heavy rows for fixed light
words, expand the differences outside the singleton positions
with a constant squared-sum loss, fix those other positions and
use (2) on the singletons. For the remainder work **per cell**,
without heavy transfer, using $s^a$ for the first sum. The same
square bound holds with extra factor $(1-t)^{-u}$ by dominating
uniform singleton replacements by the current row laws. It is
enough to work at $t<1$. More explicitly, write $B_{Ij}$ for the
indicator of any hit of $f_j$ on the marked slice with the other
rows at their base values. With $V_{Ij}$ the singleton mean square
in (5), the inequality used at zero is
$$
   \sum_{I,j}\mathbb E\sqrt{V_{Ij}}
   \le \left(\sum_{I,j}\mathbb E B_{Ij}\right)^{1/2}
        \left(\sum_{I,j}\mathbb E V_{Ij}\right)^{1/2}.
$$
Each expectation here can use that cell's own heavy label. The
transfer applies separately to the two nonnegative sums on the right.
For the second sum there are at most $s^{a-u}$ choices outside the
singletons before applying (2) with order $u$.

## Loop 3 · Copying a word from another row

**Attack.** Use (5) on all positions. A pair has sign product one.
A test concentrated on equality has mean $1/D$ and mean one on
that diagonal. Cauchy on the original word cube can lose a square
root of the domain per pair. Here is a way to control the diagonal
using both small slices and (2).

Fix one cell $f=f_j$ and freeze any other marked positions. In
each of $l$ pairs write $i$ for the copy position and $j'$ for
the anchor. Sum over distinct choices of the $2l$ light positions,
normalizing by $s^{2l}$ even when there are fewer choices. Use
independent uniform replacement words, one per pair, the same on
its two positions. With independent current bases, the normalized
mean of the **absolute** mixed difference is bounded by
$$
    N^{o(1)}(1-t)^{-2l} N^{-(v-2\gamma)l/4}.                  \tag{6}
$$
The same holds for the square up to a constant since the order is
bounded. This estimate makes no randomness assumption on the table
beyond the product laws and balance.

Expand the anchor differences only, keeping the $l$ copy differences.
Where the anchor is replaced, integrate its new word as the base
$X_{j'}$, at cost $(1-t)^{-1}$ each. The old base is unused.
Its copy now uses that same $X_{j'}$. Where the anchor stays at base,
its copy uses a fresh uniform word. The remaining integrand is
$$
          F_I(y)=|\Delta_I f(X;y)|,\qquad I=(i_1,\ldots,i_l).
$$
For fixed copy tuple, color the available anchor positions independently
into $l$ pools, one per slot. Requiring membership in the assigned
pools and averaging costs exactly $l^l$ for distinct anchors.
No lower bound on pool sizes is needed. Write $M_j$ for the empirical
measure in pool $j$, a sum of point masses **divided by $s$**.
An unused anchor simply gives its pool size divided by $s$, times
uniform measure for its replacement. For used anchors expand
$M_j=\mathbb E M_j+(M_j-\mathbb E M_j)$. All these measures act
on the copy alternatives $y$. The bases in $F_I$ remain the same
random variables as in the empirical measures.

For example with two replaced anchors and fixed $(i_1,i_2)$, the
normalized sum over anchors after the change of law is
$4\,\mathbb E_{\rm colors}\int F_I\,dM_1dM_2$ for fixed bases.
Indeed every ordered distinct pair lands in its designated pools
with probability $1/4$, and coincident anchors never contribute.
Products in this representation are integrals against empirical
measures, without any replacement of the law of $F_I$ itself.

Consider a term with $c$ centered measures.

* If $c\ge l/2$, for each fixed bounded integrand the $2q$ norm
  of the integral is at most $O_l(1)(O(q)/\sqrt s)^c$. Expand
  the $2q$ copies. In every centered pool any sample index used
  just once gives zero by independence, so at most $q$ distinct
  indices occur. There are at most $s^q(2q)^{2q}$ choices per
  pool (pad a list of $q$ indices and give the sequence of slots).
  Each signed point-minus-law has variation at most two.
  This proves the estimate including nonidentical sample laws.
  To use it on the random $F_I$, take the maximum over all
  $2^{O(kH)}$ possible simplified slices with copy base words,
  since at most $2lH$ leaves remain. With $q=\lceil k^2H\rceil$
  the norm of that maximum loses only a bounded factor. Thus
  the expectation costs at most $N^{o(1)}N^{-(v/2-\gamma)c}$.
  This step avoids assuming independence between a section
  chosen by the data and those data.
* If $c<l/2$, dominate each centered factor in variation by the
  sum of empirical and mean measures. For these $c$ slots
  fix the copy positions and any sampled anchor indices. Expand
  their copy differences, then condition on their bases and
  alternative values, including the sampled anchor bases.
  The other $l-c$ copy positions are distinct from these indices.
  Their alternative measures are either uniform or mixtures of
  row laws, bounded by twice uniform. Dominate them by the
  corresponding fresh base laws at cost $(2/(1-t))^{l-c}$.
  Now sum over the remaining copy positions using (2), gaining
  $s^{-(l-c)/2}N^{o(1)}$ after normalization. In this summation
  the pools originally excluded all copy indices. More explicitly,
  first bound every deterministic mean measure by twice uniform,
  drop pool membership for sampled anchors retaining distinctness
  and exclusion from the copy tuple, and sum each sampled index
  with weight $1/s$. This leaves at most unit mass per such slot
  and the same fixed restricted formula for the free copy sum.
  The colors and exclusions therefore need no independence from
  the choice of copy tuple.

Both savings give (6), including the initial anchor changes of
measure. For $l=1,t=0$ and a **sum over cells under common bases**
there is the sharper direct bound $N^{o(1)}(s^{-1/2}+H^2/\sqrt s)$.
For the mean term sum (2) over cells. For the centered term
at most $O(H)$ cells occur on the one-copy slice for fixed other
bases. Multiply the uniform maximum estimate by that count.
The same proof covers fixed values on other marked rows.
For an absolute difference in a low-order coefficient we first
use (3) on the heavy rows, with all light words and alternatives
fixed, then make this common-base estimate. Transferring a signed
expectation through (3) would be unjustified.

### Assembly of the Taylor bound

Here is the full exponent accounting, suppressing $N^{o(1)}$
including fixed-order constants. Set
$E=a(v-1/2)-b/2+e$. This already includes $s^a$, the collision
price $D^{-l-b+e}$ and $D^{-u/2}$ from (5).

* For $1\le a<32$, $u>0$, the two low-order sums after (5) give
  exponent $E+(u+1)\gamma/2-vu/4$ for the sum over all cells.
  If $u=0,b>0$, transfer absolute differences and use disjointness
  at each corner, giving $E$. Otherwise use the one-pair estimate
  above, fixing other pairs and expanding their differences, for
  $E+2\gamma-v/2$.
* For $a=32$, pay $N^v$ for cells. If $u\ge5$ or $b>0$ the
  exponent is $E+v+u\gamma/2-vu/4$ from the per-cell estimate
  (use the trivial bound for $u=0$). A single triple in a pattern
  of even total size requires an odd singleton count if there
  are only pairs besides it. This matters at the endpoint.
* In the remaining case $b=0,u\le4$, apply (5) if needed, then
  Cauchy with the trivial tuple count and (6) for the average
  square instead of the singleton energy. For this use expand
  the $u$ singleton differences inside the square, and fix those
  positions, their bases and alternatives. Distinctness among
  the pair words has already been relaxed. Thus (6) applies to
  the remaining pair sum. The exponent is
  $E+v+u\gamma/2-(v-2\gamma)l/8$, also valid at $u=0$ by Cauchy.

Every low-order exponent is at most $-117/2000$ and every remainder
exponent at most $-57/1000$ (enumerate integers $u,l,b,e$ as in the
replay, requiring $e=0$ exactly when $b=0$). The remainder estimates
cost at worst $(1-t)^{-16}$, integrable against $(1-t)^{31}$.
Consequently for the actual literal cells of every piece,
$$
         K=\sum_j\max_z\Pr_z(f_j=1)\le 2^{O(\sqrt k)}.          \tag{7}
$$
This explicitly excludes near-perfect decoding into exponentially
many literal names. It does not bound arbitrary postprocessing of
an arbitrary set of formula outputs. Row erasure is exact because
unobserved rows integrate to one. There is no union over $m$.

### Returning to the game

For an unrestricted random table, both fibers have at least $D/2$
words with high probability by variance. Choose $D/2$ uniformly
from each. Conditional on their union the restriction is uniform
balanced by symmetry, so with high probability there exists a
common domain with all these estimates.

We recall the weighted cut also used below. With leaf weights at
most budget $s$ and total $C$, use one piece if $C\le s$.
Otherwise nodes of subtree weight $>s$ form a tree with fewer
than $C/s$ terminals, fewer forks and at most twice the terminal
count in maximal unary chains. Isolate forks and terminals and
detach each light child of a terminal as a whole piece. Group unary
vertices with their light side trees greedily along each chain.
A chain of side weight $w'$ gives at most $1+2w'/s$ groups since
consecutive groups together exceed budget. This covers the tree
with at most $12C/s$ connected pieces of weight at most $s$ and
at most two downward holes, including zero-cost fringes.

Use unit address weights. At fixed $X$ tie the requested bit across
pieces and give each piece private copies of the other payload bits.
Monotonicity squeezes the root between the coherent all-zero and
all-one settings of those others, hence it still gives the requested
bit. At a deepest piece with disjoint possible output sets for
the two requested values, each child has a common feasible output.
These values are simultaneously feasible by independence of the
subtrees given the tied bit. Filling its holes with them leaves a
projection by disjointness and monotonicity. Under uniform name then
independent rows on its fibers, each clipping hits with probability
at most $2^{-m} K$ by (7). For $m\ge k/4$ this excludes the one-piece
case for large $k$ and gives $T\ge2^m s/(48K)$ using four fillings.
For $m<k/4$ set the payload to select the first label bit and fix
other rows. Counting signed binary trees of $a$ leaves on $k$
variables gives at most $2^{O(a\log k)}$ functions, hence
$T=\Omega(N/\log k)$ with high probability on the original table.
This proves (A). Depth is at least log raw leaf count. The disjoint
bank restrictions of 53F also retain their factor with this new gain.

## Loop 4 · Ask about a forbidden set instead of naming a conflict

Return to arbitrary binary gates. Fix an address and a clipping and
write $f$ for its Boolean function on the $N$ payload bits. A
certificate at $P$ prescribes at most $d$ actual bits and forces
$f(P)$ against **every** completion. Require these at points in
$F$, a fixed payload fiber. Opposite certificates conflict on
the nonempty set of positions prescribed differently. For a set
$A$ of coordinates call the clipping bad on $A$ if some opposite
pair at fiber points has its entire conflict inside $A$. Use all
short certificates. If it is good, deleting $A$ from any such
certificate preserves forcing on $F$, since any opposite point
has a conflicting certificate.

We only need estimates summed over **disjoint** $A$. For a fixed
$A$ use a randomized test with success probability $D_A(f)$.

**Whole cube.** Draw a uniform payload and resample just $A$
independently. Test for outputs zero and one in that order.
For a bad set the compatible prescriptions outside $A$ and the
two inside assignments cost at most $2d$ fair bits. Thus
$D_A(f)\ge2^{-2d}$. If short certificates exist everywhere, for
any fixed starting point a change requires touching its certificate.
Hence $\sum_A D_A(f)\le d$ for any disjoint family. Two evaluations
suffice even if there are many separate payload computations in
an address chain.

**Attack on the same test for fiber points only.** Let the first two
bits be guards. At $00$ output zero, at $11$ one, and at the other
settings parity of all remaining bits. On the fiber of equal guards,
two bits certify. Each singleton outside the guards nevertheless
gives ordered change probability $1/8$ on uniform tests. There is
no bound of order $d$ on that sum.

**Fiber test.** Choose two independent uniform assignments on $A$.
Outside $A$, independently leave each position live with probability
$\theta=1/(4d)$ and otherwise freeze it to a fair bit. Make $4k$
independent trials conditional on these choices. In each use the two
assigned settings on $A$ and fresh fair live bits independently on
the two sides. Require all answers zero on the first side and one
on the second. For a bad set the required assignments and frozen
outside prescriptions have probability at least
$2^{-2d}(1-\theta)^{2d}\ge 2^{-2d-1}$ by the union bound.
They guarantee success. This uses $8k$ evaluations regardless
of how many positions conflict.

For fixed initial choices let the two conditional means be $a,b$.
When $b-a<1/2$, $(1-a)b\le9/16$, and otherwise the success
probability is at most $4(b-a)^2$. Use Walsh characters on the
payload cube, with coefficients $\widehat f(S)$ under uniform
measure. Averaging over the initial choices gives exactly
$$
   \mathbb E(b-a)^2=2\sum_{S:S\cap A\ne\varnothing}
                   \widehat f(S)^2(1-\theta)^{|S\setminus A|}.  \tag{8}
$$
A live position in $S$ kills its contribution to a mean.
The independent assignments on $A$ cancel the terms missing $A$,
and orthogonality on the frozen bits and the two assignments
gives (8). If $S$ hits $r$ disjoint sets, at least $r-1$ positions
are outside any one, and $r(1-\theta)^{r-1}\le1/\theta$
by the geometric sum. Parseval and at most $N$ nonempty sets give
$$
          \sum_A D_A(f)\le8/\theta+N(9/16)^{4k}\le33d.          \tag{9}
$$
Empty sets have no conflicts and need never be tested. The test
may be tailored to the entire forbidden set. We do not infer
that a small number of tests identifies one of its elements.

## Loop 5 · A cut charged only to address leaves

Use 53F's explicit selector. Inputs are tables $g,P$ of $N$ bits
each and $k^2$ separate parity blocks of width
$w=\lfloor N/k^2\rfloor$. Arrange the parities as $k$ words $X$ and
return $P_c$, $c=g^k(X)$. This is uniformly computable by parity
and two lookups, with $n=2N+k^2w=\Theta(N)$. Write $T_0,T_P,L$
for parity-input, payload and total leaves. Fix the input $g$ to
a good balanced table on **all** $N$ words, as justified below.
Keep one bit per parity and fix the others to zero, minimizing live
address cost $T\le T_0/w$ by averaging.

Choose disjoint subtrees and take the joint statistic of their outputs
on $P$, simultaneously for **all** $X$. Choose a largest fiber $F$
and write $R=N-\log |F|$. Within each chosen subtree replace just
its payload leaves by one common representative's bits. This preserves
agreement for every $X$ on $F$ and retains the address computation.
For payload-only masks one can simply use their constant values.
If the chosen occurrences cost at least $B$ payload leaves per bit
of a bound on the statistic's log range, then $T_P\ge BR$.
For fixed masks the number of distinct functions suffices, adding
the costs of disjoint copies. For masks with query-dependent linear
and quadratic parts in a common span of dimension $r$, the $r$
inner products suffice whenever the outputs factor through them.
Independent masks revealing every coordinate over different queries
can cost $N$ advice bits even if each query gives one. Counting
nested copies twice or using a separate fiber per matrix is invalid.

Set
$$
 p=32,\quad J=2^{32}-33,\quad R_0=\lfloor N/(64J)\rfloor,\quad
 S=\lfloor R_0/128\rfloor,\quad \lambda=\lceil\log(2k^2+16)\rceil .
$$
Here $R_0$ concerns table families only. Use $q=2$ for whole-cube
certificates and $q=8k$ for fiber certificates. Apply the connected
cut of Loop 3 with budget $S$, charging $\lambda+q$ per address leaf,
zero otherwise. The number of pieces is bounded by
$$
           Q\le\max(1,12(\lambda+q)T/S).                       \tag{10}
$$
Require the stated certificates after freezing at every fixed
matrix and every constant filling of each piece's holes. The count
of payload subtrees plays no role. The hypothesis is on this cut.
In particular making a finer cut could expose computations with
different certificates.

**Uniformity against adaptive tests.** With $r=k,D=N$, the bracket
in (3) is at most $2\exp(1/2+k/32)\le4N^{1/16}$ for large $k$.
For each test with fixed randomness, the acceptance event is just a
specified output pattern on $q$ payloads. Contract the address tree
as in Loop 1, using $\lambda$ bits per signed variable or gate and
$2q$ endpoint bits per node. A zero-address piece needs only its
output column. Including the choice of test, pattern, length and
constant case, at most $2^{64S}$ descriptions suffice since there
are fewer than twice the actual address leaves in retained nodes
for nonzero cost. This includes arbitrary columns, even if selected
after seeing $g$ and $A$. The chance of any failure under a balanced
table is at most $(N+1)2^{64S-R_0}=o(1)$. Unlike a test decoding
positions by a seed-specific rule, here the pattern itself fits
the template. No probability cost for a menu of forbidden sets
or a union over random seeds is required.

For a fixed clipping let $D_A(X)$ be its probability of test
success. Apply (3) per fixed test and average, using concavity
of the power $31/32$. For any disjoint family, move the maximum
inside the seed average for an upper bound and sum by Hölder.
By (9) or the whole-cube estimate,
$$
   \sum_A\max_c\mathbb E_{X\mid c}D_A(X)
       \le (4N^{1/16}N)^{1/32}(33d)^{31/32}
       \le 33d N^{1/16}.                                      \tag{11}
$$
The conditional laws use independent uniform rows on the requested
fibers. The left side has a separate maximum for every set.
The two-test case pays only $O(\log k)$ bits per address occurrence
even with arbitrary endpoint functions. Adding canceling $X_iP_j$
terms cannot inflate this cost through a separate $I$ charge.

## Loop 6 · Greedy deletion, entropy and rates

Work below $L\le N^{2+1/32}$ and take $1\le d\le k/8$.
Call a nonempty set $A$ dangerous if for some label $c$ the
probability that **any** piece and filling is bad on $A$ is at
least $1/2$ under $X\mid c$. For disjoint dangerous sets their
number is at most
$$
                M=4Q\cdot 2^{2d+2}\cdot33d\,N^{1/16}.           \tag{12}
$$
Indeed each bad clipping has test probability at least $2^{-2d-1}$.
Use the union bound over at most $4Q$ clippings, then (11). Neither
the witnessing label nor the clipping must be common to the sets.

Put $a=Qd$, $b=\lfloor N^{1/16}\rfloor$. Greedily take a maximal
disjoint collection of dangerous sets of size at most $1+ba$.
Reveal their union first. It has size at most $M(1+ba)=o(N)$
since $Q\le N^{1/32}k^{O(1)}$ by (10) and $2^{2d}\le N^{1/4}$.
This is where a cost exponential in $d$ is affordable. We have
no need for a list covering every conflict at a fixed matrix.

For **each** remaining $c$ and **each** $P\in F$, construct $b$
repairs sequentially. Forbid $A$ consisting of $c$ and all light
positions used so far, where light means outside the revealed union.
By maximality it is not dangerous. Choose a matrix of label $c$
good on $A$ in every clipping. Take a short certificate at every
actual piece evaluation and delete $A$. Each reduced certificate
still forces on $F$ by Loop 4. Induction from the bottom fixes all
hole values and the root, hence $P_c$. Remove the initially revealed
positions from the repair, conditioning on their known values.
This leaves at most $a$ light positions disjoint from all earlier
repairs and avoiding $c$. Empty repairs may repeat. The matrix
choices can depend on $P$. All witnesses are chosen before the
following random priorities.

Order light positions by independent uniform priorities, smallest
first. Put $\eta=\min(1/2,k/(64a))$. Conditional on the **exact**
priority of $c$ being $x\ge1-\eta$, each repair precedes it with
probability at least $(1-\eta)^a\ge2^{-2\eta a}\ge N^{-1/32}$
by concavity of $\log(1-y)$ on $[0,1/2]$. These events are independent
at that exact priority. The chance some repair succeeds is at least
$1-(1-N^{-1/32})^b\ge1/2$ for large $k$. Unconditional independence
would be false, giving $19/27$ instead of $19/35$ for three pair
repairs. An earlier successful repair forces the value at this prefix
among all points of $F$, regardless of how it was found.
For uniform $P$ on $F$ the entropy chain rule at each fixed order
bounds the expected number of prefix-forced bits by $R$, since
those conditional entropies vanish and the others are at most one.
Thus
$$
    R\ge (N-M(1+ba))\,\eta/2
      =\Omega\left(N\min\{1,kN/(d(\lambda+q)T)\}\right).        \tag{13}
$$
In the last step use $S=\Theta(N)$ and $d\le k/8$, with the
minimum interpreted as one at zero cost. If $R=0$ this is already
a contradiction under the cap.

Before freezing, the range argument in Loop 1 gives $T\ge N/4$
since the selector realizes all independent projections. Thus
$T_0\ge wN/4$. In the saturated branch $T_P=\Omega(BN)$, so
$T_0T_P=\Omega(BN^3/k^2)$. Otherwise (13) and $T\le T_0/w$ give
$$
           T_0T_P=\Omega\left(\frac{BN^3}{k d(\lambda+q)}\right).
                                                                    \tag{14}
$$
For fiber certificates both branches therefore give
$\Omega(BN^3/(k^2d))$ below the cap. For whole-cube certificates
retain the separate saturated branch $L=\Omega(BN)$ before using
the square root in the other branch. This proves (B). At
$B=Nk^\alpha,d=k^\beta$, dropping $\log k$ in the exponent only,
the product branch for $L/N^2$ has exponent
$(\alpha-1-\beta)/2$ or $(\alpha-2-\beta)/2$. For each right side
$y=\alpha-j-\beta$ the LP $z\le x,\ z+x\le y$ has equal dual
prices $1/2$ and optimum $z=x=y/2$. Include also $z\le\alpha$
for the saturated size branch and the original cap. The fiber
threshold from this estimate is $B=\omega(Nd)$ even with unrestricted
$I$. At $B=\Theta(N)$ it still loses the extra factor for growing
$d$ and reaches only equality at constant $d$.

**Next attacks.** For (A), improve the comparison on repeated pairs
or keep more information than absolute mixed differences. Testing
all equalities without using tree size still meets Loop 1.
For (B), the residual obstruction to two tests on a fiber is the
guard example in Loop 4. More fundamentally no argument here
guarantees a cheap simultaneous statistic leaving certifiable pieces
in an arbitrary full-basis tree. These are class bounds on one
explicit function.

## Reproduction

Discovery used the five requested gauge hunts, the local 54F ledger
via `recall ask` (this checkout has no `query` subcommand),
the 50F join card, the XOR marginal control and exact peak duals.
The finite replay checks proof mechanisms. It cannot certify the
asymptotic arguments. Each mutant must execute the entire ordered
predicate inventory and give the prescribed failure trace. Missing,
duplicate, reordered, spurious and vacuous failure traces are rejected.

The replay checks the centered fourth difference at $t=1/3$ separately
on all five multiplicity types. The degree control enumerates 1,792
function and marked-set pairs for (2). The detector does the same
for (8), counts 10,118 ordered opposite certificate pairs and checks
6,856 safe deletions on a fiber. The last two loops include exact
repair probabilities, both maximal-budget cuts at $k=8192$, and
independent LP right sides. The 54F regression controls include
the tilted likelihood second moments for every label, the integer
boundaries on the dictionary, row and medium budgets, both next-bit
tests and exact binomial tails. The mutations substitute a wrong
measurement at each named comparison, with the expected trace kept
separately. Expensive deterministic enumerations are cached.

```text
taskset -c 6 python3 probe_seam55f.py
taskset -c 6 python3 -O probe_seam55f.py

trees (256, '7/4', 1792)
tables (('1', '10/3', '128/9', '2176/27'), ('14795/14739', '2861/2805'), [509, 888])
repeats ('-3/64', (7496, 967), ('-117/2000', '-57/1000'))
detector ((0, 6342, 3264, 512), 6856, '1693/3')
repairs (4, (1008, 4032), '19/35')
budgets ([(8167, 8475, 8148, 336, 346, 2915, 3773), (8167, 8475, 8148, 347, 357, 2926, 3795)], 48)
120 predicates 120 mutants 121 complete traces 8 negative controls
```

Both runs exited zero with empty stderr and byte-identical 417-byte
stdout. SHA-256
`6e531f13e1899a44d93397f08d715d7ac1b7e898731a2158d1ab0aadff782fc8`.
