# Seam 58F · Averaging the exceptional rows and repairing on the fiber

Stage 1 on `6a6a292`. [Exact replay](probe_seam58f.py).
This is a proof proposal for review. References to numbered displays in
[56F](../seam_56f_beyond_halfk_universal_comp_and_unrestricted_b2_formulas/SEAM_REPORT.md)
are to that local proof. Use binary logarithms, variable occurrences as
leaves, $N=2^k$ and sufficiently large $k$.

## Results and scope

* **A.** For a uniform Boolean table $g$ on $k$ bits, with probability
  $1-o(1)$ simultaneously for **all** $m\ge1$, the number $T$ of raw
  disagreement leaves in any deterministic $U_m\diamond\mathrm{KW}_g$
  protocol satisfies
  $$
       \log T\ \ge\ m+v_* k-O(\sqrt k),\qquad
       v_*=\frac{11-\sqrt{13}}{12}=0.61620\ldots .
  $$
  This also lower-bounds communication. There is no row-read hypothesis.
  We transfer heavy rows **before** differentiation, color a signed
  sum of cells, retain the largest $H$ distinct word contributions,
  and average inequalities indexed by the exceptional rows' leaf counts.
  Loop 4 also gives a restricted scalar composition and an address
  extension allowing some XOR. General signed KRW remains unresolved.
* **B1.** For the explicit full binary basis selector below, if a set
  of $M$ payload coordinates has average read at most integer $h$,
  $1\le h\le k/(128\lceil\log k\rceil)$, and $M=\Omega(N)$, then
  $$
                   L=\Omega(N^{2+1/h}/k^5).
  $$
  The rest can have arbitrary read. The full histogram inequality
  applies also for smaller $M$. A separate incidence bound handles
  frozen statistics and partially specified clipping outputs. It
  charges a shared statistic only on groups it can affect. A dense
  parity precludes charging just its entropy once by this argument.
* **B2.** At the coarser cut, the rate
  $$
     L=\Omega\left(\min\{N^{2+1/32},BN,
                      \sqrt{BN^3/(kd\log k)}\}\right)
  $$
  holds with certificates of length $1\le d\le k/8$ only at fiber
  points, **without any influence hypothesis**. These certificates
  must force against cube completions. Here $B$ is the price per
  bit of simultaneous information frozen in disjoint subtrees.
  No control on the complexity of a clipping away from the fiber is
  required. For $B=\Theta(N)$ and constant $d$ this gives
  $\Omega(N^2/\sqrt{k\log k})$. A point-dependent initial disclosure
  and a second draw from the same prefix replace worst-case repairs.

B1 and B2 are structural lower bounds. They do not establish
$\omega(n^2/\log n)$ for unrestricted explicit $B_2$ formulas.
There is no priority or complexity-class claim here.

## Loop 1 · Transfer on nonnegative cells before interpolating

Alice and Bob have $m$ words each. A raw answer is a bit on which
their matrices differ. Rejection is permitted when the two row-label
vectors agree. A nonempty reject rectangle has one common vector $j$.
Put an independent positive payload variable $P_j$ there and an
oriented literal true for Alice at each raw leaf. Alice nodes are OR,
Bob nodes AND. On each rectangle the resulting formula dominates
the named bit on Alice's side and is dominated by it on Bob's side,
by induction. At the root it equals $P_{g^m(X)}$ on every matrix $X$.
Only the $T$ address leaves are charged.

Put $p=\lfloor\sqrt k\rfloor$, $g_*=2v_*-1=(5-\sqrt{13})/6$,
$$
        s=2^{\lfloor v_* k\rfloor-32p},\qquad
        H=2^{\lfloor g_* k\rfloor},\qquad D=N/2.
$$
Use a fixed domain of $D$ words, initially with uniformly balanced
signs $g$. A fiber with label $z_i\in\{-1,1\}$ has density $1+z_i g$
relative to uniform $U$ on this domain. All row laws are independent
given the labels. A clipped piece has at most $s$ address leaves and
constant fillings at its holes. Rename used rows locally. Write $h_i$
for the number of occurrences of row $i$. Rows with $h_i>H$ are heavy.

Here are the inputs from 56F and the details needed about uniformity.

1. A projection is an identity $C(X,P)=P_j$ on **all** payloads.
   With $w>0$ address leaves a contracted binary skeleton has $2w-1$
   nodes, each with a unary chain specified by two endpoint values
   depending on $P$. Thus at most $4w-2$ projections occur, since
   those independent bits must factor jointly through the endpoints.
   At $w=0$ there is at most one. Use $q=64(p+1)k$ tests of the
   payload and distinct $q$-bit columns for the projected indices.
   The cells $f_j$ indicate equality to those columns. They are
   disjoint and cover the respective projections. They may contain
   extra points.
2. On every slice varying at most $p$ rows of total weight $w$ at
   most $64\max(1,w)$ cells occur. Indeed give projected indices
   independent random columns. For $w>0$ a contracted test skeleton
   costs at most $8qw$ bits including syntax and endpoint strings.
   Guess $64w$ indices among at most $4s$ and their marked inputs
   at cost at most $(p+1)k\,64w$. The column constraints cost
   $q\,64w$ independent bits even though the actual endpoints can
   depend on these columns, because we guessed their values.
   Sum $2^{-55qw}$ over $w$ and add $\binom{4s}2 2^{-q}$ for aliases.
   This works with arbitrary binary gates. At $w=0$ use disjointness.
3. Use 56F (4), the two-replica noise bound followed by the $p$-th
   moment on balanced tables. For an event on at most $r$ rows,
   except for fewer than $2^{D-R_0}$ balanced tables,
   $$
     \max_z\Pr_z(E)\le
     [2\exp(A^2/(2D)+2R_0A/D)]^{1/p}\Pr_U(E)^{1-1/p},
     \qquad A=(2^p-p-1)r .
   $$
   Take $r=\lfloor s/H\rfloor$, $R_0=\lfloor D/A\rfloor$.
   Then $A^2\le D$ and $R_0/(s k^C)\to\infty$ for any fixed $C$
   since $2v_*-g_*=1$ and we discounted $s$ by $32p$ bits.
   There are at least $2^D/(D+1)$ balanced tables. The union
   bound covers every cell with **all light inputs fixed**, since
   the $q$ simplified test trees with local row names, their columns
   and constants fit in $s k^{O(1)}$ bits. No sign table is encoded.

Choose a maximizing label vector $z(j)$ for each cell. Apply item 3
first, at each fixed light matrix, splitting at heavy uniform
probability $N^{-4}$. Above this threshold the relative cost is
$2^{O(k/p)}$ and below it the additive error is at most $N^{-3}$.
Integrate against that cell's light fiber law. If $P_j(t)$ uses
**uniform heavy rows** and light densities $1+t z_i(j)g$,
$$
       K=\sum_j\max_z\Pr_z(f_j=1)
       \le 2^{O(k/p)}\sum_j P_j(1)+4s N^{-3}.                  \tag{1}
$$
The ambiguity between $P_j(t)$ and a payload bit is resolved by
the argument $t$. At $t=0$ all the bases are now common.

**Self-attack.** Trying to transfer a signed derivative later can
require an event describing the entire $g$. Transferring each
absolute singleton norm separately is valid but introduces a
cell count in Cauchy. Equation (1) only transfers indicators on
fixed sections. The later light law can depend on $g$ because
the bound holds simultaneously on all those sections.

## Loop 2 · A signed cell sum and a list of distinct exceptions

Taylor expand $\sum_j P_j(1)$ at zero through order $p-1$. The
constant term is at most one. At order $a\ge1$ sum over ordered
distinct light row tuples $I$. At zero, combine the cell terms
**before** any absolute value, using
$$
             F_I=\sum_j \left(\prod_{i\in I}z_i(j)\right) f_j .
$$
For the integral remainder at $a=p$, $0\le t<1$, work one cell
at a time with its own law and use just its signed term. In both
cases the contribution for a tuple is
$$
   \mathbb E_{X,Y}\left[\prod_{i\in I}g(Y_i)\,\Delta_I F_I(X;Y)\right].
                                                                    \tag{2}
$$
Here $\Delta$ is replacement minus base in each marked row, $X$
has the current law, and the $Y_i$ are independent uniform words.
Expansion and balance kill all missing replacements. This includes
the first derivative. No cancellation between positive and negative
paths is needed.

Suppress $k^{O(a)}$ by $\lesssim$. Group $Y$ by its exact equality
partition. Use $u$ singleton positions, $l$ pairs and $b$ positions
in $e$ larger blocks, $a=u+2l+b$, $3e\le b$. Pay $D^{-l-b+e}$
and use an independent uniform word per block with distinctness
enforced. There are at most $a^a$ patterns.

For the singletons $J$, let $E$ impose distinctness and exclude
the other fixed words. We use
$$
 \left|\mathbb E_{Y_J}{\bf1}_E\Delta_I F_I\prod_{i\in J}g(Y_i)\right|
 \lesssim\ 2^{au/2}D^{-u/2}\prod_{i\in J}\sqrt{h_i}\,
       \left(\mathbb E_{Y_J}|\Delta_I F_I|^2\right)^{1/2}
       + N^{-10p}.                                                \tag{3}
$$
For zero singletons simply use the absolute value. To verify the
extension of 56F (6), color each word independently into $u$ colors
and require the assigned color at each slot, in increasing order
of $h_i$. The expectation times $u^u$ enforces distinctness.
For independent table signs, conditional on earlier colors' signs,
a contraction $D^{-1}\sum_{x:\mathrm{color}(x)=i}g(x)B(x)$
has absolute value at most
$2^{a/2} k^C\sqrt{h_i/D}\,(\mathbb E_U B^2)^{1/2}$ except with
probability $2\exp(-2^a k^{2C}h_i/2)$ by the sign exponential
moment. At slot $i$ fix later arguments, keeping up to $2^a$
later corners. **For each corner** the retained rows have at most
$p h_i$ leaves. Their contracted $q$ tests plus a list of the
active columns with one arbitrary sign per column fit in
$k^{O(1)} h_i$ bits by Loop 1. Include base words and exclusions.
This counts signed functions even for labels chosen after $g$.
Conditional on the earlier signs each dictionary gives fixed
coefficients, so the union bound applies to all its members.
Iterate inside squared norms. For sufficiently large fixed $C$
the failure probability for fixed colors is at most $\exp(-k^4)$.
Conditioning on balance costs at most $D+1$. Markov gives a fraction
at most $N^{-20p}$ of failing colorings simultaneously for each
$a,u$ outside an $o(1)$ table event. On these use $|\Delta_I F_I|
\le 2^a$. This proves (3). Even $4s^{a+1}$ choices times the additive
error are negligible after the displayed combinatorial costs.

Drop remaining signs and exclusions. Inside the norm use the
triangle inequality to expand all larger blocks, fixing their
positions and values at cost at most $2^b s^b$. In each pair
expand only one position, called its anchor, leaving the other
as a copy difference. A retained base anchor leaves a fresh
uniform copy alternative and at most $s$ choices. For a replaced
anchor integrate its replacement as that anchor's base at cost
$(1-t)^{-1}$, discarding the old base. Its copy alternative is
now that base word. Crucially, after these expansions majorize
the remaining signed difference by
$$
                B_L(X;Y)=\sum_j|\Delta_L f_j(X;Y)|,
                \qquad L=J\cup\{\text{copies}\}.
$$
At a remainder one cell suffices. We have $B_L\le 2^{|L|}$ by
disjointness. This step removes the dependence of the coefficients
on the anchor tuple. Enlarge anchor sums by positivity to integrations
against $M=\sum_i\delta_{X_i}$ over light rows outside the fixed
larger blocks. Each unreplaced anchor instead uses $sU$. The norm
at this point is the root mean square over the singleton alternatives.

### Trim the empirical measure

For a function $B\ge0$ on the domain, let $A_H B$ be the average
of its $H$ largest entries at **distinct words**. Simultaneously
on the sections used below,
$$
                   MB\le 4s\,UB+k^{O(1)} H A_H B .              \tag{4}
$$
For deterministic $B$ delete the top $H$ entries with fixed ties,
getting $B'$. On the remainder use
$MB'\le4s\,UB'+\tau\|B'\|_\infty$ with failure at most $e^{-\tau}$.
Indeed normalize by the maximum when nonzero, use convexity of
the exponential and independence with densities at most two to
get the moment at one bounded by $\exp(2(\exp(1)-1)s\,UB'/\|B'\|_\infty)$.
Take $\tau=k^{C'}H$. The discarded entries cost at most
$\max_x M(x)\,H A_H B$, and $\|B'\|_\infty\le A_H B$.
The maximum multiplicity is at most $k^5$ except with probability
at most $D(2s/D)^{k^5}$ by choosing sample positions.
For the section union retain all singleton and copy rows at once
in the $q$ tests, at most $pH$ address occurrences before tests.
Specify the active columns, marked bases, other fixed alternatives,
and the sequence of earlier averages, norms or top averages. This
takes $k^{O(1)}H$ bits. The earlier maximizing subsets need no
description as the top operator is deterministic. The section
contains no empirical samples beyond the fixed arguments and
the already contracted base data. The simultaneous
failure probability is at most $\exp(-k^4)$ for large $C'$ and $k$.
This is per fixed tree and current law, used in expectation. Even
the crude tuple, cell and integrand bounds $4s^{p+1}2^{O(p\log p)}$
make it negligible, apart from the separately integrated
$(1-t)^{-l}$.

Apply (4) one slot at a time pointwise for every choice of later
alternatives. Previous mean variables may be fixed until the end,
or moved outside a top average by convexity. A branch has $r$
regular pairs and $c=l-r$ exceptions with charge $\lesssim s^r H^c$.
Its integrand uses nested $A_H$ operators on the exceptional
alternatives, applied to the singleton norm, with regular alternatives
uniform. No independence of the different empirical integrations
was invoked.

**Self-attack.** Removing anchor exclusions while the signed sum
still contains $z_{\rm anchor}(j)$ changes the function being
integrated. Taking cellwise absolute values before (3) breaks the
signed dictionary gain. The order above is essential. A top average
over repeated sample **positions** would also fail the $D/H$ cost
in Loop 3 when the maximum is repeated.

## Loop 3 · A continuum of bounds on the same branch

We recall the degree estimates behind 56F (1)–(3). For arbitrary
product bases and fresh independent copies, orthogonal decomposition
by row supports gives
$$
  \mathbb E|\Delta_I f|^2=2^{|I|}\sum_{S\supseteq I}\|f_S\|_2^2 .
$$
Each missing factor kills a term and each centered marked factor
doubles its squared norm. The De Morgan degree lemma of 56F Loop 1
gives a bounded approximant to error $N^{-100p}$ at degree
$k^{O(1)}\sqrt w$ for $w$ leaves. It applies to the $q$-test
equality cells after simplification. Thus, for ordered distinct
$d$-tuples, $0\le d\le p$,
$$
             \sum_I \mathbb E B_I^2\lesssim s^{d/2}.             \tag{5}
$$
Indeed at most $2^d$ cells contribute on a difference cube. Sum their
squared differences, using $\sum_j\mathbb E f_j^2\le1$ below the
degree and at most $4s\,2^d s^d N^{-200p}$ for the tails.

For at most $p$ free rows of total weight at most $p W$, $W\ge1$,
we also have
$$
    \sum_I\mathbb E\,{\bf1}\{\exists y,j:\Delta_I f_j(X;y)\ne0\}
                          \lesssim (s W)^{d/2}.                 \tag{6}
$$
Here $I$ avoids the free rows. Contract onto the free leaves in
all tests. The vector $G$ of endpoint bits has length
$O(q(1+p W))$ and total formula size at most $2qs$ on other inputs,
using both chain inputs. Any success implies nonzero signed
multiplicities $n_z$ of some record $G=z$ across the corners.
The mean square difference of $(-1)^{w\cdot G}$ over uniform masks
$w$ equals $\sum_z n_z^2$, hence detects the event. Products of
bounded sign approximants have degree $k^{O(1)}\sqrt{s W}$ by
Cauchy and error at most $N^{-90p}$ by telescoping. Apply the
row identity to each parity and average. This also bounds the
expected squared supremum of $B_I$ up to $4^d$. Both estimates
allow arbitrary fixed rows.

Put $\gamma=g_*$ and $v=v_*$ for the endpoint accounting. Bin each
exceptional copy by $2^{j_i}\le h_i<2^{j_i+1}$ and put
$\delta_i=j_i/k\in[0,\gamma]$. There are at most $s N^{-\delta_i}$
choices for that copy. Bin choices cost $k^{O(a)}$ in all. Fix the
exceptional positions and their base values, expand their differences
by the triangle inequality, and keep their alternatives as free
arguments where used. With $I$ now just the regular copy tuple,
the remaining sum has weights $\prod_{i\in J}\sqrt{h_i}$ times
nested top averages of
$(\mathbb E_{Y_J} B_{J,I}^2)^{1/2}$, integrated over bases and regular
alternatives. A missing exceptional argument gives a constant section.

Apply Cauchy over $J,I$ and these integrations, inserting the
nonzero indicator of the averaged norm in the first factor.

* **First square.** Sum $\prod_{i\in J} h_i$ at cost at most $s^u$.
  A hit implies some regular difference with the singleton and
  exceptional positions free, by expanding the singletons. Use
  (6) at $W=H$ on the regular positions. The bound is
  $\lesssim s^u(sH)^{r/2}$. There is no cell multiplier.
* **Second square.** Choose any $x\in[0,\gamma]$. In a slot
  $\delta_i>x$ use $(A_H B)^2\le (D/H)\mathbb E_U B^2$.
  In the other slots use $(A_H B)^2\le\sup B^2$. Push each
  supremum inside any remaining averages for an upper bound.
  These inequalities iterate in the actual nesting order. For
  fixed values of the now uniform high slots use (6) on all
  $u+r$ differences with just the low slots free, of total weight
  at most $2p N^x$. With no free slots (5) suffices. The second square is bounded up to suppressed factors by
  $$
          (D/H)^{\#\{i:\delta_i>x\}}
                                (s N^x)^{(u+r)/2}.               \tag{7}
  $$
  For example, an outer supremum and an inner high slot use
  $\sup_y\mathbb E_z B(y,z)^2\le\mathbb E_z\sup_y B(y,z)^2$.
  The high alternatives here only fix rows outside the difference
  tuple. In particular (7) uses no likelihood ratio for those rows.

For remainders, changing uniform alternatives to fresh base laws
costs $(1-t)^{-1}$ per position when applying (5) or (6).
Together with anchors and square roots the loss is at most
$(1-t)^{-l-r-u/2}\le(1-t)^{-p}$. This also bounds the loss on the
empirical failure contribution. Integrate with Taylor weight
$(1-t)^{p-1}/(p-1)!$ up to $1-N^{-4}$ at cost at most $4\ln N$.
For the last interval the original derivative sum is at most
$4s^{p+1}2^p$, with integrated cost at most this times $N^{-4p}$.

### Average the exponents, keeping the branch fixed

Combining the squares, counts and block prices gives the following
exponent in base $N$, apart from $2^{au/2} k^{O(a)}$ and at most
$4s$ cells in the remainder. Here use the nominal $s=N^v$ until
the final discount. Floors in $H$ cost at most $2^{O(a)}$.
$$
 \begin{split}
 E(x)={}&b(v-1)+e +u(3v+x-2)/4+r(6v+\gamma+x-4)/4\\
        &+\sum_{i=1}^c\left[v+\gamma-1-\delta_i+
                     \tfrac{1-\gamma}{2}{\bf1}_{x<\delta_i}\right].
 \end{split}                                                    \tag{8}
$$
For example the regular charge uses $s/D$ per anchor, then
$(sH)^{1/4}(s N^x)^{1/4}$ per copy. The exceptional charge uses
$H/D$ per slot and $s N^{-\delta_i}$ choices. The constants hidden
in all bounds can be taken uniform over $x$.

**Self-attack.** With $x=\gamma$ the regular coefficient becomes
$(3v+\gamma-2)/2$, reproducing the old wall. At $x=0$ a single
copy just above weight one can cost $v+\gamma-1+(1-\gamma)/2-o(1)>0$.
Choosing a different threshold separately for each summand in (8)
is invalid. Instead each bound applies to the **same nonnegative branch**.
For a positive branch its log is bounded by their average log.

Take an atom $2(1-v-\gamma)/(1-\gamma)$ at zero and density
$2/(1-\gamma)$ on $(0,\gamma)$. This is a probability because
$2v-\gamma=1$. For $\delta>0$,
$$
 \Pr[x<\delta]=\frac{2(1-v-\gamma+\delta)}{1-\gamma},\qquad
 \bar x=\mathbb E x=\frac{\gamma^2}{1-\gamma}.
$$
Thus every positive bin has mean cost zero and bin zero has cost
$v+\gamma-1<0$ by the strict inequality in (8). Moreover
$$
       6v+\gamma+\bar x=4,\qquad 3v+\bar x<2,\qquad v<2/3 .
$$
The first identity reduces to $3\gamma^2-5\gamma+1=0$, taking the
smaller root. The second uses $\bar x<\gamma$. Every averaged
exponent is nonpositive, including odd orders and arbitrary mixtures
of bins. This improves the surplus by a constant times $k$.

The coefficient of $v$ in (8) with $\gamma$ and the distribution fixed is
$b+3u/4+3r/2+c\ge a/2$. Using the actual $s$ saves at least
$16ap$ binary bits. Coloring consumes exactly $au/2$ in this
accounting, all polynomial factors consume $o(ap)$ and $16p^2$
also covers $k v+2$ in the remainder with room to spare.
Consequently $\sum_j P_j(1)\le1+o(1)$, and (1) yields
$$
                          K\le2^{O(\sqrt k)} .                   \tag{9}
$$
The $D/H$ price for a large bin and the $H$ in the first square
remain real losses of this proof. We do not get $2/3$.

## Loop 4 · Conversion, a scalar test and the address basis

For unrestricted random $g$, with high probability both fibers
contain $D/2$ words by variance. Choose $D/2$ uniformly from each.
Conditional on the union the signs are uniform balanced by symmetry.
Hence with high probability some domain works simultaneously for
all the estimates. Only used rows are named. There is no union over
$m$.

Use the connected cut of 56F Loop 4. With address weight $T$ and
budget $s$ there are at most $\max(1,12T/s)$ pieces, each with at
most two child holes. Briefly, the nodes of weight above budget
have fewer than $T/s$ terminals and fewer forks. Isolate these,
detach light children of terminals whole, and group along unary
chains with their side subtrees greedily. Consecutive groups have
combined weight above budget, so a chain of side weight $w$ uses
at most $1+2w/s$ groups. There are at most twice as many chains
as terminals.

At a fixed matrix tie the requested payload variable across pieces
and separate all others by piece. Monotonicity sandwiches the answer
between the two coherent extreme settings, both equal to the
requested bit. Take a deepest piece with disjoint output sets for
the two settings of that bit. Its children have common achievable
outputs, feasible together given the bit since the other variables
were split. Filling those holes gives a projection. Under a uniform
label followed by independent rows on those fibers, each clipping
hits with probability at most $2^{-m}K$. For $m\ge k/4$ this excludes
one piece and yields $T\ge2^m s/(48K)$. For $m<k/4$ program the
first label bit and fix all other rows on the original domain.
At most $2^{O(w\log k)}$ simplified signed trees with $w$ leaves
on $k$ bits exist, giving $\Omega(N/\log k)$ with high probability.
This proves A.

### Two scope tests

The proof of (9) also works for **arbitrary binary gates** if, in
the clipped address trees with the payload tests fixed, every live
address leaf has at most $C\log k$ XOR or XNOR ancestors after
constant simplification, for fixed $C$. Impose the same condition
on the chain endpoint trees in (6), or impose it on the original
pieces before simplification, which suffices for both. Every other
binary Boolean gate is constant, unary or signed AND/OR. Unroll
each XOR by two copies of each argument with signs and push signs
to literals. The size inflation per address occurrence is at most
$k^C$ (up to rounding), including in the sum of sizes for (6).
All dictionary counts use the original binary skeleton. The
projection step still needs its own justification.

For example take $m$ read-once trees on $t$ distinct label bits
each, disjoint across trees, with any essential binary AND/OR
gates and literal signs, and call their outputs $a$. Use the
scalar outer
$$
                f(z,Y,Z)=Y_a\oplus Z_a
$$
with two arrays of $2^m$ label bits. **All** inputs, including
both arrays, are composed with the same $g$. This is ordinary
scalar computation, with a structural hypothesis below. In either
basis $L(f)=\Theta(t2^m)$ by a binary mux upper bound and the
following disjoint restrictions. Number leaves locally in each
tree. For bank $i$ keep the $i$-th leaf in each and set all other
subtrees to side-neutral labels, leaving that literal. Set $Z=0$.
Each bank must support $2^m$ independent projections, hence at
least $2^m/4$ address occurrences by Loop 1. The banks are disjoint.

In a formula for the composition make each bank restriction with
fixed raw representatives, and restrict each $Y$ word to a choice
between two preimages of opposite labels parametrized by one
independent bit. Charge only that bank's raw leaves. Suppose on each
such cut the address test above holds and, at each fixed address,
splitting the nonrequested payload variables by piece leaves the
answer unchanged. For instance it suffices that each payload
variable occurs in just one piece, or that the split computation
is monotone in the separate nonrequested copies with a consistent
orientation per variable. Internal signs may be arbitrary in the
first case. The same deepest-piece argument applies. Complemented
address labels just permute names. Summing the bank charges gives
$$
          L(f\circ g)\ \text{within this class}\ \ge
                         \Omega(L(f))\,2^{v_* k-O(\sqrt k)} .
$$
More precisely this bounds the size of every formula satisfying
the tests, without claiming the unrestricted minimum satisfies
them. The $m<k/4$ restriction uses the same counting argument
with the finite binary basis.

**Self-attack.** Two pieces returning $H(P)$ and $P_a\oplus H(P)$
can jointly decode with XOR yet fail after splitting, e.g. take
$H$ the parity of at least three payload bits other than $P_a$.
Also an unrestricted parity on $w$ independent address bits is
orthogonal in sign form to all degrees below $w$. This defeats
the general degree step even with one gate type. The restricted
scalar test supplies neither missing implication automatically.

## Loop 5 · Mixed reads, shared statistics and optional entries

Use the explicit selector of 56F. The input has two $N$-bit tables
$g,P$ and $k^2$ disjoint blocks of $w=\lfloor N/k^2\rfloor$ bits.
Their parities form $k$ words $X$ of $k$ bits. Return $P_{g^k(X)}$.
This is uniform with $n=\Theta(N)$ inputs. Let $T_0,T_P$ be the
numbers of block and payload leaves and $L$ the total size. Fix
a good balanced table on **all $N$ words**. In each block leave a
single least-used bit live and set the rest to zero, so the live
address weight $T\le T_0/w$. Use
$$
 \lambda=\lceil\log(2k^2+16)\rceil,\quad
 S'=\lfloor N/(1024 k^2)\rfloor,\quad
 s_h=\lfloor S'/(h(\lambda+k))\rfloor,\quad
 Q\le\max(1,12T/s_h).
$$

The two good-table requirements here and in Loop 6 intersect with
high probability under balance. First, for every predictor $A(X)$
formed by $k$ tests on a single binary address tree of at most
$h s_h$ live leaves, with arbitrary payloads fixed on each test,
$$
                       \sum_c\Pr_{X\mid c}[A(X)=c]\le 2 .       \tag{10}
$$
Indeed these predictors have at most $64S'$ description bits by
the contracted skeleton, with $\lambda$ syntax bits and $2k$
endpoint bits per node, allowing also length and constant cases.
For a fixed predictor on uniform rows set
$Y=N\Pr_X[A(X)=g^k(X)]$. For an unrestricted table
$\mathbb E Y^r\le\exp((kr)^2/(2N))$. In $r$ independent matrices
inconsistent prescriptions give zero, and consistency costs a factor
two per occurrence after the first of any word in the normalized
moment. At step $i+1$ a repeat has probability at most $i/N$.
Multiply $1+i/N$ and take $r=\lfloor N/(4k^2)\rfloor$ to obtain
$\Pr[Y>2]\le2^{-r/2}$. Union bound, then condition on balance at
cost at most $N+1$, when $Y$ equals the left side of (10).
This is the fine predictor estimate of 56F.

### A menu valid even for partial records

Mark any set $U$ of at most $h$ pieces. For each outside piece,
matrix and hole filling record a bit if that filling is actually
used at this matrix and payload, and a star otherwise. A set of
payloads admitting a **common total completion** of these joint
records allows all outside computations to be replaced by those
fixed tables. For each payload separately, induction from the
bottom gives exactly its original outputs, because the same child
values recur. Arbitrary simultaneous changes at stars of a single
record are harmless. A common completion must respect the union
of all its forced entries.

At each fixed matrix suppress outside regions with no marked node
below and contract the outside unary chains. At most $h-1$ outside
forks remain, with fewer than $2h$ chain maps including the root
chain and at most $2h$ constant hole inputs to marked pieces.
The wiring is fixed by the cut and $U$. Enumerate their truth
tables and constants in $16h$ bits as in 56F Loop 5. With no
marked piece the root is fixed. Otherwise there is a menu of at
most $2^{16h}$ trees of at most $h s_h$ address weight, one of
which is correct for **all** payloads of the family at each $X$.
The chosen tree can vary with $X$.

If the family shatters $d_0$ coordinates, choose $k$ payloads
giving those coordinates their actual binary names as columns.
At every $X$ with one of these labels a menu member predicts
that name. By (10), $d_0\le C_h=2^{16h+1}$. A free cube of varied
coordinates therefore has dimension at most $C_h$. For an
arbitrary family the log cardinality is at most
$$
                         b_h=(k+1)C_h .                         \tag{11}
$$
Indeed the number of shattered sets is at least the cardinality,
by splitting on one coordinate and counting the union and the
intersection of projected families. There are at most $(N+1)^{d_0}$
sets of size at most $d_0$ by padding a sorted list.

### Automatic histogram bound

For any subset of coordinates let $n_j$ count those present in
exactly $j$ pieces. Keep every coordinate supported inside a
uniform $\ell=\min(h,Q)$ subset of pieces and fix the rest.
Every such cube has at most $C_h$ coordinates, so
$$
     \sum_{j=0}^Q n_j\,\frac{\binom{\ell}j}{\binom Qj}
                              \le C_h .                         \tag{12}
$$
This erases **all** covered groups together. If $Q>h$ the weights
are decreasing and discretely convex. For $0\le j\le h$ the drop
from $j$ to $j+1$ is the weight times $(Q-h)/(Q-j)$, and consecutive
positive drops have ratio $(h-j)/(Q-j-1)\le1$ when defined.
Subsequent drops vanish. Thus for $M=\sum n_j$ with mean $j\le h$,
$M/\binom Qh\le C_h$ by linear interpolation and Jensen. Syntactic
average read at most $h$ suffices. When $M>C_h$, $Q\le h$ is
excluded and $\binom Qh\le(\exp(1)Q/h)^h$ gives
$$
                  Q=\Omega(h M^{1/h}),\qquad
                  T_0=\Omega(N^2 M^{1/h}/k^5).
$$
For $Q>h$ we used $T_0\ge w Qs_h/12$.
The constants are absolute since $C_h^{1/h}\le2^{17}$.
This includes arbitrary high-read outliers inside the average
and arbitrary other coordinates outside it.

### An incidence bound after leakage

Here is a version for simultaneous statistics, allowing different
read counts after fixing them. For a fixed cut choose disjoint
groups $G_U$ of coordinates assigned to sets $U$ of at most $h$
pieces, one group per distinct $U$. Fix the assignment throughout
this argument. Write $M=\sum |G_U|$. Let $(Z_i)$ be deterministic
messages of the full payload vector, of entropies $r_i$ under
uniform independent payload bits. For example these can be the
simultaneous output vectors, across all $X$, of disjoint subtrees.
Use one common message vector for all queries. A residual formula
may use the corresponding representative payload in such subtrees,
preserving correctness on every message fiber. Keep address leaves
and the cut in place. More generally, work with the original tree
and any messages.

Let $t_i$ count the groups that can change message $i$ while
all coordinates outside that group stay fixed. Given all
nongroup bits and all messages, suppose the joint partial outside
records in that section can be covered by $2^{p_U}$ total
completions. Use a worst-case $p_U$ over nonempty sections.
If all residual occurrences of every group bit lie in $U$, take
$p_U=0$. For the uniform full payload, revealing the varying
messages costs at most $\sum_{i:\,U\text{ affects }i} r_i$
in conditional entropy, since conditioning reduces entropy on
average. A completion index costs at most $p_U$ further bits.
Use (11) on each resulting class. Summing the chain rules gives
$$
        M\le \#\{U\}\, b_h+\sum_i t_i r_i+\sum_U p_U .          \tag{13}
$$
Here $\#\{U\}$ counts nonempty groups. In particular write
$\Delta=\sum_i t_i r_i+\sum_U p_U$. With $M-\Delta=\Omega(N)$
and groups assigned to padded sets of size $h$ (or the single
full set if $Q<h$), this proves
$T_0=\Omega(N^2((M-\Delta)/(k+1))^{1/h}/k^5)$.
It permits, for example, total message entropy $N^{2/3}$ with
each message affecting at most $N^{1/4}$ groups and zero extra
completion cost. Even when no individual group exceeds the total
entropy, the shared charge here is $o(N)$. All terms may be
tested by finite enumeration. The condition is on the full
family of sections. A guarantee on one largest fiber would be insufficient.

For a concrete bound on $p_U$, use the partial completion argument
of [56N, Loop 2](../seam_56n_multibranch_matching_trees_and_closed_entrance_vc_rcp/SEAM_REPORT.md).
On $D_0$ joint rows count sets shattered with **no stars** on
the witnessing patterns, including the empty set for a nonempty
family. At partial dimension $d_0$ the count is at most
$(D_0+1)^{d_0}$. At each row the potentials of the two forced
subfamilies sum to at most the current potential. Sets shattered
on both sides also shatter with that row adjoined. Predict the
larger side with fixed ties. A forced mistake halves the potential
upon restricting to that forced side. Record the mistaken row and
iterate, using the last entire prediction at termination.
At most $\lfloor d_0\log(D_0+1)\rfloor$ rows plus padding suffice.
Thus $p_U$ may be taken as
$(1+\lfloor d_0\log(D_0+1)\rfloor)\lceil\log(D_0+1)\rceil$
using uniform upper bounds for the section parameters. Here
$D_0\le4Q\,2^{k^2}$. A constant common completion costs zero.

**Self-attack.** Declaring unused slots optional independently
across payloads without a common completion is unsound. Columns
`0*` and `1*` already conflict. Even for full cubes a single
message equal to the XOR of one bit from every group has entropy
one yet costs one in **each** conditional chain rule. With blocks
of equal length the componentwise XOR loses the entire block
entropy in each such section. This rules out deleting $t_i$
from (13) by subadditivity alone. It does not disprove a stronger
formula argument.

## Loop 6 · Two evaluations at a fiber point suffice

Use the disjoint subtree freezing of 56F Loop 5 at price $B>0$.
For example traverse top down, taking the first nodes with positive
payload count at least $B$ times the log range of their simultaneous
output vector across all matrices, skipping their descendants.
One may also use an antichain with the analogous joint bound.
Freeze the joint statistic on a largest fiber $F$ so that
$R=N-\log|F|\le T_P/B$. Replace only payload occurrences in these
subtrees by those of one common representative, keeping every
address leaf. The residual formula is correct on $F$ for every
matrix.

Use the coarse cut of 56F with
$$
  J_0=2^{32}-33,\quad S=\lfloor\lfloor N/(64J_0)\rfloor/128\rfloor,
           \qquad Q\le\max(1,12(\lambda+2)T/S).
$$
The budget charges $\lambda+2$ per address leaf. For every piece
and constant filling let $f_X$ be the resulting Boolean clipping
as a function of payload. At every $P\in F$ require that some
set of at most $d$ actual payload values forces $f_X(P)$ against
all cube completions, for each $X$ and clipping. No other point
needs such a certificate.

The second good-table condition is 56F (11). For at most $N$
functions $D_A(X)$, each an average of indicators of a specified
two-test answer pattern of one clipping, if
$\sum_A\mathbb E_{X\text{ uniform}} D_A(X)\le V$, then
$$
            \sum_A\max_c\mathbb E_{X\mid c}D_A(X)
                       \le N^{1/16} V^{31/32}.                 \tag{14}
$$
Seeds are independent of $X$. For clarity, apply the relative
bound in Loop 1 with $D=N$, moment 32, $r=k$,
$R_0=\lfloor N/(64J_0)\rfloor$. The bracket is at most
$4N^{1/16}$ and the contracted two-test skeleton fits in $64S$
bits including the pattern. Union over descriptions, move the
maximum inside the seed average, apply concavity there and Hölder
over indices. The prefactor $(4N^{1+1/16})^{1/32}$ is at most
$N^{1/16}$. A disagreement is the sum of two patterns, so we
allow a factor two below.

### A separate initial disclosure for each point

For **fixed** $P\in F$ and nonempty $A$ let $D_A^P(X)$ be the
probability that the clipping changes when just $A$ is resampled
uniformly and independently at $P$. For disjoint $A$,
$$
                          \sum_A D_A^P(X)\le d.                 \tag{15}
$$
Indeed each changing set hits one fixed certificate at $P$.
For a given $A$ call a matrix bad at $P$ if any of the at most
$4Q$ clippings has $D_A^P(X)\ge2^{-d}$. We need the following
one-sided implication. If $P'$ has the opposite output and a
certificate of size at most $d$ agreeing with $P$ outside $A$,
the matrix is bad at $P$. Matching its at most $d$ values inside
$A$ suffices. This implication is about **agreement with the
point**, stronger than agreement on the overlap of two certificates.

Suppose $L\le N^{2+1/32}$, hence $Q\le N^{1/32}k^{O(1)}$.
Write
$$
 \tau=N^{-1/4},\quad b=\lfloor N^{1/16}\rfloor,\quad a=Qd .
$$
For each $P$ call $A$ dangerous if for some label the conditional
probability of a bad matrix at $P$ is at least $\tau$. From
(14)–(15), Markov and a sum over clippings, a disjoint family
of such sets has size at most
$$
                    8Q\,2^d \tau^{-1} N^{1/16}d^{31/32}.
$$
Choose deterministically a maximal disjoint family of dangerous
sets of size at most $1+ba$. Record its union $H(P)$ and the
payload values there. It has at most
$N^{18/32} k^{O(1)}$ positions, including the $1+ba$ factor.
Encode by a padded sorted list and values at entropy cost
$E_0\le N^{18/32} k^{O(1)}$. Group points by this entire record.
For a given group with union $H$, **each** point in it is safe
from danger for **every** nonempty $A$ disjoint from $H$ of
size at most $1+ba$. There is no need to bound the union of the
dangerous sets across all payloads.

### Random repairs and a second point with the same prefix

Fix such a group, $c\notin H$, and $P$ in that group. Draw $b$
fresh independent matrices on label $c$. Before draw $i$, forbid
$A_i$ consisting of $c$ and positions used by earlier repairs.
For the new matrix evaluate the tree at $P$, take deterministic
short certificates of all $Q$ actual clippings, and let $S_i$
be the union of their positions minus $H\cup A_i$. The $S_i$
are disjoint, avoid $c$, have sizes at most $a$, and may be empty.
The draws and sets are independent of the priorities used next.

For **any fixed** second point $P'$ of the same group with
$P'_c\ne P_c$, conditional on the history before draw $i$,
$$
                     \Pr[P'_{S_i}=P_{S_i}]\le\tau.              \tag{16}
$$
In fact if they agree, take a deepest piece with different outputs
at the two points. It has the same child values, and its actual
certificate at $P$ agrees with $P'$ outside $A_i$, including on
$H$. The matrix is bad at **$P'$**. Its safety and freshness of
this matrix prove (16). In particular there was no assumption that
$S_i$ forces the answer for all points after the deletion.

Give the positions outside $H$ independent continuous uniform
priorities and put $\eta=\min(1/2,k/(64a))$. Conditional on the
exact priority $x\ge1-\eta$ of $c$, and for fixed realized sets,
each $S_i$ precedes $c$ with probability at least
$(1-\eta)^a\ge 2^{-2\eta a}\ge N^{-1/32}$. These events are
independent conditional on $x$ since the sets are disjoint.
Thus the probability of at least one preceding repair is at least
$1-(1-N^{-1/32})^b\ge1/2$ for large $k$.

Take uniform $P$ in the group. Given the priorities and the prefix
of $P$ before $c$, draw $P'$ independently from the same conditional
law, without using the matrix draws. At each fixed $x$ in the late
interval write $q_x=\Pr[P'_c\ne P_c\mid x]$. A preceding repair
and a disagreement imply the event of (16) for at least one draw.
For fixed priorities and points the matrices still have their
original law. Keeping the full miss probability and using a union
bound in (16) gives
$$
            q_x\le (1-N^{-1/32})^b+b\tau=o(1).                 \tag{17}
$$
If the conditional probability of one is $z$, the two points
disagree with probability $2z(1-z)\ge\min(z,1-z)$. Thus mean
conditional entropy at that priority is at most the binary entropy
of $q_x$ by concavity and monotonicity on $[0,1/2]$. It is at most
$1/2$ for large $k$. The earlier priorities cost at most one bit.
By the chain rule averaged over orders and then groups,
$$
     R+E_0\ge(N-\max|H|)\eta/2,\qquad
     R=\Omega\left(N\min\{1,kN/(d(\lambda+2)T)\}\right).        \tag{18}
$$
Indeed $N\eta\ge N^{31/32}/k^{O(1)}$ absorbs the disclosure.
At zero address cost take the minimum as one. With $T\le T_0/w$
and $BR\le T_P$, the saturated case gives $L=\Omega(BN)$
and the other gives $T_0T_P=\Omega(BN^3/(kd\log k))$.
Including the initial cap proves B2.

**Self-attack and bridge checks.** Taking the second point after
seeing the repairs could target a different exceptional set for
each matrix. Treating disjoint repairs as unconditionally independent
would give $19/27$ instead of $19/35$ for three pairs. Equations
(16)–(17) use the opposite order of sampling and exact priorities.
A certificate only against completions in $F$ need not make a
resampling change the clipping, since the new point can leave $F$.

For the [56X restriction](../seam_56x_zero_conjunctions_subquad_witness_secrecy_and_formulas/SEAM_REPORT.md)
and [54X matching](../seam_54x_globally_coupled_3cnf_isolation_and_cubic_blocks/SEAM_REPORT.md)
leads, uniform random fixings with live probability $\rho$ give
$\mathbb E\mathcal I(f|_{\rm live})=\rho\mathcal I(f)$ by counting
each edge. De Morgan size $s_X$ gives $\mathcal I(f_X)\le\sqrt{s_X}$
by partitioning opposite inputs into literal rectangles, counting
adjacent pairs by a matching per rectangle and applying Cauchy.
Both routes to the old cap can fail. With two equal guards on $F$
return their common bit there and the parity of all other bits
otherwise. Every tail bit has uniform influence $1/2$, so neither
normalizing a restriction nor a De Morgan expansion certifies the
cap. Two guard bits certify at each point of $F$, and (15) applies
unchanged. This is why the base point in (15) matters. A parity
on the fiber itself may still require all its bits. No automatic
short-certificate theorem for general residual pieces follows.

## Replay and limits of the evidence

Discovery used `gauge briefing F`, `recall lane F`, `join bridges F`,
the donor cards and local reports, the `spectre` parity restriction,
the `peel vc` partial-column example, the `margins` two-view XOR
control, `echelon` rank and Walsh checks, and `peak.sweep` and
`peak.verify_table` on the threshold prices. The archived probe
uses only the Python standard library with integer and rational
arithmetic. No random seed or optimization-sensitive check is needed
for the replay itself.

The signed panel compares 10,752 individual base and subset kernels,
including a noncovered cell. The trimming panel distinguishes repeated
positions from distinct words and checks both nesting orders on all
512 binary three-by-three arrays. The energy panel checks each
record mask and each of 2,048 function and row-set pairs. The threshold
panel uses the rational lower bracket $3081/5000$, exact midpoint
integration on linear intervals, and a separate atom at zero.
It isolates the irrational endpoint by integer polynomial signs.
The scaling panel independently rebuilds the exponent from the
factors at six affinely independent points and on legal high-slot
splits. The minimum **doubled** terminal margins after explicit
color and nominal cell charges are 29,953 at $p=31$ and 31,424
at $p=32$. These finite margins exclude the suppressed asymptotic
factors. The probe also checks nine-bit composed NAE and parity
degrees four and nine.

The structural panels include all 511 nonempty families of ternary
columns on two rows, 4,096 simultaneous star changes, all 255 nonempty
three-bit sections for shattering, 16,384 resampling kernels, 28,416
opposite-certificate instances and every family of nonempty sets
on four positions for the disclosure test. The small replicated-bit
example checks 29,952 ordered repair traces. These are finite
regression tests, not a verification of the asymptotic theorems.

Run from this directory for the two replays. For the mutation
command, run from the repository root with the probe path below.

```sh
taskset -c 6 python3 probe_seam58f.py
taskset -c 6 python3 -O probe_seam58f.py
```

```sh
taskset -c 6 ./tools/mutate rhofloor/sketches/blueprints/seam_58f_beyond_three_fifths_universal_comp_and_unrestricted_b2/probe_seam58f.py --core 6 --seed 58 --limit 6 --check-opt
```

An initial dimension edit caused a timeout by expanding the ternary
universe from 9 to 27 columns. An upfront shape test now rejects it.
Two subsequent survivors weakened the disjointness and target-exclusion
conjunction to OR and changed strict prefix comparison to allow equality.
The original positive cases always met both conditions and used
distinct positions. The probe now tests illegal overlaps and a pair
containing the target. Replaying those two edits and the width edit
individually produced the intended errors in **both** modes.
The final gate killed **6/6** sampled mutants in each mode by
exceptions, with zero survivors and zero timeouts.

```text
signed_cells (10752, 7096, 158)
coloring [4, 48, 72]
trimmed (20736, 36, 2412, 108)
energy (228, 8, 2048)
threshold ('757/1919', '337561/4797500', 582)
scaling [(28394, 3976, 29953, 7383), (32882, 4488, 31424, 7383)]
address (10, 12, [4, 9])
partial (511, 1128, 224, 288, 4096)
incidence (642, 2927, 1730, 1)
detectors (16384, 28416, 2592, 15)
guard (64, '7/2', (64, 64))
repairs (32, 29952, 6912, 5952, '19/35')
budgets ('9/16', [(5047, 1903, 28, 8157, 8148), (5546, 2091, 28, 8965, 8957)])
```

Normal and optimized replays on CPU 6 both exited zero with empty
stderr and byte-identical 492-byte stdout. Its SHA-256 is
`d9cf1a7b61785dfd0bfd0537791da656a7d817622b26582cb5d54bceb3c3ed59`.
The probe source SHA-256 is
`013391d2267257e2cbe38c338a29b5cc190dce0fb16d1456e908898dc18b11bd`.
