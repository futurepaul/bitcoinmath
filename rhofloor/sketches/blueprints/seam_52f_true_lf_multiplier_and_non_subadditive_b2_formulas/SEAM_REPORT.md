# Seam 52F · Charging the address in a programmable selector

Stage 1, base `6dd4c0d`. [Exact probe](probe_seam52f.py).
Predecessors [50F](../seam_50f_unrestricted_krw_entropy_and_b2_formulas_past_neciporuk/SEAM_REPORT.md)
and [49F](../seam_49f_krw_composition_and_formula_lower_bounds_past_n3/SEAM_REPORT.md).

## Results

Write $N=2^k$. A matrix $X$ has $m$ rows of $k$ bits. The same Boolean
table $g$ is applied to every row. Put $a(X)=g^m(X)$, and let $P$ be a
separate payload of $2^m$ independent bits. The selector is $P_{a(X)}$.
All logs are binary unless marked otherwise. The proofs below give two
different results.

1. **Unrestricted universal composition.** With probability $1-o(1)$ over
   a uniform $g$, simultaneously for $k\le m\le 2^{k/2-8}$, put
   $d=k-2\log m$. Every deterministic protocol for $U_m\diamond\mathrm{KW}_g$
   has at least
   $$
   2^{\,m+d-2\sqrt d-O(1)}
   \tag{A}
   $$
   leaves reporting a raw disagreement, even ignoring all reject leaves.
   In particular its communication is at least $m+d-2\sqrt d-O(1)$.
   At $m=\lfloor 2^{2k/5}\rfloor$ this adds $k/5-O(\sqrt k)$ bits to $m$.
   The proof uses balanced restrictions, high moments of a likelihood
   ratio, and the small number of different payload projections a piece
   can produce. The protocol tree may be arbitrarily unbalanced.
2. **An explicit full-basis class bound.** Take $m=k$, put both $g$ and
   $P$ on input, and replace each of the $k^2$ address bits by a disjoint
   parity of width $w=\lfloor N/k^2\rfloor$. Thus $n=2N+k^2 w$.
   At every formula edge count the distinct $P$ variables occurring on
   both sides. If the maximum is $b$, every formula with arbitrary binary
   gates has at least
   $$
     \Omega\!\left(\frac{n^3}{(1+b)\log^5 n}\right)
     \tag{B}
   $$
   **address leaves alone**. This is $\omega(n^2/\log n)$ throughout
   $b=o(n/\log^4 n)$, e.g. $b=\lfloor\sqrt n\rfloor$. Internal signs,
   gate types, depth, the number of occurrences of any one variable and
   the entire use of the input table $g$ are unrestricted. A stronger
   version charges only inconsistently oriented shared payload variables
   at a collection of cuts. It also gives the $b=0$ rate for all
   payload-positive De Morgan formulas, even with arbitrary $B_2$
   computations on the other inputs and unbounded payload overlap.

For the outer function $f(P,z)=P_z$, $L(f)=\Theta(2^m)$ in either basis,
by essentiality and a binary decision tree. Even the **address-only**
cost with all payload computation free is $\Theta(2^m)$ by Loop 1.
Equation (B) at $b=0$ charges $\Omega(w\,L(f)N/k^3)$ while each inner
table is reused $k$ times. This charges repeated outer uses on the
address side. The full arity of $f$ includes its payload. This is a
mixed composition with identity payload inputs. It does not give the
general scalar KRW conjecture or a multiplier for arbitrary vector XOR.

The explicit unrestricted $B_2$ and De Morgan records remain open here.
The distinction matters even for this selector. Loop 6 exhibits a
sharp loss for the projection test and an obstruction to every decoder
seeing a proper subset of a specified cut. I make no priority claim.

### Comparison and checks

* [Chukhin–Kulikov–Mihajlin–Smal, TR26-348](https://eccc.weizmann.ac.il/report/2026/348/),
  [arXiv v1, §6](https://arxiv.org/html/2611.36230v1#S6), Theorem 6.6
  and Lemma 6.7 give $m+k-O(\log k)$ for $m\le k^2$. Their **Lemma 6.5**
  and walk already give this for every fixed polynomial range. Their
  Corollary 6.8 gives $m+(1-3\epsilon)k-O(\log\log k)$ through
  $m\le 2^{\epsilon k}$ for fixed $0<\epsilon<1/3$. Merely replacing
  $k^2$ by $k^3$ would add nothing. (A) improves the exponential regime
  to coefficient $1-2\epsilon$ up to $O(\sqrt k)$ for $0<\epsilon<1/2$.
  Keep their estimate when better. Our argument uses their selector
  reduction and, in the small regime, their repeated-row moment.
* [Mihajlin–Smal, CCC 2021, Conjecture 15](https://drops.dagstuhl.de/storage/00lipics/lipics-vol200-ccc2021/LIPIcs.CCC.2021.38/LIPIcs.CCC.2021.38.pdf#page=6)
  is a conjectural exponential **formula-size** gain for XOR composition.
  The universal game here permits rejection only on equal output vectors
  and accepts any raw disagreement. It differs from ordinary KW for a
  fixed outer function and from strong composition.
* [Dolotov–Gorev v1](https://arxiv.org/abs/2612.29353v1) give NP-completeness
  for the polynomial-list Andreev problem and read input bits from
  separate rows. The separate roles of programmable data and addressing
  are useful here. A projection to a programmable graph does not by itself
  control repeated payload occurrences across formula edges. No hardness
  transfer from their NP-completeness theorem is used.
* Both gauge hunts, the 50F join, and the Andreev recall lookup were
  checked. The branch had no external cache. The main checkout supplied
  recall lead `4d9ad09ecbd3`, checked against the paper. The probe checks
  the resulting widths, masks and LP certificates without tool imports.

## Loop 1 · From histogram colors to a dictionary of projections

**Attack.** Use the minimum chain count after arbitrary column grouping
as a proxy for the outer cost. On the table $p(x\oplus y)$ all columns
have the same weight, so comparability is equality. As in
[51B](../../meta/round51_b_mining_past_rl_crust/SOLUTION_BRIEF.md),
the count is exactly the number of period cosets. On three bits take
supports $\{0\}$ and $\{0,1,6\}$. Both have eight colors, zero minimum
equal-marginal error, and exact full-basis costs **3 and 4** respectively.
The probe enumerates all 256 functions by increasing leaf cost. Up to
input and output signs, the essential binary gates are AND and XOR.
The third control, the low bit, has two colors and cost one.

**Replacement.** Count signed projections that can arise as *an entire
function of $P$*. For a formula $C(X,P)$, say it hits at $X$ when
$C(X,\cdot)=P_{a(X)}$ or its complement. Constants are free, and size
always counts variable occurrences. Suppose $C$ has at most $s\ge1$
occurrences of $X$, with any number of $P$ leaves. For $T>0$ actual
$X$ occurrences, keep the $T$ leaves and the branch points with two
live sides. There are $2T-1$ retained nodes. The chain above each
through the next branch, excluding that branch, implements a unary
map with two endpoint bits depending only on $P$. Include the final
chain to the root. This is the contraction of 50F Loop 1.

All outputs $C(X,\cdot)$ factor through the **same** list of at most
$4T-2$ Boolean functions of $P$. If $l$ distinct signed coordinate
indices occur, choose one realizing $X$ for each. Their joint image
has $2^l$ elements, proving $l\le4T-2$. At $T=0$ at most one index
occurs. This argument counts indices once regardless of sign.

Let $H=m+1+\operatorname{bitlength}(k)$. A list of at most
$2^{32sH}$ predictors $\tau(X)\in\{0,1\}^m\cup\{\bot\}$, each with
at most $4s+1$ non-null labels, covers every such formula in the
following sense. One predictor agrees with $a(X)$ wherever that
formula hits. To construct it, evaluate at $P=0$ and at each of
the $m$ assignments $P_j=\mathrm{bit}_i(j)$. XOR the first answer
into all the others to read an index. Discard answers outside the
formula's realized index list. Spurious hits elsewhere are harmless. For example, XOR a literal
with the AND of all four payload bits at $m=2$. This changes the
function while passing every one of its three public tests.

Indeed each node needs $u=\lceil\log(2mk+16)\rceil$ bits for a gate
or signed leaf and $2(m+1)$ endpoint bits. Prefix order is
self-delimiting by arity. Reserve $(4s+1)(m+1)$ bits for a padded
dictionary including a null flag. The sum of the tree counts over
$1\le T\le s$ is at most $2^{2s(u+2m+2)+1}$, and one extra flag
and $m+1$ bits suffice for zero-data formulas. These costs fit the
stated bound. Recording only the $m$ bit tests misreads a complemented
projection. Conversely these tests by themselves need not certify a
projection, hence the separate range argument.

## Loop 2 · Repeated rows, and a sharp obstruction from imbalance

Use uniform independent rows of $X$ from the $N$-word cube. For a
fixed predictor write $q(g)=\Pr_X[\tau(X)=g^m(X)]$. For integer $t\ge1$,
sample $t$ matrices with replacement. Their prescriptions on $g$ either
conflict, giving probability zero, or cost one fair bit per **distinct**
word. At step $j+1$ the chance of a repeat is at most $j/N$. Thus,
as in TR26-348 Lemma 6.4,
$$
 \mathbb E_g q(g)^t\le 2^{-mt}\prod_{j=0}^{mt-1}(1+j/N)
 \le 2^{-mt}\exp((mt)^2/(2N)).
 \tag{1}
$$
Here $\exp$ is natural. For $m=k$, $t=\lfloor N/(4k^2)\rfloor$
gives $\Pr[q(g)\ge2^{1-k}]\le2^{-t/2}$. With
$s=\lfloor N/(1024 k^3)\rfloor$, Loop 1 costs $32sH<t/2$ with
slack $\Omega(N/k^2)$ for large $k$. Hence almost every table has
$$
 \Pr_X[C\text{ hits}] \le \delta=2^{1-k}
 \quad\text{for every piece of address cost at most }s .
 \tag{2}
$$
There is no enumeration of its payload subtree or of hit sets. In
particular the table can be fixed **after** the original formula is
given. A check on all one-address-bit predictors with a three-bit
parity table shows why duplicating a sampled row is different from
reusing the function on independent rows.

**Attack.** Improve the $N/m^2$ tail in (1) for all predictors and
unconditioned tables. A constant predictor of $0^m$ already rules this
out. With $N/2+\lceil N/(2m)\rceil$ zeros,
$q\ge2^{-m}(1+1/m)^m\ge 2^{1-m}$. For $2\le m\le\sqrt{N/\log N}$ this layer alone
has mass $2^{-O(N/m^2)}$. Indeed the central mass is at least
$1/(N+1)$ and its ratio to the layer $j$ steps away is the product
of $(N/2+i)/(N/2-i+1)$ for $1\le i\le j$. The log is $O(j^2/N)$
for $j\le N/4+1$. At $N=64,m=8$ already 35 zeros suffice, 34 do
not. The next loop removes the singleton terms responsible for this
example and pays for the number of labels a piece can actually name.


## Loop 3 · Balanced tables and a small set of possible answers

**Attack.** Balance $g$ but bound every likelihood by its maximum over
all $2^m$ labels. Even the $p$-norm argument below would then charge
$m/p$ bits of depth. The range in Loop 1 will replace that by
$\log(4s+1)/p$. Taking arbitrarily high moments also fails because
there are $2^p-p-1$ overlap terms.

Work on any fixed domain of even size $D$. Use signs for functions
and labels. Let $\mathcal B$ be any family of balanced sign tables
with $|\mathcal B|\ge2^{D-R}$, $R\ge0$. Rows are independent uniform
points of this domain. For each label $c\in\{-1,1\}^m$ set
$$
 Z_c(X)=2^m\Pr_{g\in\mathcal B}[g^m(X)=c]
       =\mathbb E_{g\in\mathcal B}\prod_i(1+c_i g(X_i)).
$$
All family averages are uniform. Let $p\ge2$ be an integer,
$J=2^p-p-1$, $A=Jm$. Then
$$
 \mathbb E_X Z_c^p\le
 \exp\!\left(\frac{A^2}{2D}+\frac{2RA}{D}\right).
 \tag{3}
$$

**Two-table estimate.** For independent $g,h$ uniform in $\mathcal B$
and a fixed sign pattern $v$ on the domain, for $a\ge0$,
$$
 \mathbb E\exp\!\left(\frac aD\sum_x v_x g(x)h(x)\right)
 \le \exp\!\left(\frac{a^2}{2D}+\frac{2Ra}D\right).
 \tag{4}
$$
Here balance is unnecessary. Set $\lambda=a/D$, $\rho=\tanh\lambda$.
The exponential kernel is $\cosh(\lambda)^D$ times the product of
$1+\rho v_xg(x)h(x)$. Under the *uniform cube* the product is the
density of a pair of $\rho$-correlated sign strings after flipping
one by $v$. For $\mu=|\mathcal B|/2^D$, the desired expectation is
$\cosh(\lambda)^D\langle1_{\mathcal B},T_\rho 1_{v\mathcal B}\rangle/\mu^2$,
where $T_r$ averages over independent sign copies of correlation $r$.
By self-adjointness, $T_{\sqrt\rho}^2=T_\rho$, Cauchy–Schwarz and
the two-point inequality below, the inner product is at most
$\mu^{2/(1+\rho)}$. Now $\log_e\cosh\lambda\le\lambda^2/2$ by
integration and $\rho\le\lambda$, proving (4).

For completeness, $\|T_{\sqrt\rho}f\|_2\le\|f\|_{1+\rho}$ for
nonnegative $f$. On one bit normalize the two values to $1\pm z$,
$0\le z\le1$, omitting the identically zero case. For $q=1+\rho$ the
average of $(1\pm z)^q$ is at least $1+q(q-1)z^2/2$ since all
subsequent even binomial coefficients are nonnegative (use continuity
at one). Raising to $2/q$ gives at least $1+\rho z^2$. Tensorize by
induction. Apply the estimate on the first coordinates with the last
one fixed, then use Minkowski to move the last-coordinate $L_2$ norm
inside the first-coordinates $L_q$ norm, then apply the one-bit estimate.
This supplies the needed special case of hypercontractivity.

**Higher moments.** Expand using $p$ independent tables $g_1,\ldots,g_p$
from $\mathcal B$. For a nonempty index set $I\subseteq[p]$ put
$R_I=D^{-1}\sum_x\prod_{j\in I}g_j(x)$. The expected row factor is
$1+\sum_{|I|\ge2}c_i^{|I|}R_I$ because each singleton vanishes
**for each table**. All these factors are nonnegative. Bound their
product by $\exp(\sum_{|I|\ge2} b_I R_I)$ where
$b_I=\sum_i c_i^{|I|}$. By convexity this is at most the average
of $\exp(J b_I R_I)$ over the $J$ sets. For each set, condition on
all but two of its tables. The other factors and the sign of $b_I$
are now fixed flips in (4), with $a=J|b_I|\le A$. Averaging proves
(3). No independence between different overlap terms was used.

**Counting bad tables.** If $A^2\le D$ and $R=\lfloor D/A\rfloor$
then (3) is below 16. For a fixed predictor with at most $l$ non-null
outputs, write $E_c=\{X:\tau(X)=c\}$. Hölder on each cell and then on
the disjoint cell masses gives
$$
 2^m\mathbb E_{\mathcal B} q(g)
 =\sum_c\mathbb E_X 1_{E_c} Z_c
 \le 16^{1/p}\sum_c\Pr(E_c)^{1-1/p}\le (16l)^{1/p}.
 \tag{5}
$$
Consequently fewer than $2^{D-R}$ balanced tables can exceed the
corresponding threshold for this predictor. Otherwise use precisely
those tables as $\mathcal B$. There are at least $2^D/(D+1)$ balanced
tables. Take
$$
 s=\lfloor R/(128H)\rfloor,\qquad
 \delta=2^{-m}\big(16(4s+1)\big)^{1/p}.
 \tag{6}
$$
Whenever $s\ge1$, the chance over a uniform balanced table that *any*
piece of cost at most $s$ hits on more than $\delta$ of the matrices
is at most $(D+1)2^{-3R/4}$, by Loop 1. All rows are drawn again
independently, even on the restricted domain.

**Recovering a random unrestricted inner.** Take $D=N/2$. Except with
probability $o(1)$ both fibers of a random $g$ have at least $D/2$
points by the variance bound. Choose $D/2$ points uniformly from each
fiber and retain their union. Conditional on that union the restricted
table is uniform balanced by permutation symmetry. We only need the
existence of one such domain, since a protocol or formula on the
full cube must work on it. This is a restriction on the test
distribution. There is no cost for specifying the domain in an
address formula. The predictor count works for *each* fixed domain.

For $k\le m\le 2^{k/2-8}$ set $p=\lfloor\sqrt d\rfloor$ with
$d=k-2\log m\ge16$. Then $A^2\le D$, $R\ge\lfloor\sqrt D\rfloor$,
and $s\ge1$ for large $k$. Also $\delta<1$ since $s\le N$,
$p\ge4$ and $m\ge k$. A union over all those $m$ costs $o(1)$.
As $J=\Theta(2^p)$ and $H=\Theta(m)$, $\log s=d-p-O(1)$ (up to
absolute bounded rounding). Thus
$$
 \log(s/\delta)\ge m+(1-1/p)(d-p)-O(1)
                 \ge m+d-2\sqrt d-O(1).
 \tag{7}
$$
For a finite check take $k=500$, $m=2^{200}$, $p=10$. Then
$2^{82}\le s<2^{83}$ and the probe checks
$s^{p-1}>80(48\cdot 2^{60})^p$, enough for
$s/(48\delta)>2^{m+60}$. The unbalanced count at the same
parameters would have $m^3>N$.

The remaining issue is converting density for a **small** piece
into a size bound for a completely unbalanced tree.

## Loop 4 · Cut a protocol into pieces and charge its non-reject leaves

**Attack.** Stop at the roots of maximal subtrees with at most $s$
address leaves. A comb can shed just one address leaf per stop. A
subtree can also contain arbitrarily many reject leaves, so bounding
the total size of a subtree buys less than bounding its address cost.

**Cut rule.** In a binary tree of address cost $T>s$, partition all
vertices into at most $12T/s$ connected pieces, each with at most
$s$ address leaves and at most two downward holes (edges to children
in other pieces). Call a node heavy if its subtree weight exceeds $s$.
The heavy tree has fewer than $T/s$ terminal nodes by disjointness
and one fewer binary forks. Make the terminals and forks singleton
pieces and detach each light child of a terminal as a whole piece.
On each maximal chain of unary heavy nodes include each node's light
side tree with it. Group consecutively and greedily up to capacity
$s$. Adjacent groups together weigh more than $s$, so a chain of
weight $v$ gives at most $1+2v/s$ groups. There are at most twice
as many chains as terminals, by suppressing unary vertices and
allowing an initial chain. Summing gives the claimed constant, including
all zero-weight fringes. A clipped piece with its holes fixed to
constants is an ordinary formula.

**How a projection passes a cut.** For fixed $X$ put $c=a(X)$.
Give each piece its own copies of the payload variables it reads.
Tie all copies of $P_c$ to a single bit. Suppose that for every
assignment of all remaining independent copies the root equals this
bit. Compute two sets of possible output values at each piece, one
per value of the bit. The sets are nonempty. At the root they are
disjoint. Take a deepest piece whose two sets are disjoint. Each
child has intersecting sets. Choose a common value as a constant
for each hole. These choices can be realized together for each bit
value since different subtrees have independent variables once the
bit is fixed. Hence this piece with these constants is $P_c$ or
$\neg P_c$ for every setting of its other local variables. Its two
nonempty disjoint sets are opposite singletons. This proof works
unchanged if some other variables were pinned in advance. Taking the
first separating piece from the root can fail, as the probe checks.

If the split formula is monotone increasing in all its payload copies,
the hypothesis follows by sandwiching between all other copies zero
and all other copies one. Both extremes are genuine unsplit settings.
Consequently the $Q$ pieces with their at most four hole fillings
satisfy $1\le4Q\delta$ under either (2) or (6). The case $T\le s$
is excluded by applying the hit bound to the whole selector when
$\delta<1$. Thus
$$
                        T\ge s/(48\delta).
 \tag{8}
$$

**Universal game.** On a nonempty transcript rectangle a raw
disagreement has fixed orientation. Use the literal one on Alice's
side. A reject rectangle has a single common label $c$ on both
sides and gets $P_c$. Put OR at Alice splits, AND at Bob splits.
As in TR26-348 Lemma 6.1 with both conventions reversed, the resulting
formula is at least $P_{a(X)}$ on Alice's side and at most $P_{a(Y)}$
on Bob's. Induct on the rectangle tree. At the root both sides range over the same domain,
so the inequalities coincide. Payload leaves are positive, and the
address cost is exactly the number of raw leaves after pruning empty
branches. Equations (7)–(8) prove (A). Log leaf count lower-bounds
depth. No reverse simulation for XOR gates is assumed. At $m=k$,
(2) gives $\Omega(2^kN/k^3)$ raw leaves by the same argument.

A finite protocol in the probe sends two OR outputs, rejects on a
match, and otherwise descends on the first unequal row. It constructs
all nonempty rectangles and tests the resulting selector for every
payload. This also checks the orientation convention at splits.


## Loop 5 · Explicit near-cubic cost with crossing variables

**Attack.** Apply (8) directly to every $B_2$ selector. The two pieces
$P_c\oplus H(P)$ and $H(P)$ can XOR to a projection although neither
piece is a projection of the right index. Even after filling the
second output by a constant the first need not work. The following
repair keeps track of which copies must remain synchronized.

For each $X$ and partition as above, call a label shared if it occurs
in more than one piece. Split the copies by piece as in Loop 4.
Let $D_X$ consist of the shared labels whose independent copies do
not all have a common monotonicity direction in the **root function**
with $X$ fixed. A constant dependence permits either direction.
If a copy has both positive and negative influences in different
settings, its label belongs to $D_X$. One may overestimate $D_X$ by
all shared labels. For a piece $u$ let $B_u$ be its set of payload
indices and put
$$
 b_u=\max_X |B_u\cap D_X|.
$$
This permits unrelated signs and arbitrary computation internal to a
piece. A label used only there needs no monotonicity property at all.

Tie the copies of $P_c$, $c=a(X)$, and fix all labels in
$D_X\setminus\{c\}$ to zero. The root still computes $P_c$ for
every choice of the remaining independent copies. Indeed, sandwich
the split **shared** variables other than $c$ between their two
coherent extremal assignments in their respective monotonicity
directions. Keep private labels at their actual values. Both endpoints
are genuine payload settings and give the same bit. Loop 4 now gives a
piece $u$ and hole filling yielding a signed projection provided at most
$b_u$ other local labels are fixed to zero. The choice can depend on
$X$.

**Removing the adaptive pins.** For each piece independently keep each
payload label live with probability $1/(b_u+1)$ and set the rest to
zero. The witness at $X$ survives if $c$ is live and all its required
pins are zero. For $b_u\ge1$ the probability is at least
$(b_u+1)^{-1}(b_u/(b_u+1))^{b_u}\ge 1/(4(b_u+1))$, and for zero
it is one. Assign each $X$ to one witnessing piece. For any fixed
restriction, all four possible fillings of that piece together hit
on measure at most $4\delta$. Averaging over the restrictions **after**
the uniform small-piece theorem gives
$$
                 1\le16\delta\sum_u(1+b_u).
 \tag{9}
$$
In particular this is a constraint on every such partition, including
partitions chosen with knowledge of the formula. This step would fail
if the small-piece bound applied only to a single predetermined
restriction. Every label used in $u$ and elsewhere crosses one of
its at most three boundary edges. Thus $b_u\le3b$ for the original
edge parameter. By the cut count,
$$
                 T\ge \frac{s}{192\delta(1+3b)}.
 \tag{10}
$$
More generally (10) holds with $3b$ replaced by the mean of $b_u$
on the chosen partition. At $b_u=0$ for all pieces one can drop the
factor four from the pinning step.

**Putting both tables on input.** Use $m=k$, $s,\delta$ from (2).
For the explicit function in (B) fix any good $g$ in the input table.
For each data parity keep one uniformly chosen position and fix all
others to zero. Leave the formula tree intact with constants at
dead leaves. It now computes the selector on every matrix. The
payload edge counts did not increase. If there were $T_0$ data leaves
before restriction, the expected new cost is $T_0/w$, including the
full multiplicity of repeated leaves. Apply (10) to each choice and
average to get
$$
 T_0\ge \frac{w\,s\,N}{384(1+3b)}.
 \tag{11}
$$
This proves (B). There is no advice in the function. A uniform
algorithm looks up the first input table at the $k$ computed words
then looks up the resulting address in the other input table.
One can pad to intervening lengths by using the largest construction
fitting the length, since consecutive lengths have bounded ratio.
A payload-read-once implementation exists with $O(N^2 w)$ leaves.
Use a binary mux tree over the payload and at each test insert a
lookup into the first input table with parity addresses. Negating
a test costs no extra copy beyond the two already used at a mux.
For bounded $b$ the upper and lower bounds agree up to logarithms. At $k=128$ even the numerical right side of (11)
for $b=2^{64}$ exceeds $(3N)^2/k$.

**The ceiling and an actual cheap control.** On these same $n$ inputs
every calibrated vector aggregator of [50F, equation (10)](../seam_50f_unrestricted_krw_entropy_and_b2_formulas_past_neciporuk/SEAM_REPORT.md)
is $O(n^2/\log n)$ even for our hard target. The new test is the
probability of a correct signed payload projection as a function
of the entire remaining table, together with the cost of splitting
the formula. The first quantity is not gate subadditive (Loop 6).
The correction in (9) depends on the arrangement of occurrences.

For a cheap comparison keep the two input tables and data layout.
Partition the $N$ bits of the first table into $k$ nearly equal
parts. Form address bit $i$ by XOR of the $kw$ data bits of row $i$
and the bits of part $i$. Output the addressed payload bit. All
variables are essential. Each address bit costs $O(N/k)$, so the same
payload-read-once mux has cost $O(N^2/k)$. Conversely there are $kw$
disjoint banks each taking one data bit in every row. On each bank,
holding other data and the first table zero, varying $P$ supplies all
$2^N$ Boolean strings. The contracted tree with $T_i>0$ bank leaves
can supply at most $4^{2T_i-1}$ by its endpoint tables. Summing yields
$\Omega(kwN)=\Omega(N^2/k)$, even unrestricted. Both examples have a
table-on-input interface, every payload index, and a zero-overlap
implementation. The cheap one violates the needed hit estimate.
After the live restriction its address is row parity plus a fixed
offset. A *single* decision tree for the full selector would exceed
$s$, but a piece multiplexing just two labels differing in one bit
can compute the right projection on mass $2^{1-k}$, and with two
bits and four labels it reaches $2^{2-k}$ at cost $O(k)$.
The arrangement theorem therefore needs both ingredients.

## Loop 6 · Exact losses at the boundary

**One piece with common pins.** Take $r\ge2$ independent payload
bits and a uniformly addressed index $c$ (use powers of two for
a literal binary mux). Let $H=\bigoplus_j P_j$. Expose outputs
$H$ and $P_c\oplus H$, joined by XOR. These are full-basis formula
pieces, with a separate copy of $H$ in the second piece. On the
unrestricted payload neither output is a signed projection of the
**correct** bit. Their XOR always is. Thus even the hit probability
itself violates gate subadditivity, $1>0+0$.

Take any single common restriction leaving a set $I$ live, fixing the
rest to any constants independently of the address. For $c\in I$
the surviving linear supports are $I$ and $I\setminus\{c\}$.
A correct signed projection occurs exactly when $I=\{c\}$.
For $c\notin I$ there is no such projection. A singleton achieves
mass $1/r$ and no distribution over common pins improves it.
This is sharp as a worst-case guarantee for this test on an arbitrary
cut of an $r$-label selector. Retain one most frequent label alone.
On inputs asking for that label every other payload bit is fixed,
so the two executions differ at the root and a deepest differing
piece has common child values. Those constant fillings give the
required literal. The guarantee is at least $1/r$. This explains
the order of the boundary loss even if one optimizes the pins.
It is a statement about extracting from the specified pieces, not
about the minimum formula size of this masked example.

**Many pieces, arbitrary decoders.** Jointly decode up to $r-1$ of
$r$ outputs, without pinning, with complete knowledge of their
truth tables at a fixed address. Use the binary row vectors
$$
 v_i=e_i+e_r\ (1\le i<r),\qquad
 v_r=e_c+\sum_{i<r} v_i.
$$
Output the $r$ linear forms on $P$. Each is realizable with XOR
and the last uses a selector for $P_c$. The first $r-1$ rows
span exactly the even-weight subspace, the last is odd, and the
unique representation of $e_c$ uses **all** rows. Since the output
map is onto, change just one missing output while holding every
observed value fixed. The requested bit flips. Even a nonlinear
decoder cannot recover it from any fixed proper subset. Adaptive
query trees that stop early have the same indistinguishable
completion on that path. All $r$ suffice by XOR. The probe replays
the binary rank and missing-output certificates by direct enumeration
for every address through $r=8$. This statement treats the pieces as black boxes. A
different cut, inspection of the masks internally, or joint decoding
after pinning may give more information.

**Exponent check and Round 53.** For $m=2^{\alpha k}$ up to rounding,
write $u$ for the available exponent of the bad-family deficiency
and $v$ for the exponent of the piece size. Ignoring subexponential
losses, maximize surplus $z$ subject to $z\le v$, $v+\alpha\le u$,
$u\le1-j\alpha$. The collision proof uses $j=2$, the balanced proof
$j=1$. Summing all rows with unit prices gives the optimum
$1-(j+1)\alpha$, attained with equality throughout. A negative value
means no positive surplus from those constraints. This tiny LP only
audits the rates of these two proofs. The actual parameter choices
are in (1)–(7).

The next gap in (A) is the two powers of $m$. One is in the
deficiency budget of (3), one in describing the payload names and
endpoint tests. The next explicit question is to remove the
$1+b$ loss in (11) for high-overlap trees. A formula near the
Nečiporuk scale must incur mean conflicting overlap
$\Omega(N/k^4)$ on the above cuts for a live restriction of at
most average cost. To rule it out, a joint test must charge how
often the masks themselves are computed across different cuts.
Merely allowing more observations at a single cut meets the invertible
linear example above.

## Reproduction and limits

Discovery used `tools/margins` for the support controls,
`echelon.rank/solve` over the binary field for the mask rows and
`peak.peak/verify` for the rate comparison, pinned to CPU 6.
The [standalone probe](probe_seam52f.py) uses integers and exact
fractions. It accepts a mutant rejection only at its named mismatch.
The six rows exercise optimal small formulas and endpoint orientations,
repeated-row consistency and binomial tails, balanced replicas and
noise inequalities, tree partitions and protocol conversion, split
variables and survival probabilities, and cut decoders and LP prices.
The finite checks test proof mechanisms. Asymptotic bounds follow
from the proofs, not extrapolation of the finite examples.

```text
taskset -c 6 python3 probe_seam52f.py
taskset -c 6 python3 -O probe_seam52f.py

dictionary ([(8, 3), (8, 4), (2, 1)], 4096) mutants rejected 7
collisions (8520, 4909681879787590781, 128) mutants rejected 6
balanced (('31/4', '17/2'), 82) mutants rejected 9
cuts (2150, 13249, 256) mutants rejected 4
split (16, 20, 8, [5, 9, 6, 10]) mutants rejected 8
barriers (33, 199, 784) mutants rejected 5
```

Both runs exited zero, with empty stderr, **39** mutant rejections
and byte-identical **315-byte** stdout. SHA-256
`53f01ac1464734945ba4da3d371882d7b4c61937e2fac2b15dd8c0cc4d998355`.
