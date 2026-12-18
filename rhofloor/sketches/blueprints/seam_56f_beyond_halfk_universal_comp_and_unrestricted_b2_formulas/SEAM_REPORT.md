# Seam 56F · A three-fifths gain and what survives erasing pieces

Stage 1 on `533c498`. [Exact replay](probe_seam56f.py).
Predecessors [55F](../seam_55f_collision_formula_comp_and_unrestricted_dense_b2/SEAM_REPORT.md),
[54F](../seam_54f_row_bit_universal_comp_past_half_k_and_dense_masks/SEAM_REPORT.md)
and [53F](../seam_53f_cross_cut_mask_charging_and_universal_comp_past_half_k/SEAM_REPORT.md).

## Proposed results

Write $N=2^k$, use binary logs and count occurrences of variable leaves.
All asymptotic statements are for sufficiently large $k$. These are
research claims pending review.

* **A.** With probability $1-o(1)$ over one uniform Boolean table $g$,
  simultaneously for **every** $m\ge1$, deterministic protocols for
  $U_m\diamond\mathrm{KW}_g$ with $T$ raw disagreement leaves satisfy
  $$
                    \log T\ge m+\tfrac35 k-O(\sqrt k).
  $$
  This includes unrestricted row reads. It also lower-bounds communication.
  The proof uses both signs of the interpolation parameter. It charges
  empirical samples by a mean plus an exceptional term and bounds the
  existential quantifier in that term by random parities of tree outputs.
  The argument needs De Morgan address computations. The grouped
  outer-size example below survives, general scalar KRW remains open.
* **B1.** For the explicit selector in Loop 5 with the **full binary
  basis**, put $1\le h\le k/(128\lceil\log k\rceil)$. If each payload
  bit has at most $h$ occurrences, then
  $$
                   L=\Omega\left(\frac{N^{2+1/h}}{h k^5}\right).
  $$
  Only membership in at most $h$ pieces of the finer cut is needed.
  A second bound $\Omega(N^{2+1/(2h)}/(h k^3))$ survives simultaneous
  leakage of up to $N^{1/4}$ bits on the other cut as specified there.
  The pieces may compute arbitrary functions, including
  dense parities. There is no certificate hypothesis. The underlying
  bound on the largest fiber left by erasing any $h$ pieces holds for
  **every** formula. It gives an automatic decomposition using all
  clipped output functions of the remaining pieces.
* **B2.** On the separate, coarser cut in Loop 6, the two-query rate
  $$
        L=\Omega\left(\min\left\{N^{2+1/32},NB,
                         \sqrt{BN^3/(kd\log k)}\right\}\right)
  $$
  holds for certificates of size $1\le d\le k/8$ needed **only at
  fiber points**, if each clipping has uniform total influence averaged
  over the address at most $N^{1/2}$. This permits arbitrarily high
  sensitivity at individual points. We also give a structural version
  using automatic subtree selection and a residual real degree bound
  $r$, with $d=2r^3$. For $B=\Theta(N)$ and constant $d$ the rate
  is $\Omega(N^2/\sqrt{k\log k})$.

Neither formula result resolves the unrestricted explicit
$\omega(n^2/\log n)$ question. No complexity-class separation or
priority claim is intended.

## Loop 1 · A small dictionary on every marked slice

In the universal game the inputs are two matrices of $m$ words of
length $k$. An answer must give a differing raw bit, with rejection
also allowed when the two vectors of row labels under $g$ agree.
Prune empty branches. Each raw rectangle fixes an orientation, giving
a literal true on Alice's side. A reject rectangle has one common
name $j$, giving the independent positive payload bit $P_j$. Use OR
at Alice splits and AND at Bob splits. For every payload the formula
at each rectangle is at least the named bit on Alice's side and at
most the named bit on Bob's, inductively. At the root use both sides
at the same matrix to get $P_{g^m(X)}$. Only raw leaves cost address
occurrences. In particular the tree is monotone in all payload copies.

Take
$$
 p=\lfloor\sqrt k\rfloor,\quad
 s=2^{\lfloor3k/5\rfloor-32p},\qquad H=2^{\lfloor k/5\rfloor}.
$$
Consider a clipped piece $C$ with at most $s$ address occurrences,
allowing arbitrary constant hole fillings. Rename rows in order of
first appearance. There are at most $s$ rows. A projection at $X$ is
an identity $C(X,P)=P_j$ for **all** payloads. Equivalently, by
monotonicity, the outputs on $e_j$ and $\mathbf1-e_j$ are one and
zero respectively. Dropping monotonicity invalidates this test.

Retain the $w>0$ address leaves and their binary branch points.
On each of the $2w-1$ nodes a unary chain up to the next node or the
root has two endpoint bits depending only on $P$. Thus all outputs
factor through at most $4w-2$ bits. Since any realized projections
jointly realize the full cube, at most $4w-2$ occur. With no address
leaf there is at most one. This contraction works for arbitrary binary
gates.

**Attack.** Count only rows and cells. Even for $s/k$ rows a partition
can decode $k$ bits with vanishing error. For each bit test equality
across two blocks of $t=\lfloor s/(2k^2)\rfloor$ rows. With constant
opposite labels there is no equality. With the same constant label on
a balanced domain of size $D=N/2$, the count has mean $2t^2/D$ and
variance at most that mean by pairwise independence, including shared
endpoints. The union bound on misses is $kD/(2t^2)=o(1)$. The cost of
evaluating the partition matters.

We use a **coarsening** that preserves short descriptions of all cells
jointly. Choose $q=64(p+1)k$ payload tests. Give each of the at most
$4s$ realized indices its own binary column of length $q$, setting other
payload bits to zero. Let $f_j(X)$ indicate equality of the $q$ answers
to column $j$. These disjoint cells contain all genuine projections.
They may include nonprojections. Each is a De Morgan formula of size
at most $qs$ after constants are simplified, pushing negations to leaves.

The columns can be chosen distinct so that, whenever at most $p$ rows
with a total of $w$ occurrences vary and all others are fixed, **at most
$64\max(1,w)$ cells occur**. To see this, choose independent fair
columns, initially ignoring distinctness. For $w\ge1$, any $q$-output
slice has a common contracted skeleton with $w$ leaves, gate and bit
names, and two arbitrary $q$-bit endpoints per node. At most $8qw$
bits suffice for large $k$, including the node syntax and marked row
names. A violation with $r=64w$ distinct hits is covered by guessing
this description, $r$ indices and $r$ marked inputs. For each guess
the prescribed independent columns have probability $2^{-qr}$.
The log of the union bound for that $w$ is at most
$8qw+(p+1)kr-qr=-55qw$. Summing over $w$ and adding
$\binom{4s}2 2^{-q}$ for aliases proves existence. At $w=0$ the
output is constant. The guess includes all endpoint data even when
those data depend on the columns.

### Row differences and a degree proof

Allow any product law on the words. For ordered distinct row indices
$I$ write $\Delta_I$ for the alternating difference with replacement
minus base in each marked row. When replacements are independent
copies, expansion in tensor orthonormal bases on the supports gives
$$
 \mathbb E|\Delta_I f|^2
       =2^{|I|}\sum_{S\supseteq I}\|f_S\|_2^2,                  \tag{1}
$$
where $f_S$ is the part supported on exactly the rows in $S$. Indeed
a missing row gives zero and each centered factor contributes two
to the second moment. Orthogonality kills cross terms.

We give the analytic input for completeness, following the span-program
construction used in 55F. A De Morgan formula with $w$ leaves has
uniform error $N^{-100p}$ at polynomial degree $k^{O(1)}\sqrt w$.
Use an available edge for each true literal, joining children in series
at AND and parallel at OR. Conductances can ensure on true instances
a unit flow of energy $\sum I_e^2/c_e\le\sqrt w$, and on false ones
a terminal potential drop one, constant across available edges, of
energy $\sum c_e(\Delta\phi_e)^2\le\sqrt w$. Start with conductance
one. In series scale child $i$ by $\sqrt{w/w_i}$, sending the flow
through both or placing the drop on a false child. In parallel scale
by $\sqrt{w_i/w}$, using a true child for flow or adding both potential
costs.

Add an always available terminal edge of conductance
$\alpha=1/(4\sqrt w)$ with coordinate $e$. Let $B$ be the incidence
matrix scaled on columns by square roots of conductances, $\Pi$ the
projection onto $\ker B$, $A$ diagonal availability and $M=A\Pi A$.
The spectrum is in $[0,1]$. A true flow closed through the new edge,
divided by square roots of conductances and rescaled to entry one
there, is a one-eigenvector of squared norm at most $5/4$. Thus $e$
has spectral mass at least $4/5$ at one. In the false case
$u=B^\top\phi/\sqrt\alpha$ satisfies $Au=e,\ \Pi u=0$ and
$\|u\|^2\le1+4w$. Cauchy on $(1-\Pi)Ax$ gives
$|\langle e,x\rangle|^2\le(1+4w)\langle x,(1-M)x\rangle$.
Hence there is no mass at one and
$\sum_{\lambda<1}\|e_\lambda\|^2/(1-\lambda)\le1+4w$
by taking $x_\lambda=e_\lambda/(1-\lambda)$.

With $b=\lceil8\sqrt{1+4w}\rceil$ the polynomial
$$
       \frac{1-T_b(2z-1)}{2b^2(1-z)}
$$
has value one at one since $T_b'(1)=b^2$ by the Chebyshev recurrence.
It lies in $[0,1]$ by $|\sin(bx)|\le b|\sin x|$, and is at most
$1/(b^2(1-z))$ below one. Its $e,e$ entry on $M$ separates $4/5$
from $1/64$ at degree at most $2b$ in input bits. Binomial majority
on $O(pk)$ trials attains the stated error since
$2^n(1/5)^{n/2}$ decays exponentially. Constants need no edges.
The same proof works with any fixed larger constant in the error
exponent. An arbitrary $B_2$ address tree could compute parity on
$w$ leaves, whose sign is orthogonal to every lower degree polynomial.

Below, factors $k^{O(a)}$ at order $1\le a\le p$ are suppressed in
estimates marked $\lesssim$. Constants in this notation are absolute.
For $r\le a$, summing (1) over ordered $r$-tuples and cells gives
$$
               \sum_{I,j}\mathbb E|\Delta_I f_j|^2
                          \ \lesssim\ s^{r/2}.                 \tag{2}
$$
Bit degree bounds row degree. Count tuples below the approximating
degree and use disjointness for the total squared mass. Above it,
the squared tail per cell is at most $N^{-200p}$ and at most
$2^r s^r$ is lost in (1). The estimate survives arbitrary fixed rows.

## Loop 2 · Paying for a supremum and separating the signs

**Attack.** After an empirical error, maximize over the exceptional
word, then sum the usual derivative estimate. The maximizing word
may differ for every tuple and base. Moving it outside the sum
reverses the useful inequality.

Let $V$ consist of at most $p$ light rows, each with at most $H$
occurrences. Write $y$ for arbitrary values there. The other rows are
$X$. For $r$ marked positions outside $V$ with independent fresh copies,
$$
 \sum_{|I|=r}^{\rm ordered}\mathbb E\,
   \mathbf1\{\exists y,j:\Delta_I f_j(X;y)\ne0\}
                  \ \lesssim\ (\sqrt{sH})^r .                 \tag{3}
$$
To prove this,
retain just the $V$ leaves as the skeleton, with the $q$ payload tests.
The $q$-answer vector for **every** $y$ is a function of $y$ and
one vector $G(X)$ of endpoint bits. There are $O(q(1+pH))$ bits,
each a De Morgan formula obtained by fixing the chain input to zero
or one. Their total size is at most $2qs$ since each side subtree
belongs to one chain. Without any retained leaf use the test outputs
themselves.

At the $2^r$ corners let $n_z$ be the signed multiplicity of record
$G=z$. If any postprocessing has nonzero difference, some $n_z\ne0$.
For a uniform binary mask $w$, orthogonality gives
$$
 \mathbb E_w\left|\Delta_I (-1)^{w\cdot G}\right|^2
              =\sum_z n_z^2\ \ge\ \mathbf1\{\exists y,j:
                                      \Delta_I f_j\ne0\}.
$$
Each parity has an approximant given by a product of sign approximants
for the selected endpoints. Errors add up to at most $N^{-90p}$
by telescoping since the approximants lie in $[-1,1]$. The degree
is at most $k^{O(1)}\sqrt{sH}$ by Cauchy on the individual square
roots. Apply (1) to the parity, then average. This proves (3) even
when the successful $y$ depends on the entire difference cube.
If we **sum over $j$** outside the existential quantifier on $y$,
pay at most $2^r\,64\max(1,pH)$ more by the marked-slice property
at each corner. With $V$ empty use (2) directly for a sum of
squares. Difference magnitudes cost at most $2^r$ and nonzero integer
differences have square at least one.

### A transfer bound for heavy rows

Take a fixed domain of $D$ words with uniform balanced signs $g$.
A row with label $z_i\in\{\pm1\}$ has density $1+z_i g$ relative
to uniform. For a fixed event $E$ on at most $r$ rows, integer
$p\ge2$, $J=2^p-p-1$, $A=Jr$, fewer than $2^{D-R}$ balanced
tables violate
$$
 \max_z\Pr_z(E)
  \le [2\exp(A^2/(2D)+2RA/D)]^{1/p}\Pr(E)^{1-1/p}.             \tag{4}
$$
Here $\Pr$ refers to independent uniform rows. For a proof take any
family of balanced tables of full-cube density $\mu\ge2^{-R}$.
For independent members $g,h$, fixed signs $w_x$ and $b\ge0$,
$$
  \mathbb E\exp((b/D)\sum_x w_x g(x)h(x))
             \le\exp(b^2/(2D)+2Rb/D).
$$
Factor out $\cosh(b/D)^D$ and set $\rho=\tanh(b/D)$. What remains
is $\mu^{-2}$ times the inner product of the family indicator and
the $\rho$-noise average of its $w$-flip, with independent sign
noise of mean $\rho$ on each coordinate. Split the noise into two
steps of mean $\sqrt\rho$. Cauchy and
$\|T_{\sqrt\rho}f\|_2\le\|f\|_{1+\rho}$ for nonnegative $f$ bound
this by $\mu^{2/(1+\rho)-2}$. Indeed on one bit normalize to
$1\pm x$. For $q'=1+\rho$ the average of $(1\pm x)^{q'}$ is at
least $1+q'(q'-1)x^2/2$ by the even binomial coefficients, giving
at least $1+\rho x^2$ after raising to $2/q'$. Tensorize by the
one-bit estimate on slices and Minkowski moving the outer $L_2$
norm inside $L_{q'}$. Now use $\rho\le b/D$ and
$\ln\cosh y\le y^2/2$.

Choose a maximizing label separately per family member. Let $Z$ be
the average of their product densities. Expand $\mathbb E Z^p$ using
independent replicas. Singletons vanish by balance. The row factors
are nonnegative and their product is at most
$\exp(r\sum_{|I|\ge2}|D^{-1}\sum_x\prod_{i\in I}g_i(x)|)$.
Convexity bounds this by the average of the $J$ exponentials with
coefficient $A$ on individual absolute overlaps. Condition on all
but two replicas in each overlap and use the last estimate with both
signs. This gives the bracket of (4). Hölder on $E$ rules out a
family of violators of the stated size. Conditioning on the labels
before the replica calculation could destroy independence.

Use $D=N/2$ and the $p$ of Loop 1. Heavy rows have more than $H$
leaves. Use $r=\lfloor s/H\rfloor$, $R=\lfloor D/(Jr)\rfloor$.
Then $A^2\le D$ and $R\gg k^C s$ for every fixed $C$. We can use
(4) simultaneously on events described in $k^{O(1)}s$ bits with
any fixed powers needed below. There are at least $2^D/(D+1)$
balanced tables. The failure probability after the description
union is $o(1)$. At order $a$ for any $0\le F\le1$ with such
level events, integration gives
$$
       \mathbb E_z F\le 2^{(4ak+5)/p}\mathbb E F+N^{-3a}
                                                               \tag{5}
$$
for large $k$, by splitting at event mass $N^{-4a}$. Use order one
also at zero. The events will involve a single cell or its mixed
differences with all light base words fixed and some marked
alternatives averaged uniformly. The $q$ simplified formulas, marked
positions, constants and the threshold rank in a finite sum of
squares suffice. In particular no description of $g$ is included.

### Unequal singleton costs

Suppose $u$ distinct singleton replacements $Y_i$ are integrated
against $\prod_i g(Y_i)$, with the indicator of mutual distinctness
and avoidance of at most $p$ fixed words. Let $F(Y)$ be an order-$a$
difference of one cell with everything else fixed. Write $h_i\ge1$
for each singleton row's leaf count in the piece. Uniformly on a
high probability table event, with $E$ the indicated word exclusions,
$$
 \left|\mathbb E_Y \mathbf1_E F(Y)\prod_i g(Y_i)\right|
 \lesssim\ 2^{au/2}D^{-u/2}\prod_i\sqrt{h_i}\,
                  (\mathbb E_Y |F(Y)|^2)^{1/2}+N^{-10p}.       \tag{6}
$$
For $u=0$ use the direct bound.

Here is a proof to account for the different costs. For independent
table signs first give every word a uniform independent color in
$[u]$. Require color $i$ at slot $i$. Averaging these restricted
integrals and multiplying by $u^u$ enforces exactly the desired
distinctness. For fixed colors integrate in increasing order of
$h_i$. Given previous color signs, at step $i$ a contraction
$D^{-1}\sum_{x:\mathrm{color}(x)=i}g(x)B(x)$ is bounded by
$2^{a/2}k^{C}\sqrt{h_i/D}\,(\mathbb E_x B(x)^2)^{1/2}$ except with
probability at most $2\exp(-2^a k^{2C}h_i/2)$ by the independent-sign
exponential moment. $B$ includes the earlier contractions and the
fixed word exclusions. For a simultaneous bound, fix later arguments
arbitrarily. The order of the slots can be chosen before coloring
by permuting the row tuple. The original sliced test formulas on the first $i$
slots then have at most $q\sum_{j\le i}h_j\le qp h_i$ leaves total
after fixing the other rows. One description suffices for the
difference across the first $i$ rows, with the base words specified.
For other marked rows whose base and alternative both occur, one
must include **every** later corner. Encode up to $2^a$ such
descriptions, costing $2^a k^{O(1)}h_i$ bits. This is the reason
for $2^{a/2}$ in the contraction, paid once per singleton.
Taking $C$ large makes the failure probability even after all these
unions at most $\exp(-k^4)$. Earlier signs enter the evaluation of
the dictionary, with no conditioning on the particular slice chosen.
Iterating the pointwise inequalities inside squared norms yields the
product in (6). Conditioning on balance costs at most $D+1$.
By Markov, except on $o(1)$ of balanced tables the fraction of
failing colorings is at most $N^{-20p}$ for each order and singleton
count. Use $|F|\le2^a$ on those colorings. This proves (6),
including for choices of the other bases made using the table.

## Loop 3 · Repeated words as empirical alternatives

For each cell choose its own maximizing full label. Keep the heavy
rows distributed on those fibers. Give the light rows independent
densities $1+t z_i g$ for $-1\le t\le1$. Write $P_j(t)$ for the
cell probability. These are nonnegative polynomials. At zero,
(5) on the heavy rows with light words fixed, followed by disjointness,
gives $\sum_j P_j(0)\le 2^{O(\sqrt k)}$.

**Attack.** Bound the first derivative by estimating the signed
singleton average under the uniform heavy law. Its level events
could require the entire sign table. Applying (5) to it is invalid.
Instead use
$$
             P_j(1)\le P_j(1)+P_j(-1).
$$
Taylor through order $p-1$ at zero on both paths. Only **even**
orders survive in the finite sum. The two order-$p$ integral
remainders can be bounded separately with weight
$(1-|t|)^{p-1}/(p-1)!$. The labels need not maximize on the
negative path.

For derivative order $a$ sum over ordered distinct light positions.
Up to the product of their labels, each term is
$$
       \mathbb E_{X,Y}\ \prod_{i\in I}g(Y_i)\,\Delta_I f_j(X;Y), \tag{7}
$$
where $X$ has the current product law, $Y$ independent uniform
replacements. Balance kills every missing replacement. Group $Y$
by exact word equality. Write $u$ for singleton positions, $l$ for
pairs, and $b$ for positions in $e$ larger blocks. Thus
$a=u+2l+b$ and $e\le b/3$, with $e=0$ exactly when $b=0$.
Assign independent uniform words to blocks, retaining distinctness
by an indicator and paying $D^{-l-b+e}$. The pattern count is at
most $a^a$.

Apply (6) on the singleton words first. The other signs can now
be dropped along with remaining distinctness indicators. For low
orders transfer the resulting **nonnegative** singleton root mean
square on the heavy rows by (5) for each cell and fixed light base
and other words, scaling first by $2^{-a}$. At $u=0$ transfer the
absolute difference. These level events have the required short
descriptions since the singleton norm is on uniform words without
signs. We now have common bases for all cells at low orders. In
the remainder work per cell with its actual law. Errors from (5)
and (6) summed here are negligible. Even $4s^{a+1}$ tuple-cell
choices times $2^{O(ap)}N^{-3a}$ for (5) tend to zero at every
positive even order, since $\prod\sqrt{h_i/D}\le1$.

Expand the differences on large blocks, keeping singleton and
pair differences, using the triangle inequality inside the singleton
norm. Fix their positions and base or replacement values, paying at
most $2^b s^b$ besides the block probability. In each pair call one
position the anchor, the other the copy. Expand just the anchor
differences in the same way. When the anchor is replaced, integrate
the new uniform word as its base $X_j$ at cost
$(1-|t|)^{-1}$ and discard its unused old base. Its copy alternative
is then $X_j$. When it stays at base, the copy uses a fresh uniform
word. The remaining difference is on the singletons and copies.
After this change the tuple of **anchor indices** enters only through
the alternative words and exclusions. Relax the exclusions by
positivity. For fixed copies and singletons each replaced-anchor sum
is integration against
$$
                 M=\sum_{\text{light rows }i}\delta_{X_i},
$$
and each other anchor costs at most $s$ times uniform measure.
Keep the original independent bases on the light rows outside the
fixed large blocks, omitting those blocks from $M$. Reusing a base
in the integrand and in $M$ is allowed by the next argument.

### Simultaneous domination by a mean and an exception

Fix the table and the product laws. For each deterministic function
$0\le B\le1$ on a word, writing $U$ for uniform measure,
$\mathbb E\exp(MB)\le\exp(2(e_{\rm nat}-1)s\,UB)$ by convexity,
independence and the density upper bound two, with $e_{\rm nat}$
the base of natural logs. Therefore, with failure at most $e^{-\tau}$,
$$
              MB\le 4s\,UB+\tau\|B\|_\infty                 \tag{8}
$$
by applying the estimate after division by the maximum. Zero functions
are trivial. Take $\tau=k^{C'}H$ for a sufficiently large fixed $C'$.

For fixed other alternative values the integrand needed here is the
singleton root mean square, allowing a supremum over any subset of
earlier exceptional copy alternatives **inside the square average**.
All such one-word functions have descriptions in $k^{O(1)}H$ bits.
Keep the entire set of at most $p$ singleton and copy rows in the
simplified $q$ tests, with at most $qpH$ leaves, and specify all
base words on them, marked slots, earlier choices and operations.
All unmarked values are already absorbed by simplification. The
description thus covers every corner at once. A union bound gives
failure at most $\exp(-k^4 H)$ even for the data-selected sections.
For clarity this probability bound is per fixed product law and
restricted tree, uniform in both. It is integrated in the base
expectation, without a union over laws or over trees.
The crude $s^l 2^a$ bound on bad bases is negligible even after
all outer sums.

Apply (8) successively **pointwise**. A mean slot uses $4s\,U$.
For an exceptional slot move its supremum through the singleton
norm for an upper bound. Apply the next inequality for every fixed
value of earlier mean alternatives before their integration. Thus
there are $m'$ regular and $c=l-m'$ exceptional slots, with factor
$\lesssim s^{m'} H^c$. The latter also have at most $s^c$ choices of
copy indices. Their alternatives are now free variables in a supremum.
The corresponding copy bases can be fixed and their differences
expanded, with cost at most $2^c$. This leaves a supremum over values
of those $c$ rows. There is no dependence left on which indices
were sampled as anchors. In particular the remaining free copy sum
has one fixed formula after conditioning on the exceptional and
large-block positions. The argument does not require independence
between empirical integrations.

## Loop 4 · Counting all multiplicities and returning to the game

Use $m'$ only for the number of regular pairs. Write $J_0$ for
the singleton tuple and $I_0$ for the regular copy tuple. What
remains after Loop 3, besides the displayed charges, is bounded by
a sum over cells, tuples and bases of
$$
  \left(\prod_{i\in J_0}\sqrt{h_i}\right)
  \left(\mathbb E_{Y_{J_0}}\sup_y
      |\Delta_{J_0,I_0} f_j(X;y)|^2\right)^{1/2}.              \tag{9}
$$
Here $y$ varies the exceptional positions, the regular alternatives
are uniform, and the factors $2^{au/2}D^{-u/2}$ have already
been set aside. In the remainder take one cell. Apply Cauchy to
(9), inserting in the first factor the indicator that the second
is nonzero. Put $W=\sqrt{sH}$.

* In the first **squared** factor, sum singleton tuple weights at
  cost at most $s^u$ since $\sum h_i\le s$. A hit implies some
  nonzero regular difference with the singleton and exceptional
  rows set arbitrarily, by expanding the singleton differences.
  For fixed singleton positions use (3) on the regular copies with
  those rows and the exceptional positions as $V$. This costs
  $\lesssim W^{m'}$. At low orders with $u+c>0$ multiply by $H$
  up to suppressed factors for the cell count at the corners.
* In the second squared factor, with $c>0$ use (3) on **all**
  $u+m'$ difference positions with just the exceptional rows free.
  The cost is $\lesssim W^{u+m'}$, with an additional $H$ at low
  orders for the cells. With $c=0$ the sharper (2) gives
  $\lesssim s^{(u+m')/2}$ even summed over cells. In the remainder
  the weaker $W^{u+m'}$ always suffices.
* At low orders with $u=c=0$, sum absolute integer differences
  directly by (2). The cost is $\lesssim s^{m'/2}\le W^{m'}$.
  This includes order zero of the remaining differences after all
  larger blocks were fixed.

For the remainder each uniform alternative used in (1)–(3) costs
at most $(1-|t|)^{-1}$ to replace its law by an independent current
copy. Including anchor changes and the two square roots the loss
is at most $(1-|t|)^{-l-m'-u/2}\le(1-|t|)^{-p}$. Equality of
the exponents is possible for pure pairs. Integrate up to
$1-|t|=N^{-4}$ at cost at most $4\ln N$ against the Taylor weight.
On the last interval use the original bound $4s^{p+1}2^p$
for the derivative sum before any change of measure. Its integral
is at most this times $N^{-4p}$.

### Exponent audit

Write $v=\log_N s,\ \gamma=\log_N H$. Suppress $k^{O(a)}$,
the explicit $2^{au/2}$, and, at low orders only, the multiplier
in (5). Every branch pays $b(v-1)+e$ for large blocks. Define
$$
  x=(3v+\gamma)/4-1/2,\qquad y=2x,\qquad z=v+\gamma-1.
$$
The additional exponents including all tuple counts are

| case | exponent besides large blocks |
|---|---|
| even $a<p$, $u=c=0$ | $m'y$ |
| even $a<p$, $c=0,\ u>0$ | $u(3v-2)/4 + m'(6v+\gamma-4)/4+\gamma/2$ |
| even $a<p$, $c>0$ | $ux+m'y+cz+\gamma$ |
| remainder $a=p$ | $ux+m'y+cz+v$ |

For example a regular pair costs $sW/D$ using both existential
estimates, while a pair paid as an exception costs $sH/D$.
A singleton costs $s^{1/2} W^{1/2}/\sqrt D$ in the weaker estimate.
The stronger second factor at $c=0$ is essential. Constants from
$D=N/2$ fit the suppressed factors.

At $(v,\gamma)=(3/5,1/5)$, $x=y=0$, $z=-1/5$, and a large block
of size at least three saves at least $1/5$. A single exception
therefore pays for both cell losses. In the second row the exponent
is $(2-u-m')/20$. If $u=1$, evenness requires a large block.
Otherwise $u\ge2$. The unpaired first derivative would cost $1/20$.
All low-order totals are nonpositive, and the remainder costs at
most $3/5$. Reducing $v$ by $32p/k$ saves at least $16ap$ binary
log units since the coefficient of $v$ is at least $a/2$ on every
row. The factor $2^{au/2}$ uses at most $ap/2$ and (5) at most
$5ap$ for large $k$. All $k^{O(a)}$ costs together are $2^{o(ap)}$.
At $a=p$, $16p^2$ easily covers $3k/5$ as well. This proves
$$
           K=\sum_j\max_z\Pr_z(f_j=1)\le2^{O(\sqrt k)}.         \tag{10}
$$
The LP constraints $2v-\gamma\le1$ (transfer budget) and
$3v+\gamma\le2$ (regular terms in this estimate) with prices
$1/5,1/5$ give $v\le3/5$. Equality is feasible also for
$v+\gamma\le1$. This ceiling is for the estimates. With no
existential penalty the single-pair cost would be $s^{3/2}/D$.
In particular this argument does not exclude a two-thirds gain.

### Conversion

For unrestricted random $g$, both fibers have at least $D/2$ words
with high probability by variance. Choose $D/2$ uniformly from each.
Conditional on their union the restricted signs are uniform balanced
by symmetry. Hence with high probability some one domain works for
all the estimates. Unobserved rows integrate to one, so there is no
union over $m$.

We use this tree cut here and below. With total leaf weight $T$ and
budget $s$ at least each weight, take one piece if $T\le s$.
Otherwise the nodes of subtree weight $>s$ form a tree with fewer
than $T/s$ terminals and fewer forks. Isolate forks and terminals,
detaching each light child of a terminal whole. On each maximal unary
chain group nodes with their light side subtrees greedily up to
budget. There are at most twice as many chains as terminals. Side
weight $w$ uses at most $1+2w/s$ groups by consecutive-pair sums.
This gives at most $12T/s$ connected pieces, each with at most two
downward holes, including all zero-weight fringes.

Charge just the address leaves. At fixed $X$ tie the requested bit
across pieces and split the other payload copies by piece. Monotonicity
sandwiches the result between the two coherent extremes of those
other bits. Both equal the requested bit. At a deepest piece whose
output sets for the two bit values are disjoint, child pieces admit
common outputs feasible together by independence given that bit.
Filling with those outputs yields a projection. Under a uniform name
followed by independent rows on its fibers each clipping hits with
probability at most $2^{-m}K$ by (10). For $m\ge k/4$ this excludes
the whole-tree case and gives $T\ge 2^m s/(48K)$ by four fillings.
For $m<k/4$ set the payload to select the first label bit and fix the
other rows. There are at most $2^{O(w\log k)}$ simplified signed trees
of $w$ leaves on $k$ bits, so $T=\Omega(N/\log k)$ with high
probability on the original table. This proves A. Binary depth is
at least log leaf count.

For the grouped variant let $\pi_i(z)=\bigwedge_{j=1}^t z_{ji}$,
$f(P,z)=P_{\pi(z)}$, and allow rejection on equal names $\pi$.
A mux gives $L(f)=O(t2^m)$, and setting other banks to ones forces
at least $2^m/4$ occurrences in each bank by the endpoint count.
Fix rows outside a bank on both sides to a common word labeled one.
Only raw leaves of that bank can survive. Summing the disjoint charges
gives $T\ge\Omega(L(f))2^{3k/5-O(\sqrt k)}$. The outer-size factor
is for this family. A protocol with signed, unrelated scalar outputs
does not supply the positive payload copies used above.

## Loop 5 · Erase any small collection of pieces

Return to arbitrary binary gates. The explicit function has two
$N$-bit input tables $g,P$ and $k^2$ independent blocks of
$w=\lfloor N/k^2\rfloor$ bits each. Arrange their parities as
$k$ words $X$ of $k$ bits, and output $P_c$ for $c=g^k(X)$.
It is computed uniformly by parities and two lookups on
$n=2N+k^2w=\Theta(N)$ inputs. Write $L,T_0,T_P$ for total,
parity-input and payload leaves. Fix a good balanced input table
on all $N$ words as below. In each parity keep one input and fix
the rest to zero, minimizing surviving address occurrences
$T\le T_0/w$ by averaging. Constants can stay in the tree.

### Common template estimate

Use (4) with
$$
 p_0=32,\ J_0=2^{32}-33,\quad D=N,\ r=k,\quad
 R_0=\lfloor N/(64J_0)\rfloor,\quad S=\lfloor R_0/128\rfloor,
 \quad\lambda=\lceil\log(2k^2+16)\rceil .
$$
Here $R_0$ concerns the table signs. The bracket in (4) is at most
$2\exp(1/2+k/32)\le4N^{1/16}$. For an address tree with $t$ address
leaves, a pattern on $q$ fixed payload tests is specified by its
contracted skeleton with fewer than $2t$ nodes, $\lambda$ bits of
syntax and $2q$ endpoint bits per node, plus length and desired
pattern. For $t=0$ use the output column. For $q=2$ or $k$ and
$(\lambda+q)t\le S$, all events together have fewer than $2^{64S}$
descriptions for large $k$, including constant cases. The probability
of any failure is at most $(N+1)2^{64S-R_0}=o(1)$. Thus we may
choose the live restriction, all payload tests, masks and groupings
after the table. For disjoint events of that form, at most $N$
of them, Hölder gives
$$
       \sum_j\max_z\Pr_z(E_j)
              \le (4N^{1/16}N)^{1/32}\le N^{1/16}.             \tag{11}
$$
The same estimate multiplied by $V^{31/32}$ holds for functions
$D_j(X)$ which are averages of such indicators and satisfy
$\sum_j\mathbb E_X D_j(X)\le V$ under **uniform** rows. Move each
maximum inside its seed average for an upper bound, use (4) and
concavity there, then Hölder across indices. The seeds may have
different laws. They are independent of the matrix being tested.

### A structural consequence without certificates

Fix $h$ as in B1. Cut with unit address weights and budget
$$
        s_h=\lfloor S/(h(\lambda+k))\rfloor,\qquad
        Q\le\max(1,12T/s_h).
$$
For **any** set $U$ of at most $h$ pieces, form the statistic
$\Phi_{\bar U}(P)$ of the outputs of every piece outside $U$, at
**all** matrices and **all** hole fillings. Then for every nonempty
fiber $F$ of this statistic,
$$
                   \log |F|\le (k+1)2^{16h}N^{1/16}.                \tag{12}
$$
This is unconditional on the tree. It remains true if an initial
simultaneous statistic was frozen and the tree is correct only on
its fiber, taking $F$ inside that fiber.

Indeed on $F$ and at fixed $X$, each outside piece acts as a fixed
Boolean gate of its child outputs. Suppress the parts without any
marked piece, using their constant values, and compress through
unmarked unary chains. With $j=|U|>0$ the retained tree has $j$
marked nodes and at most $j-1$ unmarked forks. There are fewer than
$2j$ chain maps including the top one, at most $2j$ constant hole
inputs to marked nodes, and at most $j-1$ arbitrary binary gates
to specify. Its wiring and occupied slots follow from the cut and
$U$. Two bits per unary map, one per constant and four per fork fit
in $16h$ bits. The choices can depend on $X$. Try all of them as
**constant** fillings and gates, obtaining at most $2^{16h}$ trees,
each with at most $h s_h$ address leaves. Each $X$ has one such
tree correct for **all** $P\in F$. For $j=0$ the root is fixed at
every $X$, so $|F|=1$ by surjectivity.

To bound the entropy on $F$, consider its coordinate columns.
Even for distinct columns a small number of separating tests may be unavailable. Choosing
$k$ points of $F$ need not work, as on a Hamming ball of radius one.
Use the following shattering argument instead. If $F$ shatters a set
of $d$ coordinates, choose $k$ points of $F$ assigning those coordinates
distinct binary codes. For a fixed tree its answer patterns give
disjoint events for the $d$ labels. At each of those labels
one of the trees must hit. Summing (11) gives $d\le 2^{16h}N^{1/16}$.

Here shattering means that every bit pattern on the specified
coordinates occurs. The number of sets shattered is at least $|F|$.
Induct on the dimension by splitting at the last bit. The union of
the two projected families contributes shattered sets without the
last coordinate, and their intersection contributes sets to which
it can be appended. Their sizes sum to $|F|$, with the empty
dimension immediate. Thus for maximum shattered size $d\ge1$,
$|F|\le\sum_{i\le d}\binom Ni\le(N+1)^d$ by encoding a sorted
padded list. This proves (12). The distinction between shattering
and counting distinct columns also applies to address-dependent
frozen masks.

**Extraction.** Associate to each payload bit the set of pieces
containing at least one occurrence of it. At most $(2Q)^h$ different sets of size at most $h$
are possible, by padding ordered lists. If every bit belongs to at
most $h$ pieces, take the largest group with common set $U$, and
vary just those bits. All outside pieces now have fixed outputs
for each matrix and filling. In fact this works unchanged for a
residual tree obtained by freezing a statistic of log range at most
$N^{1/4}$ on a largest fiber. In that case first take the largest
fiber and then fix all nongroup coordinates to maximize the section.
The section has log size at least the group size minus $N^{1/4}$
by averaging. More generally, on the unrestricted tree one may
test each candidate group by fixing nongroup coordinates and
bounding the actual log range of $\Phi_{\bar U}$ as its bits vary.
A range of at most $N^{1/4}$ bits gives the same conclusion even
with unbounded syntactic crossings.

Consequently
$$
          N/(2Q)^h\le N^{1/4}+(k+1)2^{16h}N^{1/16}.             \tag{13}
$$
The right side is less than $N^{1/2}$ for large $k$ in the stated
range. Thus $2Q\ge N^{1/(2h)}$, which excludes one piece and
gives the leakage version of B1 since $w=\Theta(N/k^2)$ and $s_h=\Theta(N/(hk))$.
Even a fixed positive fraction of the indices suffices by the same
inequality with that fraction on the left. At the largest allowed
$h$ the factor $N^{1/(2h)}$ is at least $k^{64}$. The result
includes two occurrences on opposite sides of a cut for every
payload variable, hence allows an edge carrying all $N$ crossings.
For example two arbitrary pieces can each use the parity of the
entire payload. An argument requiring a projection in one of them
can fail even for outputs $H$ and $P_c\oplus H$. Their joint
computation is what (12) charges.

### A stronger exponent when the group is free

With no initial leakage take the finer budget
$$
     S'=\lfloor N/(1024 k^2)\rfloor,\qquad
     s'_h=\lfloor S'/(h(\lambda+k))\rfloor .
$$
Use the connected cut anew and relabel its piece count $Q'$.
We can now predict the **actual label** as a $k$-bit output column.
For completeness use the following fixed predictor argument from
53F. Given a fixed map $A(X)$ to labels, set
$Y(g)=N\Pr_X[A(X)=g^k(X)]$ on uniform words. For an unrestricted
random table and integer $r$,
$$
             \mathbb E_g Y^r\le\exp((kr)^2/(2N)).
$$
Condition on $r$ independent matrices. Inconsistent prescriptions
give zero. Otherwise the normalized probability is two to the number
of repeated occurrences beyond first occurrences. Expose the $kr$
words in order, ignoring consistency for an upper bound. The next
repeat probability after $i$ words is at most $i/N$. Multiply the
conditional bounds $1+i/N$ to obtain the claim.

Take $r=\lfloor N/(4k^2)\rfloor$. The tail above two is at most
$2^{-r}\exp(r/8)\le 2^{-r/2}$. All contracted $k$-output predictors
from at most $h s'_h$ address leaves fit in $64S'$ bits by the
same syntax count as (11). Thus even on conditioning on balance,
the failure probability is at most $(N+1)2^{64S'-r/2}=o(1)$.
Intersect with the previous table event. On a balanced table
$Y=\sum_c\Pr_{X\mid c}[A(X)=c]$.

Take the largest group of coordinates with a common set of at most
$h$ pieces. Fix all other payloads and fill the group on the $k$
tests by the actual coordinate names. In the menu of at most
$2^{16h}$ trees, for every matrix with label in the group one tree
has the correct output column. Each tree is a fixed predictor of
the counted form, even if its template was chosen after $g$.
Consequently
$$
                N/(2Q')^h\le 2^{16h+1}.
$$
This excludes one piece and yields $Q'=\Omega(N^{1/h})$
with an absolute constant. Multiplying by $w s'_h/12$ gives
$\Omega(N^{2+1/h}/(hk^5))$, as asserted. The syntactic read bound
ensures the required group condition for **both** cuts. For $h=1$
this recovers a near-cubic rate. For two occurrences it gives
$\Omega(N^{5/2}/k^5)$ with no ban on variables crossing an edge.
The fixed-predictor moment prices a smaller cut. Keeping the
larger cut in (13) and simply declaring all predictors cheap
would exceed the moment budget.

### Automatically choosing subtrees

Here are two precise ways of making the structural tests without a
supplied mask list. First, for (13), enumerate candidate $U$ and
form the outside statistic above. Equivalently take its largest
fiber by enumeration. This detects arbitrary correlations, with
no efficient algorithm claim. Bounded payload read gives the group
test for free without such enumeration.

Second, for a chosen price $B$, compute at every subtree $v$ the
log range $\rho_v$ of the simultaneous output vector
$(C_v(X,P))_X$ as $P$ varies, and its payload occurrence count $t_v$.
Traverse from the root, taking the first nodes with $t_v>0$ and
$t_v\ge B\rho_v$ and skipping their descendants. The comparison
can also use integer upper bounds on $\rho_v$. This gives an
antichain with joint statistic of log range at most
$\sum_v\rho_v\le T_P/B$. One can additionally try all antichains
and compare their **joint** log ranges to their total cost divided
by $B$, thereby covering constant-rank families with individually
cheap copies. Never charge nested leaves twice. Freeze a largest
fiber $F$ and set $R=N-\log|F|\le T_P/B$. In the selected subtrees
replace only payload occurrences by those of one common representative
of $F$. Keep every address leaf in place. The residual tree is correct
on $F$ simultaneously at every matrix. Different fibers for different
queries would invalidate the proof. A single subtree querying each
payload coordinate at different matrices can have $\rho_v=N$.

This gives a further automatic class for B1. Use the traversal at
$B=N^2$ and test the residual occurrence sets. Below
$L<N^{2+1/4}$ the log range fits $N^{1/4}$. For this variant cap
the leakage version of B1 by $N^{2+1/4}$. At $B=\Theta(N)$ the same
traversal can leave too much leakage for (13). Loop 6 uses that
price with a different residual condition.

## Loop 6 · Two evaluations with an average influence budget

Use the same freezing rule, or any disjoint simultaneous statistic
of price $B$ as above, then cut with budget $S$ charging $\lambda+2$
per address leaf only. Thus
$$
           Q\le\max(1,12(\lambda+2)T/S).
$$
For each piece and each constant hole filling let $f_X(P)$ be
its clipping. Require a certificate of at most $d$ payload bits at
each $P\in F$ for every $X$, where a certificate fixes actual
values and forces the answer against all cube completions. In
addition suppose for each clipping
$$
 \mathbb E_{X\ {\rm uniform}} \mathcal I(f_X)\le N^{1/2},\qquad
 \mathcal I(f)=\sum_i\Pr_{P\ {\rm uniform}}
                   [f(P)\ne f(P^{\oplus i})].                 \tag{14}
$$
All clipping hypotheses concern this cut. They need not hold
after further partitioning.

**Attack.** With two equal guards on $F$, let a clipping return
their common bit there, and parity on the other settings. Its
certificates on $F$ cost two but every tail bit has influence
$1/2$. The obstruction persists with a linear number of tail bits.
With just $\lfloor\sqrt N\rfloor$ parity bits the same example
passes (14) for large $N$ and still has unbounded off-fiber
certificate cost. The condition can also tolerate a full parity on
a fraction $O(N^{-1/2})$ of matrices if the remaining budget permits.
No switch from conditional to uniform matrices is implicit.

Call a clipping bad on $A$ if two opposite short certificates at
fiber points have all their conflicts inside $A$. A conflict is a
position prescribed differently. If the clipping is good, deleting
$A$ from any such certificate preserves forcing **on $F$**, since
any opposite fiber point has a short conflicting certificate.

Draw uniform $P$ and resample just $A$ independently, testing outputs
zero then one. Let $D_A(X)$ be its probability. A bad clipping has
$D_A(X)\ge2^{-2d}$ by satisfying both prescriptions, which agree
where both are specified outside $A$. For each $X$,
$$
       D_A(X)\le \tfrac14\sum_{i\in A}\operatorname{Inf}_i(f_X).
                                                               \tag{15}
$$
Indeed, replace the bits one by one. Every intermediate point is
uniform. Each step changes the answer with probability half the
corresponding influence, and the two ordered directions between
endpoints are equally likely. Thus for any disjoint family of
nonempty sets, (11) and (14) imply
$$
       \sum_A\max_c\mathbb E_{X\mid c} D_A(X)
         \le N^{1/16}(N^{1/2}/4)^{31/32}\le N^{9/16}.          \tag{16}
$$
The notation $X\mid c$ means independent rows uniform on their
prescribed fibers. The price of **two** evaluations is already
in the cut. The key slack is that the packing argument can spend
a power of $N$ on false positives. It does not need $O(d)$ total
in (15).

### Greedy repairs and a structural certificate bound

Assume $L\le N^{2+1/32}$. Then $Q\le N^{1/32} k^{O(1)}$.
Call a nonempty set dangerous if for **some** label the chance
that any clipping is bad is at least $1/2$ on that label.
There are at most
$$
                 M=4Q\,2^{2d+1}N^{9/16}
$$
pairwise disjoint dangerous sets by a union bound over clippings
and (16), allowing different witnessing labels. Put $a=Qd$ and
$b=\lfloor N^{1/16}\rfloor$. Greedily take a maximal disjoint
family of dangerous sets of size at most $1+ba$. Reveal their
union first. Its size is at most
$M(1+ba)\le k^{O(1)}N^{30/32}=o(N)$ even at $d=k/8$.

For each remaining $c$ and $P\in F$ construct $b$ repairs in turn.
Forbid $c$ and the still unrevealed positions used in earlier
repairs. This set is disjoint from the initial union, has size
at most $1+ba$ and therefore is not dangerous. Select a matrix
with label $c$ where every clipping is good. At actual evaluations
take the certificates, delete the forbidden set, and condition
on initially revealed positions. By induction from the bottom,
the remaining at most $a$ positions force the root value $P_c$
on $F$ given the reveals. The repairs are disjoint and avoid $c$.
Empty repairs may repeat. All choices precede the random priorities.

Order the remaining positions by independent uniform priorities.
For $\eta=\min(1/2,k/(64a))$ and each **exact** priority
$x\ge1-\eta$ of $c$, each repair precedes $c$ with probability
at least $(1-\eta)^a\ge2^{-2\eta a}\ge N^{-1/32}$ by concavity
of $\log(1-y)$ on $[0,1/2]$. These events are independent conditional
on $x$, so the probability some repair works there is at least
$1-(1-N^{-1/32})^b\ge1/2$. For example three disjoint pair repairs
give unconditional probability $\int_0^1[1-(1-x^2)^3]\,dx=19/35$,
where an independence assumption would give $19/27$.

For uniform $P\in F$ at each fixed order, the entropy chain rule
bounds the expected number of positions forced by their prefix by
$R$. At such a prefix the conditional entropy is zero and elsewhere
at most one. Success forces the bit regardless of how its witness
depending on $P$ was chosen. Consequently
$$
      R\ge (N-o(N))\eta/2
       =\Omega\left(N\min\{1,kN/(d(\lambda+2)T)\}\right).       \tag{17}
$$
Use $S=\Theta(N)$ and $d\le k/8$, taking the minimum as one
at zero address cost. In the saturated branch $L\ge T_P=\Omega(BN)$.
Otherwise $T_P\ge BR$ and $T\le T_0/w$ imply
$T_PT_0=\Omega(BN^3/(kd\log k))$. Taking the square root and
including the original cap proves B2. For $B=Nk^\alpha,d=k^\beta$,
ignoring powers of $\log k$, the product branch for $L/N^2$ has
power $(\alpha-1-\beta)/2$. In the LP $z\le x,\ z+x\le\alpha-1-\beta$
the two prices are $1/2$ with equality at $x=z$. A test cost
$\Theta(k)$ changes the second right side to $\alpha-2-\beta$.

Here is an automatic version with no masks or certificates supplied.
Run the antichain traversal of Loop 5 at price $B$, then the cut
of this loop. For each clipping at fixed matrix compute the real
multilinear polynomial in $P$ bottom up, interpolating each binary
gate and reducing $P_i^2=P_i$. Suppose these polynomials have degree
at most $r\ge1$ for all matrices and fillings. This semantic
condition allows cancellations and unrestricted overlap. One
sufficient syntax test uses zero at constants, one at payload
leaves, the corresponding child degree at unary gates and the sum
at genuine binary gates after constant propagation.

For a Boolean function of real degree $r$, every inclusion-minimal
block whose simultaneous flip changes the value at a point has
size at most $r$. Restricting to that block leaves one exceptional
corner and hence a nonzero top coefficient. A disjoint family of
$b'$ changing blocks has $b'\le 2r^2$. Substitute one switch per
block and independently turn them on with probability $t$. The
mean (or its complement) is a polynomial $P(t)$ in $[0,1]$ of
degree at most $r$, with $P(0)=0,P'(0)=b'$. To see the endpoint
bound directly, interpolate $2P((1-x)/2)-1$ at
$x_i=\cos(i\pi/r)$ for $0\le i\le r$. The Lagrange basis derivatives
at one have signs $(-1)^i$ by their product formulas, including
the positive first one. Their absolute sum equals $T_r'(1)=r^2$.
In fact $b'\le r^2$ suffices here. A maximal disjoint family of
minimal blocks therefore has union of size at most $2r^3$ and
this union certifies, since any opposite completion would supply
another disjoint minimal block. This also bounds sensitivity
everywhere. Taking $d=2r^3\le k/8$ verifies both conditions.
At $B=\Theta(N)$ the resulting bound beats $n^2/\log n$ for
$r^3\log k=o(k)$. The fanout result in Loop 5 permits high residual
degree and does not use this test.

### Limits and next attacks

The two structural tests can both fail on a general tree. For
example adding canceling copies of address-controlled dense parities
can spread every coordinate across many pieces. A high-degree
subtree that varies over a large joint range may also be too cheap
to freeze. These examples warn against inferring either test from
total size alone. For (12) it would help to combine leakage for
several different erased groups without paying the full deficiency
again for every group. For (14) a stronger extension would need to
control the guard construction with arbitrary off-fiber values. For
A the quantitative obstacle in this proof is the factor $\sqrt H$
in (3) together with the heavy-row transfer budget.


## Reproduction and scope of the checks

Discovery used the five requested `gauge hunt` calls, `recall ask` for
the 55F ledger, `join show 50F.repeat`, the two-marginal XOR control
in `margins` and exact duals from `peak.py`. The standalone replay
uses only the Python standard library and integer or rational arithmetic.
The first six panels retain the 55F regression calculations. The
remaining panels separately check projection failures, Chebyshev
normalization, the endpoint parity identity, the sign coloring and
the two empirical charges. Over all 256 four-corner assignments of
two-bit records there are eight witnesses missed by both individual
bits but detected by a joint parity.

At terminal order 32 the replay checks 425 regular, 3,095 mixed
and 9,649 exceptional lower-order cases separately, then 4,488
remainder cases, including all splits of the pair count. It checks
3,976 additional cases at terminal order 31. It also tests both
branches of the earlier centered-pool estimate independently,
adaptive labels and the exact danger threshold. The two-test
enumeration covers 32,408 opposite-certificate and forbidden-set
instances, and greedy maximality is checked on all 32,768 families
of nonempty subsets of four positions with size cutoff two.
The erasure checks include every nonempty fiber in three dimensions
and the ball on eight coordinates. The named prediction test
independently counts consistent and inconsistent prescriptions
through the third moment and checks the smaller cut at $k=8192$.
For each named comparison one
alternative measurement is injected. The independent oracle requires
the full ordered check and edit traces, including a unique failure
at the expected position. Finite checks exercise the proof mechanisms.
They cannot establish the asymptotic claims.

```text
taskset -c 6 python3 probe_seam56f.py
taskset -c 6 python3 -O probe_seam56f.py

trees (256, '7/4', 1792)
tables (('1', '10/3', '128/9', '2176/27'), ('14795/14739', '2861/2805'), [509, 888])
repeats ('-3/64', (7496, 967), ('-117/2000', '-57/1000'))
detector ((0, 6342, 3264, 512), 6856, '1693/3')
repairs (4, (1008, 4032), '19/35')
budgets ([(8167, 8475, 8148, 336, 346, 2915, 3773), (8167, 8475, 8148, 347, 357, 2926, 3795)], 48)
lifting ((17, 3, 0, 145), (256, 256, 228, 8, 768), -55)
domination ((204, 48, 4), (12, 40, 12, 0), [32, 24, 24, 15])
scaling (((425, 0, 15), (3095, 0, 1), (9649, 0, 120), (4488, 12, 17)), (568000, 200000, 631000))
surface ((1792, 884, 32408, 32408), (32768, 2048, 31392), (336, 6995, 7852))
structure (29, 4, (2048, 2048, 2048, 2048), (80, 72))
erasure ((255, 255, 255, 127, 255), (3976, '3/5'))
named (('1', '37/32', '47/32'), (2, 130, 3206), (8157, 8141))
209 predicates 209 mutants 210 complete traces 8 negative controls
```

Both runs exited zero with empty stderr and byte-identical **875-byte**
stdout. Its SHA-256 is
`ead73123adb56428b45f2aaa7328c71c8712414e9b398d2bfa30f7bcbbd094c0`.
