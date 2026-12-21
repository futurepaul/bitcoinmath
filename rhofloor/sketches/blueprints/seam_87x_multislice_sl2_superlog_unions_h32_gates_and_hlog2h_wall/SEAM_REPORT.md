# Seam 87X · Translated graphs and mixed restrictions

Logs are binary except ln. Sampling defaults to uniform. The group
family is explicit. The single Latin construction uses exponential
search. The union result holds for typical members.

## 1. One public query, any one pair reloaded per term

A three-party number-on-forehead (NOF) speaker sees one of $xy,xz,yz$
(here denoting pairs). Rank over a field counts summands
$a(x,y)b(x,z)c(y,z)$. Exact rank gives the indicator, support rank
requires only that the sum be nonzero precisely on the specified set.

On $G=\mathrm{SL}_2(\mathbb F_q)$ take the family
$$
                  H_s(x,y,z)={\bf1}_{xyz=s}.
$$
Here juxtaposition in a group equation denotes ordered multiplication.
Each slice is Latin, meaning that any pair has exactly one completion.
Let $N=|G|=q(q^2-1)$, since the first column is nonzero and determinant
one is one independent affine condition on the second. Opposite unit triangular matrices
with off-diagonal one do not commute.

Allow a public index $s$ and **independent reloading**. Each summand
keeps its three pair tables but may replace any one of them by an
arbitrary function of its pair and $s$. The choice may vary by query and term.

For any $1\le m\le q-1$ there are $m^3$ explicit queries requiring
at least $m/3$ summands for support over **any** field. Take
$$
 X_u=\begin{pmatrix}1&u\\0&1\end{pmatrix},\quad
 Y_v=\begin{pmatrix}v&0\\0&v^{-1}\end{pmatrix},\quad
 Z_w=\begin{pmatrix}1&0\\w&1\end{pmatrix}
$$
on arbitrary $m$ values of each parameter, with $v\ne0$. Query all
products. The bottom right entry recovers $v$, and the top right
and bottom left recover $u,w$ by multiplication by $v$. On this box
the answers are distinct point masses even with arbitrary nonzero
amplitudes. Their span has dimension $m^3$. For one summand with
one specified reload position the span has dimension at most $m^2$
by expanding the new table in pair indicators. Sum over the three
positions and all summands. The same argument permits an arbitrary
fixed function of all three inputs multiplying each reloaded table,
separately for each position.

This gives $\Omega(N^{1/3})$ for the full orbit and already
$\Omega(\log^2 N)$ on $O(\log^6 N)$ queries. With at most $b$ false positives
per answer and no misses the bound becomes $m/(3(b+1))$ since the
basis supports must cover all points. For exact support, if all
positions are fixed to the same pair, use a line varying the missing
coordinate to get $N$ for the full family, attained by indexing
terms by that coordinate and reloading its required pair test.

**Exact scope of the box argument.** On a box of sizes $a,b,c$ the
ratio of the dimension of the exact answers to the maximum pair area
is at most $\min(abc,D)/(abc)^{2/3}\le D^{1/3}$ for $D$ queries. This
is attained for $D=m^3$ above. Even on an arbitrary set of test
points of size $M$ some pair projection has size at least $M^{2/3}$.
Indeed for projection indicators $A,B,C$ bound
$\sum A_{xy}\sum_z B_{xz}C_{yz}$ by first bounding the inner sum by
the product of the two row norms and then applying Cauchy to the
outer sum. This gives the square root of the product of projection
sizes. Hence the same ceiling holds charging full pair dimensions.
Conversely if two reloads are allowed, one single-slice decomposition
works throughout by replacing $z$ by $zs^{-1}$ in both incident
tables. Restricting to $s=1$ proves equality of these costs.

**Single-slice tradeoff.** In fact for any Latin support decomposition,
if $B_i,C_i$ are ordinary ranks of its $xz,yz$ tables, then
$$
                \sum_i\min(B_i,C_i)\ge (1-e^{-1})N/\lceil\sqrt N\rceil
$$
and likewise at either other input. Split the cheaper incident table
by a column basis. Absorb its one-variable factors into the remaining
tables, leaving terms $a'(x,y)b'(x,z)$ or $a'(x,y)c'(y,z)$.
On any $l$ by $l$ grid in $x,y$, each new term supplies at most $l$
dimensions of vectors in $z$. The answers span as many dimensions
as distinct symbols seen since they are scaled unit vectors. Fix
$l=\lceil\sqrt N\rceil$ rows and sample $l$ columns without replacement.
Each symbol has $l$ distinct possible columns, so is missed with
probability at most $(1-l/N)^l\le e^{-1}$. Take expectations.
Thus even for single $\mathrm{SL}_2$ a cap $O(\sqrt N/\log N)$
on these minima suffices for logarithmic rank. Unrestricted term
count remains open.

## 2. A deterministic Latin construction with a quantified search cost

Let $n$ be large, $M=\lfloor n^2/6\rfloor$ and
$t=\lceil 5 n^{5/3}\rceil$. We construct an order $2n$ table with
a specified set of $M$ witnesses on which every accepting cylinder
intersection covers fewer than $t$. Time is
$2^{O(n^{5/3}\log n)}$ with polynomial space. There is also a randomized
expected polynomial time version with failure probability at most $2^{-t}$.

A cylinder intersection is the AND of three pair predicates. Call a
partial Latin set (no pair repeated) free if its three projections
form no extra triangle. Any subset of a Latin graph cut out by an
accepting cylinder is free, even after arbitrary further deletions since
any triangle still passes the predicates and a projected pair has
only one true completion.

On three $n$-sets count free $t$-sets by choosing their $xy,yz$
projections. For each chosen $xy$ the allowable $z$ must be adjacent
to $y$ and no other neighbor of $x$ in the first projection can be
adjacent to it. Otherwise there is an extra triangle. These lists,
indexed by $xy$, use each $xz$ at most once. Thus their lengths sum
to at most $n^2$ and the count is bounded by
$$
 \binom{n^2}t^2(n^2/t)^t\le(e^2 n^6/t^3)^t.
$$
Here AM-GM follows from concavity of ln and $t!\ge(t/e)^t$ by
integrating ln.

Grow a partial Latin set by appending any triple using three fresh
pairs. At each step at least $L=n^3-3Mn\ge n^3/2$ choices remain.
For every free $t$-set let $j$ count its still missing triples and
$r$ the number of steps left. Give it potential
$(r)_j/L^j$ using falling factorials, zero if $j>r$. Total initial
potential is at most
$$
                 (e^2 n^6 M/(t^3 L))^t<2^{-t}.
$$
Uniform extension preserves the upper bound since for $j>0$
there is probability at most $j/L$ of reducing $j$ by one, and
$(r-1)_j+j(r-1)_{j-1}=(r)_j$. At $j=0$ the value stays one. Thus
uniform extensions give the stated failure bound, and choosing a
minimum-potential extension with lexicographic tie breaking never
fails. Enumerate $t$-subsets of the cube and test their projections,
using common denominator $L^t$, to obtain the time and space claims.

To embed any resulting partial table into order $2n$, view symbols
as colors on edges between rows and columns. Fill the first square
with $n$ fresh colors on its blank edges using disjoint matchings.
Indeed any bipartite graph with equal sides and maximum degree $d$
splits into $d$ matchings. Add possibly parallel edges between
deficient vertices to regularize. In positive regular degree, from
an unmatched left vertex follow nonmatching edges forward and matching
edges backward. Unless an unmatched right vertex is reached, the
reached left set has fewer neighbors than its size, impossible by
counting incident edges. Flipping an augmenting path increases the
matching. Remove a perfect matching and repeat, ignoring added edges.
Now the graph of missing symbols against the first $n$ rows has
left degrees $n$, right degrees at most $n$. Pad the smaller side
with isolated vertices and use $n$ matchings for the next $n$ columns.
Finally missing symbols against all columns are regular of degree
$n$. Match for the remaining rows. All choices can use ordered scans.

With $N=2n$ the cover size is $\Omega(N^{1/3})$. A fixed transcript
in NOF gives one intersection by grouping the speaker tests along
it, so the log cover size lower bounds nondeterministic bits (with
a binary transcript tree including guesses). An $r$-term support
representation over a fixed field of size $Q$ covers by $Q^{2r}$
intersections. Specify the first two vectors of pair values and test
the resulting linear combination on the third. Thus both ranks are
$\Omega_Q(\log N)$. Comparing predicted and actual symbols
takes constant public-coin bits by sending two independent random bit
labels, with false positive probability $1/4$. The deterministic
construction is uniform but falls short of polynomial-time explicitness.

## 3. Regular unions break logarithmic rank without reloading

Put $N=dn$ with $n$ large and even. On each side take a block index
in $\mathbb Z/d\mathbb Z$ and a local index in $[n]$. Independently in each
block triple $i,j,k$ choose a Latin table on the local indices.
The tensor tests its graph. Every pair has exactly $d$ completions.
Fixing $k-i-j$ partitions the support into $d$ disjoint order-$N$
Latin graphs, since any pair determines the remaining block and then
the local symbol.

For a fraction tending to one of these systems,
$$
 \text{support rank}\ \ge\ \Omega_Q(d\log n),\qquad
 R_{1/3}=\log d+O(1)
$$
over each fixed field and for worst-input public-coin bit complexity.
In particular $d$ of order $\log N$ gives quadratic logarithmic rank
at density $d/N$. Deterministic bits for **any** three-input relation
are at most $\lceil\log N\rceil+1$ by revealing one index to another
speaker. Nondeterministic bits obey the same ceiling.

Indeed there are $2^{\Omega(n^2\log n)}$ order-$n$ tables. Apply
the extension procedure at size $u=n/2$ to at least
$(u^3/2)^{\lfloor u^2/6\rfloor}$ ordered partial tables. A completed
one accounts for at most $(u^2)^{\lfloor u^2/6\rfloor}$ orders.
Hence the log family size is at least $c dN^2\log n$ for an absolute
$c>0$. Rank at most $r$ permits only $Q^{3rN^2}$ specifications.

For the upper communication bound one speaker reveals the missing
block index to the speaker seeing the first two full inputs, then
use the two-bit equality test with an output bit. For the lower bound
repeat any $b$-bit protocol independently $l=\lceil C\log n\rceil$
times with majority. Error is at most $(2\sqrt2/3)^l$ by Markov
on $2^{\#\text{mistakes}}$ of mean at most $(4/3)^l$, hence below $n^{-3}$ for
large $C$. Fix the coins with at most $N^3/n^3=d^3$ wrong entries
by averaging. A deterministic tree costs $O(2^b N^2)$ description
bits by writing speaker, pair truth table and leaf flags at all
positions through depth $b$ (charge an extra output bit if needed).
After the $l$ trees, corrections cost at most
$O(d^3\log n)$ bits by listing a subset of at most $d^3$ out of
$d^3 n^3$ locations using the binomial bound of Loop 2. This is
$o(dN^2\log n)$. For $2^b$ a sufficiently small multiple of $d$
the descriptions cover a vanishing fraction, proving the claim.
For bounded $d$ the lower estimate with additive constant is automatic.

Allowing every set of $d$ completions per pair gives log count at most
$dN^2\log(en)$. This limits the comparison to the full description
length of rank tables. It gives no upper bound on actual rank.

## 4. Active gates after dense changes of coordinates

On independent fair $h$-bit vectors $x,y,z$ take target bit
$\sum_j x_j y_j z_j$ modulo two. Test any residue set modulo three
or six of an integer offset plus weighted XOR gates on width at most
two ANDs of literals. Error is at most $1/100$. Count gates of weight
nonzero modulo three, called active. Our proof allows more generally
that, at each frozen $z$, the binary bits of active gates are
$$
                 x^T A_i y+f_{iz}(x)+g_{iz}(y)
$$
with arbitrary pure terms and fixed binary matrices. In modulus six
assume the same form for the score parity with its own matrix. This
covers the circuit since expanding a literal as a bit or one plus a
bit gives degree at most two. At fixed parity, reduction modulo
three determines the residue modulo six since the six pairs differ.

Choose binary $h$ by $m$ direction matrices $U,V$ with a common
$m$-row set on which **both** restrictions are invertible. Change
their column bases independently to make both restrictions identity.
All following tests use these normalized bases. Let $\mathcal L$ be
any space of binary matrices whose compressions $U^T L V$ span
dimension at most $k$. Choose any $L_i\in\mathcal L$ and put
$B_i=U^T(A_i-L_i)V$. For $S\subset[m]$ including indices independently
with probability $p$, write
$$
 \mu_i=\mathbb E\,\mathrm{rank}_2 B_i[S,S],\qquad a=pm/(k+2).
$$
As $a\to\infty$, we have
$$
            1+\sum_{\rm active}2^{\mu_i}=\Omega(a^2). \tag{1}
$$
Section 4 proves $1+\sum_{\rm active}\mathbb E_s 2^{\mathrm{rank}_2 B_i[S,S]}=\Omega((sm/(k+2))^2)$
for $sm/(k+2)\to\infty$; Section 5 proves $\mathbb E_{p/4}2^f\le2^{\mu(p)}$,
giving (1) at $s=p/4$.

For example uniform $\mu_i=O(1)$, $m=\Theta(h)$ and $p/(k+2)$ at least
a constant times $h^{-1/4}$ give $\Omega(h^{3/2})$. At $p=1$,
$m=\Theta(h)$, bounded $k$ and bounded residual ranks it is $\Omega(h^2)$.
The ambient background space may itself have quadratic dimension.

**Obtaining the target pairing.** Fix a sample of size $l\ge pm/2$
with sum of the rank powers at most four times its mean. The two
failure probabilities sum to less than one by variance at most $pm$
and Markov. Use only its columns in $U,V$. On them the mixed target
matrix is a fixed matrix plus $\mathrm{diag}(z_S)$ after freezing
all $z$ outside the selected identity rows, identifying these with $S$.
Keep the parity matrix along with the backgrounds in a compressed
space of dimension at most $k+1$ (zero parity for modulus three).

Choose $d=\lfloor l/(32(k+2))\rfloor$ independent row directions
in the $l$-space such that every nonzero combination has weight at
least $l/4$. Uniform independent trials work since each nontrivial
combination is uniform, with failure probability at most $e^{-l/8}$
by exponential Markov on the sign sum using
$\cosh t\le e^{t^2/2}$ from the power series. Sum over $2^d-1$
combinations. Their row images under all backgrounds and parity
span dimension at most $(k+1)d$. Each nonzero combination has a
target row image uniform on a translate of at least $l/4$ coordinate
bits. Hence except for probability at most $2^{(k+2)d-l/4}$ the
$d$ target rows are independent modulo that span. Extend a basis
to get dual column directions killing the span and pairing to
identity with the target rows.

At each successful $z$ partition each original side into cosets of
the resulting $d$-spaces. On each product the parity is separate,
so split each side by its pure parity bit. Discard classes of side
density below $2^{-10}$ inside their coset. Lost probability is at
most $4/1024+o(1)$, leaving a rectangle of conditional error at most
$0.0105$. On it the target sign is Walsh $(-1)^{u\cdot v}$ times
row and column signs. The ternary score, including any constant
shift, has ordinary ternary rank at most
$$
                   1+\sum_i 2^{\mathrm{rank}_2 B_i[S,S]} .
$$
Indeed a bit modulo three equals its sign minus one. Stripping pure
signs leaves a matrix with at most two to the remaining binary mixed
rank distinct rows, and restriction cannot raise that rank.

**Rectangle estimate from first principles.** We show the rank just
bounded must be $\Omega(d^2)$. Retain rows of error at most $0.011$,
at least $1/32$ of the rows by Markov. Let $\tau$ denote the target
sign, negated if needed so the positive answer predicts a singleton
residue for a nonconstant branch. To exclude constant answers take any
complex unit-modulus row function $\phi$. Then
$$
 \mathbb E_v|\mathbb E_u\tau(u,v)\phi(u)|^2\le 2^{25-d}.
$$
Extend the column sum to the full cube. The column signs cancel
and unequal rows cancel by flipping a differing bit. Divide by the
row count and column density, at least $2^{d-15}$ and $2^{-10}$.
Use $\phi=1$ and Cauchy for the constant case.

Shift the singleton to zero and write the score as $a_u\cdot b_v$
in ternary dimension $s$ equal to its rank, by a column basis.
For uniform $\eta$ in this space set
$$
 \omega=e^{2\pi i/3},\quad \phi(u)=\omega^{\eta\cdot a_u},\quad
 F=\mathbb E_u\phi,\quad G_v=\mathbb E_u\tau\phi,\quad
 T_j=\mathbb E_\eta |F|^{2j}.
$$
We have $T_0=1$ and $T_j\ge3^{-s}$ at $\eta=0$.
For $j\ge1$ bias $\eta$ by $|F|^{2j}/T_j$ independently of $v$.
Use brackets $[g]=\mathbb E_u g(u,v)\phi(u)/F$ on this law.
For $R=T_j/T_{j-1}$ and $P=[\tau]$,
$$
 \mathbb E|P|^2\le2^{25-d}/R,\quad
 \mathbb E\|[g]\|^2\le\max_u\mathbb E_v\|g(u,v)\|^2.
$$
The first follows by cancellation and the column estimate. For the
second expand $|F|^{2j-2}\|\mathbb E_u g\phi\|^2$ under uniform
$\eta$, including zeros for an upper bound. Summing the geometric
series in each coordinate keeps equal sums of labels of two $j$-tuples
of rows. Their mass is $T_j$ by the same expansion. Each surviving
inner product averaged over columns is bounded by the stated maximum
by Cauchy.

Write $h_\pm=\omega^{\pm a_u\cdot b_v}$,
$A_\pm=[h_\pm], D_\pm=[\tau h_\pm]$. Let $b,c$ be brackets of
error indicators on positive and negative target respectively,
and $e$ the bracket of the former times the residue represented by
$\pm1$. Since $1+\omega+\bar\omega=0$, pointwise substitution gives
$$
 A_++A_--(1+3P)/2=3(c-b),\qquad
 A_\pm+D_\pm-1-P=-3b\pm i\sqrt3 e.
$$
Subtract either, both or neither of the last two identities from
the first. The right side squared is always at most
$21(3|b|^2/4+|c|^2+|e|^2/4)$ since the coefficient triples have absolute
values $(3,3,0)$ or $(0,3,\sqrt3)$, so use weighted Cauchy.
Its expectation is at most $21(0.011)=0.231$ by the vector estimate.

If $R>2^{60-d}$ then with probability at least $1/32$ this common
bound is below $0.49^2$ and $|P|\le2^{-10}$ by Markov and a union
bound. For some sign both $|A_\pm|,|D_\pm|$ are then at least
$2^{-10}$. Otherwise subtract wherever $D$ is small. Two terms
of size at most $2^{-10}$ remain against a constant of magnitude
at least $1/2$ with perturbation at most $4|P|$, impossible.

Translate $\eta$ by the corresponding $\pm b_v$. At the new point
both $|F'|,|G'_v|$ are at least $2^{-10}|F|$. Return to uniform
measure, bound $|F|^{2j}$ on that event by
$2^{20j}|F'|^{2j-2}|G'_v|^2$ and sum both translations. For fixed
$v$ each preserves uniformity, so the column estimate yields
$$
                 T_j/32\le 2^{20j+26-d}T_{j-1}.
$$
In both cases $R\le2^{60+20j-d}$. Multiply up through
$\lfloor d/40\rfloor$ and use $3^{-s}\le T_{\lfloor d/40\rfloor}$
to obtain $s=\Omega(d^2)$. This proves the exact-mean claim.

## 5. Mean rank, its inverse, and dense examples

Write $f=\mathrm{rank}_2 B[S,S]$ and $\Delta_j$ for its decrease
upon forcing index $j$ absent. Then $0\le\Delta_j\le2$ and
$\sum_j\Delta_j\le2f$ by fixing a nonsingular minor of order $f$ and
counting occurrences of each index on its two sides. Removing that
many rows and columns loses at most that much rank.

Set $s=p/4$ and tilt the rate-$s$ product law by $e^{tf}$, $0\le t\le\ln2$.
Given all other bits, let $\delta\in[0,2]$ be the rank gain from
including bit $j$. Its tilted conditional inclusion probability is
$$
 \frac{se^{t\delta}}{1-s+se^{t\delta}}\le\frac{4s}{1+3s}\le p,
$$
and averaging preserves $\le p$ given any prefix. Drawing sequentially
from independent uniform $[0,1]$ variables and thresholding them at $p$
couples the tilted sample inside an independent rate-$p$ sample.
Monotonicity of rank under inclusion gives
$(d/dt)\ln\mathbb E_{p/4}e^{tf}\le\mathbb E_p f$.
Integrating over $[0,\ln2]$ yields $\mathbb E_{p/4}2^f\le2^{\mathbb E_p f}$.
Applying Section 4 at rate $p/4$ proves (1).

For a same-rate bound write $\mu(x)=\mathbb E_x f$ ($x\in(0,1]$).
Coordinatewise differentiation gives $x\mu'(x)=\mathbb E_x\sum_j\Delta_j\le2\mu(x)$,
so $\mu(x)/x^2$ is nonincreasing. Tilting at rate $p$ bounds conditional
inclusion by $x_t=pe^{2t}/(1-p+pe^{2t})\le pe^{2t}$, whence
$(d/dt)\ln\mathbb E_p e^{tf}\le\mu(x_t)\le(x_t/p)^2\mu(p)\le e^{4t}\mu(p)$.
Integrating gives $\ln\mathbb E_p2^f\le(15/4)\mu(p)$ ($p=0$ trivial).
One off-diagonal pair has $\mu(p)=2p^2$ and $\mathbb E_p2^f=1+3p^2$, so
any same-rate constant is $\ge3/2$; its sharp value stays open.

**Inverse at bounded mean.** Uniformly in $0<p\le1$, mean rank $O(1)$
is equivalent to being the sum of

* a bounded-rank matrix,
* a matrix supported on $O(1/p)$ entire rows and columns,
* a matrix with $O(1/p)$ diagonal and $O(1/p^2)$ other entries.

The reverse direction follows by subadditivity, charging each sampled
stripe one and each sampled entry one. For the forward direction
let $\mathbb Ef\le C$, $L=\lceil 32(C+1)\rceil$, $q=p/L$.
Take $L$ independent rounds of sampling at rate $q$. The union has
rate at most $p$ with independent coordinates, so its mean rank is
at most $C$ by adding further coordinates.

Here is a single-round test on any residual matrix. If at least $1/q$
diagonal entries are nonzero, the sample finds one with probability
at least $1-e^{-1}$. Otherwise view off-diagonal support as an
undirected simple graph, joining either orientation. If at least
$1/q$ vertices have degree at least $1/q$, sample first at rate $q/2$
to get such a vertex, then independently at that rate for a neighbor.
The union can be extended to a rate-$q$ sample. This succeeds with
probability at least $(1-e^{-1/2})^2>1/8$. Otherwise discard these
high-degree vertices. If the remaining edge count $M$ is at least
$1/q^2$, the number $Z$ sampled has mean $Mq^2\ge1$ and
$$
 \mathbb E Z^2\le(\mathbb E Z)^2+Mq^2+2M q^3/q.
$$
Indeed distinct edges overlap only at one vertex and each edge
meets at most $2/q$ others. Cauchy gives probability at least $1/4$
of a hit. If all three size conditions fail the residual already has the two support
bounds with constants depending on $L$.

Start at $B$. Whenever a sampled nonzero entry is found, pivot on
one, subtracting its column-row outer product over that residual entry.
This clears both lines and keeps all previously cleared lines zero.
Each pivot raises the certified rank of the union by one since on the
chosen rows and columns in pivot order ordinary elimination has nonzero
successive pivots. If the size conditions never all failed at the start
of any round on any path, the expected number of pivots would be at
least $L/8>C$. Thus some path reaches the support bounds with
subtracted rank $\le L$, proving the equivalence. The row/column term is essential: on
$r=\lfloor h^{1/4}\rfloor$ rows ($p=h^{-1/4},m=h/2$), partition columns
into $r$ equal groups with group $j$ all ones except zero at row $j$;
mean rank is $\le1$, yet $O(h^{1/2})$ sparse edits leave one column per
group giving $J_r+I_r$ of rank $\ge r-1$ (transpose for columns).

**Large spaces at full ambient rank.** For $h=2m$ let
$P=\begin{pmatrix}I&I\\0&I\end{pmatrix}$ and set
$U=P^T\binom I0$, $V=\binom I0$, so both have the first identity
minor. The compression takes the upper left block of $PA$.
Allow every background with this block zero, a space of dimension
$3m^2$. It contains the full-rank family
$$
        A_D=P^{-1}\begin{pmatrix}0&I\\ I&D\end{pmatrix},
        \qquad D\in\mathbb F_2^{m\times m}.
$$
Invertibility follows by recovering the second input then the first.
The four blocks of $A_D$ are $I,I+D,I,D$, hence a dense $D$ gives
a dense matrix. Arbitrary independent choices are permitted. Even
adding residuals in the compressed block with bounded mean at
$p=h^{-1/4}$ gives $\Omega(h^{3/2})$ gates. For instance on
$\lfloor h^{1/4}\rfloor$ whole rows arbitrary dense data have bounded
mean but may have growing rank and order $h^{5/4}$ entries.

This background cannot in general be replaced even on a polynomial
list by a common space of dimension $h^{1/10}$ plus logarithmic rank
and $h^{1/2}$ arbitrary errors per gate. Take $h$ independent uniform
$D$'s. At least $m^2/4$ ones occur in each except with probability
$h e^{-m^2/8}$ by the sign bound. For $k=\lfloor h^{1/10}\rfloor$
and any fixed rank constant $C$ the exceptional description costs
at most
$$
 kh^2+h(k+2h\lceil C\log h\rceil+O(h^{1/2}\log h))
       =o(hm^2)
$$
bits for generators, coordinates, two rank factors and error
locations. The list has $hm^2$ independent bits. This separates
the hypotheses, without claiming such a short list computes the
target. For unrestricted matrices even finding a large useful
compression can fail since the space of all matrices surjects onto all
$m$ by $m$ matrices by the common identity minor.

## 6. A sharp ceiling for weighted Fourier directions

Take $h$ independent blocks of $w+1$ fair bits, fixed $w\ge1$.
The target is XOR of block products. Charge each incoming wire to
an XOR of width-at-most-$w$ ANDs of literals, counting repeats.
Sample $m=\lfloor h^{1/3}\rfloor$ blocks, freeze everything outside,
then freeze all but the first bit of each retained block. When each
AND meets at most one retained block, gates and target are affine.
A test uses any probability law on binary directions of the free
bits flipping the target and preserving a specified score parity
(any fixed XOR of gate bits, possibly zero). Its cost is the largest
probability that a gate flips.

For every fixed $\beta>0$, sufficiently few wires
$W\le c_{w,\beta}h\log^2 h$ permit a clean sample where, for every
outside fixing and with probability $1-2^{-\Omega_w(m)}$ over the
inner freezes, a test costs at most $\beta/\log h$. Conversely
$O_w(h\log^2 h)$ wires suffice to force cost at least
$1/(8(1+\log((w+1)h)))$ even for **any** law on nonzero directions
of all the bits, without parity preservation.

Here are details of the lower side. A uniform sample has probability
at most $W\binom w2(m/h)^2=o(1)$ of a crossing AND. The sum of
footprints $b_i$ (numbers of sampled blocks touched per gate) has
mean at most $wWm/h$. Fix a clean sample costing at most twice that.
Write $H=\log m$, $Q=2^w$, $\alpha=1/(8Q)$. At each integer
$H/8\le j\le H/4$ put $T=m2^{-j}$, $t=\lfloor\lambda 2^j\rfloor$
with small fixed $\lambda>0$. Designate gates with $b_i>T$.
Make columns of their linear coefficients, followed by parity and
target coefficients. The $Q$ options at each block XOR to the last
unit vector $e$ since every other coefficient has degree below $w$ in
the frozen bits and its monomials occur evenly often.

Set $f(v)=v\log(\exp(1)/v)$ below $1/2$ for positive $v$, and two
above or at $1/2$. Call a scale good if
$$
       2+\sum_{b_i>T} f(tb_i/(\alpha m))<tH/2.
$$
In any fixed set of at least $(1-\epsilon)m$ positions expose
columns successively. Mark a column unless it is a sum of at most
$2t$ earlier columns. On a good scale fewer than $\alpha m$ are
marked since otherwise among $r\ge\alpha m$ marks all $t$-sums are
distinct by the last differing index. A uniform such sum has entropy
$\log\binom rt\ge t\log(r/t)>tH/2$ by the product formula.
Yet a designated bit has chance at most $tb_i/r$ of being one, hence
entropy at most its displayed charge by $-(1-p)\ln(1-p)\le p$.
Marginal entropies dominate joint entropy by Jensen on the product
of marginals divided by joint probability. This contradicts goodness.

Until $e$ has a representation on at most $2Qt$ positions, mark
probability is at least $1/Q$, since otherwise summing representations
of all options gives one. Count automatic marks after success. By
conditional expectation the mean of two to minus the count is at most
$(1-1/(2Q))^{(1-\epsilon)m}$. Failure costs at most this times
$2^{\alpha m}$. Choose $\epsilon<1/4$ with $f(\epsilon)<1/(8Q)$.
There are at most $2^{mf(\epsilon)}$ deletion sets of size at most
$\epsilon m$ by expanding $(1+\epsilon)^m$. Union bound over these
and the scales. Repeatedly find and remove representations to get
at least $\epsilon m/(2Qt)$ disjoint directions per good scale.

At least $H/20$ scales are good if the wire constant is small.
Otherwise divide each failed inequality by $t$ and sum to require
$\Omega(H^2)$. The twos cost $o(1)$ and each gate costs
$O_{w,\lambda}(b_i/m)$. Indeed for $v=tb_i/(\alpha m)$ sum $f(v)/v$
on arguments starting above $\lambda/(2\alpha)$ and at least doubling.
This is impossible by the footprint bound. Choose a uniform good
scale then a uniform direction there. Gate $i$ costs zero where
designated and at most $2Qt b_i/(\epsilon m)$ elsewhere by
disjointness. Geometric summation up to $2^j\le m/b_i$ gives
$O_w(\lambda/H)$ overall, enough by choosing $\lambda$ first.

For the converse temporarily write $h$ for the total bit count.
Use single literals. At every dyadic $u\le h$, starting at one, take $r=\lceil256u\log(eh/u)\rceil$
independent gates including each bit independently with probability
$1/(2u)$. A direction of weight $s\in[u,2u)$ flips each with
probability $(1-(1-1/u)^s)/2>1/4$ by multiplying signs. Fewer than
$r/8$ flips cost probability at most $2^{r/8}(7/8)^r<2^{-r/32}$
by exponential Markov. There are at most
$u(eh/u)^{2u}$ directions in the band by the binomial estimate.
Summing failure probabilities gives less than $1/2$. Expected wires
sum to $O(h\log^2 h)$, so by Markov some realization works within
four times this cost. A uniform band and uniform gate therein detect
each nonzero direction with probability at least $1/(8(1+\log h))$.
Average against any test. Restricted directions extend by zeros.

For a Fourier height of independent signs on linearly independent
directions (attained above by deleting one pivot coordinate per earlier
vector across scales, $o(m)$ pivots total) with squared weights summing
to one, the squared weight moved by a gate shift equals its flip
probability under those weights. Indeed multiplying
by $(-1)^{a\cdot x}$ adds $a$ to a frequency, toggling its sign on
$u$ exactly if $a\cdot u=1$. Products of two shifts cost at most
the sum by symmetric difference. Thus a method
requiring arbitrarily small constant times $1/\log h$ per gate,
as in controlling all polynomially many tails at small fixed height
tolerance, reaches a sharp wire ceiling. This obstruction concerns
that sufficient condition only. The constructed gates need not
predict the target. Stronger correlation arguments and unrestricted
superlinear active bounds remain open.
