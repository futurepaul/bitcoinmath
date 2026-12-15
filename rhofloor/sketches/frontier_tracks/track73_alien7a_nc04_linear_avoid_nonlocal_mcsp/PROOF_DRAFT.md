# Track 73 proof draft

## 1. Local maps

For a map $G$ on the Boolean cube, an avoidance certificate exhibits $y$
and proves $G(x)\ne y$ for every $x$. An avoided projection extends to a
full output by filling the remaining coordinates with zeros. In the local
model $G_i(x)=f_i(x\circ w_i)$, the map $w_i$ need not be injective.

### 1A. Affine cuts

A finite flat is closed under ternary XOR. A predicate is UAC when, on
each nonempty flat $S$, one of its two fibers is contained in a proper
subflat $A$. Empty fibers are allowed. If $A$ is nonempty, pick $a\in A$
and $s\in S\setminus A$. Translation by $s+a$ takes $A$ injectively into
$S\setminus A$. Thus $2|A|\le|S|$. Maps preserving ternary XOR pull back
this property by taking the image of $S$ first and then restricting the
preimage of the chosen subflat to $S$.

Choose the output label whose possible inputs lie in $A$. Repeating for
$m+1$ gates starting from $2^m$ points leaves fewer than one possible
input. A fixed ordering resolves ties. The identity map on $m$ inputs
uses UAC predicates and is surjective, so this uniform threshold is tight.

For four bits, the 52 positive certificates are lists of affine tests. The
first test that fires on some point of $S$ gives a monochromatic piece.
The opposite label restricts to the complementary proper subflat. Each of
the 170 negative certificates gives a nonempty flat and two lists of
ternary XOR operations. Each list starts with one fiber and generates
the whole flat, precluding a cut for either label. This checks the full
quantifier over flats independently of the fast hyperplane test.

### 1B. A rational barrier for quadratic thresholds

Use signs $z_j=(-1)^{x_j}$ and append a coordinate equal to one. Set
$d=m+1$. The polynomial for gate $i$ is a list of terms $c z_a z_b$,
with total absolute coefficient sum at most the positive integer $L$.
Its signed margin is at least one. Send each term to the two symmetric
entries of $E_i$ with weight $c/2$ and the two diagonal entries of $B_i$
with weight $|c|/2$. Add both contributions if the indices coincide.
For the lifted sign vector $v$ this gives the polynomial as $v^TE_i v$
and its cost as $v^TB_i v$. For arbitrary rational vectors,

$$
  2x^TE_i y\le x^TB_i x+y^TB_i y,\qquad B_i\succeq0.
$$

This is the sum of scalar inequalities obtained by expanding squares.
All matrix arguments below are over the rationals. The trace lemmas use
rational pivots and the variational inequality
$2v^Tx-x^TRx\le v^TR^{-1}v$ for $R\succ0$.

Set $T=27L^2d$, keep $2T$ output gates, and put $D=I+\sum_i B_i$.
Maintain a positive definite slack $S=u_tD-\sum_{i\in A}s_i E_i$
and potential $\Phi(S)=\operatorname{tr}(DS^{-1})\le P$. The schedule is

$$
u_t=\frac2{9L}+\frac{2t}{9LT},\quad
\delta=\frac2{9LT},\quad P=\frac{9Ld}{2},\quad k=\frac12.
$$

Initially $\Phi(u_0D)=P$. At a step set $R=S+\delta D$,
$W=R^{-1}DR^{-1}$ and $H=\operatorname{tr}(DW)>0$.
Testing the variational inequality at $R^{-1}v$ and taking the
$D$-weighted trace gives $\Phi(R)+\delta H\le\Phi(S)$.

For each of the $n$ unused gates put $q_i=\operatorname{tr}(R^{-1}B_i)$
and $w_i=\operatorname{tr}(WB_i)$. Both are nonnegative, with sums at
most $P$ and $H$. Choose a gate minimizing $q_iH+w_iP$. Its value is
at most $2PH/n$. Squaring this bound and subtracting the nonnegative
square $(q_iH-w_iP)^2$ yields $q_iw_i\le PH/n^2$. Because $n\ge T$,
the schedule satisfies $2P\le kn$ and $P\le(1-k^2)\delta n^2$.
Hence $q_i\le k$ and $q_iw_i\le(1-k^2)\delta H$.

Suppress the index of the chosen gate. Inverse Cauchy–Schwarz and trace
monotonicity give $B\preceq qR$. Apply the polarized inequality above to
$(qx,R^{-1}Ex)$. It yields $ER^{-1}E\preceq qB\preceq k^2R$. If $q=0$,
use $B\preceq0$ directly. The two signs give positive definite slacks
$R\pm E$. Applying the variational inequality to the half-sum and
half-difference of their inverse solutions gives

$$
\frac{\Phi(R-E)+\Phi(R+E)}2-\Phi(R)
\le \frac{\operatorname{tr}(WER^{-1}E)}{1-k^2}
\le \frac{qw}{1-k^2}\le\delta H.
$$

Choose the first sign whose potential is at most $\Phi(S)$. After $T$
steps the slack is positive definite at $u_T=4/(9L)$. An input matching
all selected signs would satisfy

$$
T\le v^T\left(\sum_{i\in A}s_i E_i\right)v
\le \frac4{9L}(d+2TL)<T.
$$

Thus $N\ge54L^2(m+1)$ suffices. No diagonalization or square root is used.

For the asymmetric criterion suppose $Q_0,Q_1$ are at least one on
their respective fibers and $pQ_0+(1-p)Q_1\le1-\eta$ everywhere, with
$0<p<1$ and $\eta>0$. Then $(Q_0-Q_1)/\eta$ has signed margin at least
one. Conversely a threshold $Q$ gives the pair $(Q,-Q)$ with $p=1/2$
and $\eta=1$. This equivalence concerns this quadratic certificate model.

For $k\ge2$ the polynomial $z_0(k-2+\sum_{j=1}^{k-1}z_j)$ has the sign
of the XOR of the first bit with the AND of the rest. The parenthesis is
$-1$ when every tail bit is set and at least $1$ otherwise. Its cost is
$2k-3$.

### 1C. Exact four-bit census

Read bit $x_0+2x_1+4x_2+8x_3$ of the truth-table integer. A packed orbit
uses one bit for each table. Exchanges generate the 24 permutations by
successively inserting a coordinate, then all 16 input flips and two
output choices. Each exchange is proved to implement an NPN transformation.
The union is the 65,536-bit all-ones mask. The assembly checks disjointness
and proves exactly one row is hit at each table index. Population counts
combine adjacent equal-width blocks. The Python replay separately generates
all permutations and sets, checking minima, disjointness and row sizes.

For degree two use Walsh columns indexed by masks
$0,1,2,4,8,3,5,9,6,10,12$. Degree three adds $7,11,13,14$.
For table $f$ the signed matrix is $A_{x,j}=(-1)^{f(x)+x\cdot j}$.
The primal data are integers $a$ and $b>0$ satisfying $Aa\ge b$ and
$\sum_j|a_j|\le bL$. Divide by $b$ to get unit margin. Each of the
41 missing quadratic witnesses has a nonzero integer $\mu\ge0$ with
$\mu^TA=0$. Such weights contradict any positive margin. The decoding
lemmas go both ways, including duplicate slots. Inverting an NPN move
transports the obstructions as well as the positive certificates.

Three natural-number budget lower bounds use $\sum_x\mu_x=2M$ and
$|(\mu^TA)_j|\le2$, forcing integer budget $L\ge M$ (and the same LP dual
forces rational cost at least $M$ in the reduced Walsh basis). The sharp
examples are 0x06bd at 19 for quadratics, 0x0359 at 9 for bent quadratics and
0x0679 at 7 for the remaining cubic family. In the second example equality in
the reduced multilinear Walsh basis forces eleven tight equations. The verifier
solves them over the rationals and finds constant coefficient $3/2$. An
additional trade argument rules out an XOR of two linear thresholds for 0x0359. Opposite strict labels on
two pairs with equal vector sum are impossible for an affine functional.
The packed test exhausts the two proposed truth tables linked by the XOR.

The census adds the orbit sizes in each family. Its union has 193 rows
and 58,944 tables. The 29 uncovered rows have quadratic duals and cubic
primal cost at most seven. Only 0x1ee1 and 0x1be4 among those rows have
zero constant and first-order Walsh coefficients. Outside full parity
and its complement every row has a cubic witness. The all-ones dual
excludes cubic margin for the full parity representative.

For a mixture of covered gates, either $m+1$ UAC gates are available or
at most $m$ gates are UAC. In the second case $19{,}495m+19{,}494$ gates
leave at least $19{,}494(m+1)$ quadratic gates, enough for $L=19$.


## 2. Quadratic maps over $\mathbb F_2$

### 2A. Annihilators

Index squarefree monomials by supports. Multiplication takes the union
of supports since $x_j^2=x_j$ on binary inputs. A product of $D$ output
coordinates of a quadratic map therefore lies in the span of input
monomials of degree at most $2D$. The dimension is at most $V(m,2D)$.
There are $V(N,D)$ output monomials of degree at most $D$. A strict
excess gives a nonzero dependence $c$ among their pullbacks.

Form $P(y)=\sum_S c_S\prod_{j\in S}y_j$. Choose $S$ of minimum cardinality
with $c_S\ne0$. At $1_S$ a monomial can contribute only if its support
lies in $S$. Minimality leaves just $S$, so $P(1_S)=1$ while $P(G(x))=0$
for all $x$. This also proves the polynomial is nonzero as a function.
An implementation can order the supports, perform binary elimination
with first available pivots and take the first minimum support.

For $m=8$, $V(17,2)=154<163=V(8,4)<172=V(18,2)$.
For a uniform bound, Vandermonde gives $V(m,2D)\le\binom{m+2D}{2D}$.
Use $(2D)!\ge D^D D!$ and the descending factorial lower bound for
$\binom ND$. It suffices that $(m+2D)^2<D(N+1-D)$. For $k\ge1$ this
holds when $D=10k$, $m\ge20k$ and $m^2\le kN$. Choosing $k>1/\varepsilon$
proves the positive rational density statement. A positive real density
can be reduced to a smaller positive rational one. This bound makes no
claim of optimality for the choice of $D$.

At $N$ of order $m^{2-\delta}$ with fixed $0<\delta<2$, the leading
powers for a fixed positive $D$ are $(2-\delta)D$ and $2D$. This explains
why dimension counting alone stops giving the strict excess. Particular
maps may still have many low-degree annihilators.

### 2B. Rank charts and bias

Write $a=2r$, $b=m-a$. Split the coordinates so the leading principal
block $T$ is nonsingular. Its pairing with the remaining columns determines
a linear map $C$ from $b$ to $a$ coordinates. The leading $a$ rows are
independent. For the rank to be at most $a$ they must span every row.
Symmetry then forces the entire pairing to be

$$
   A(x,y)=T(x_1+Cx_2,y_1+Cy_2).
$$

The converse follows from the same factorization. For alternating forms
this leaves $\binom a2+ab$ parameters, a deficit of $\binom b2$ in the
ambient $\binom m2$ coordinates. This counts chart parameters. Invertibility
restricts the choices of $T$, so the parameter count is distinct from the
base-two logarithm of the number of binary matrices.

Remove the constant from the quadratic $q$ and let $A$ be its polar form.
On $K=\ker A$, the restriction of $q$ is linear. If nonzero, translation by
a point of $K$ with value one cancels the signed sum. Otherwise square the
sum and group the pairs by their difference $h$. Orthogonality cancels
all terms with $h\notin K$, leaving $2^m|K|=2^{2m-2r}$. Thus the absolute
normalized bias is either zero or $2^{-r}$. Restriction of linear
functionals to $K$ is surjective of rank $b$. A linear tail canceling the
restriction exists and imposes exactly $b$ independent equations. The
combined deficit is $\binom b2+b=\binom{b+1}2$.

Corank proportional to $m$ gives a quadratic deficit. These calculations
explain the scale in the rank heuristic. They supply no universal bias
bound for arbitrary pencils and no probability estimate for random ones.

### 2C. Structured maps

For $G=b+Av(x)$ with fewer features than outputs, choose a nonzero left
relation $c$ on $A$ and an index $j$ with $c_j=1$. Then $b+e_j$ is
avoided. Keep the $m$ linear features and put the constant in $b$.

* Alternating Toeplitz forms have one disjoint upper-triangle feature for
  each positive offset. The edge $(0,k+1)$ isolates feature $k$.
* Alternating Hankel forms have only odd index sums, since even sums
  contain a diagonal entry. The edge $(k,k+1)$ isolates sum $2k+1$.
* Both polar dimensions are $m-1$ for $m\ge1$, giving $N\ge2m$.
  Bandwidth $w$ uses at most $mw$ features with zero padding at the
  boundary, giving $N\ge(w+1)m+1$.

The quadratic coefficient map for $s$ products of linear forms is a sum
of $s$ wedges $u_iv_j+u_jv_i$. Its matrix factors through $2s$ columns.
For $s<r$ and $2r\le n$, use a symmetric matrix containing two off-diagonal
$r$-dimensional identity blocks and zeros elsewhere. Its rank is at least
$2r$. A single wedge also satisfies every four-index Plücker equation.
In the six-index Pfaffian of a sum of two wedges, each mixed matching can
be grouped by the unique edge of its minority color. The other four
vertices contribute a vanishing Plücker expression. The pure terms vanish
as well. The point with only edges $01,23,45$ set gives one for both the
first Plücker test on $0,1,2,3$ and the six-index Pfaffian. The two-wedge
case uses 15 independent output positions and 24 input bits.

## 3. Oracle gates

### 3A. Multiplicative complexity on four variables

With XOR and affine constants free, the positive tables are
$f=a\oplus(b\land c)$ for affine $a,b,c$. A partial test on a mask asks
whether the observed bits have any positive completion.

The fixed bent table 0x6ac0 is negative. A list of 294 corrections gives
positive tables after XOR with it. Packed bit operations check that every
mask of weight at most eight misses the support of at least one correction.
The proof of the mask recurrence relates each lane to its actual population
count. For an AND of any number of eight-bit predicates, every predicate
must pass this negative input because its own restriction agrees with a
positive one. The positive completion may vary by predicate.

The matching upper bound uses the following twelve hexadecimal masks.

~~~
d555 b333 8f0f 80ff d669 037f 057f 097f 117f 217f 417f 817f
~~~

The first five force zero parity on the five selected affine hyperplanes.
The remaining masks constrain the quadratic coefficients. Lean verifies
that passing all twelve extension tests implies the exact acceptance
condition below. A positive table extends each of its restrictions.

For two oracle layers, compute the five hyperplane parities by splitting
each into two four-bit parities. Also compute the six second differences
$q_{ij}$ from the values at $0,e_i,e_j,e_i+e_j$. The six-bit gate tests

$$
q_{01}q_{23}\oplus q_{02}q_{13}\oplus q_{03}q_{12}=0.
$$

Ordinary Boolean gates combine the results. For soundness the tests are
invariant under affine addition and all 1,024 pairs of affine factors
pass. For completeness the five hyperplane checks force reconstruction
from the affine and quadratic parts. The 36 passing quadratic parts have
explicit affine-product decompositions. The independent verifier generates
all 1,152 positive tables and tests both circuits on every input.

### 3B. Deterministic CAPP and multilinear degree

An adaptive decision tree may ask any address based on its entire
transcript. On any path realized by a fixed oracle with distinct queried set
$S$, complete every other entry first with zero and then with one. Induction
on the tree shows that both completions give the same estimate. Their
acceptance probabilities differ by $(2^k-|S|)/2^k$. Error at most $\varepsilon$
on both forces $|S|\ge\lceil(1-2\varepsilon)2^k\rceil$. At $\varepsilon=1/6$
the bounds for $k=4,6,8,9$ are 11, 43, 171 and 342.

A multilinear polynomial is specified by its squarefree coefficients.
At input $1_S$ its evaluation is the sum over subsets of $S$. Induction
on strict subsets proves injectivity. Equal finite dimensions give
bijectivity over the rationals. The AND gate has the unique coefficient
one at the full set and zero elsewhere. Thus the worst-case degree
increases from two for binary gates to $k$ for a $k$-bit oracle.
This is a degree statement about the gate polynomial used in arithmetization.

### 3C. Parity

Measure the sensitive single-bit flips at the all-zero input for a wire.
For any selected set of $t$ wires after $n$ binary gates the union of
these supports has size at most $n+t$. Replace the last gate by its two
parents and induct, allowing arbitrary fanout. The parity output is
sensitive in all 16 positions, so $n\ge15$. A chain of 15 XORs attains
this. Alternatively one nine-bit gate takes the first eight inputs and
a zero, and a second takes its result and the last eight inputs.
