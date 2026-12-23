# 96X · Six results on tensors and computation

Logs are binary except ln. No priority claim.

## 1 · PROVED · Shared anchor dictionaries by a moment calculation

For a new polynomial-time bit on $k=\lceil\log n\rceil$ independent
uniform $n$-bit legs, constant advantage needs worst cost
$c=\Omega(n/2^h)$, hence $\Omega(n^{0.9})$ at $h\le.1\log n$.

In the number-on-forehead model sender $i$ misses leg $i$. Charge all
input-dependent output bits. Fix coins and a transcript path. Choose
any anchor $a$, a set $H$ of at most $h$ other legs and a dictionary of
at most $L=\lfloor n\ln n/10\rfloor$ fixed Boolean functions of leg $a$.
On the whole cube, each node bit on this path must be an XOR of

* arbitrary functions each missing at least one member of $H$,
* dictionary entries selected for XOR by arbitrary functions of all
  nonanchor legs, and an arbitrary bit independent of the anchor.

Only the resulting node needs sender visibility. Choices can vary
between paths. For fixed coins and a path, the same anchor-only outputs
serve all settings of other legs, all nodes and all differencing copies;
only their binary XOR coefficients may vary. This includes shared full
binary-basis formula trees totaling $L$ leaves (discard constants).

Let $m$ be the largest power of two $\le2n/5$. Leg $i$ supplies
$x_i,y_i\in K=\mathbb F_{2^m}$ and marker $z_i\in K$ with
$\min(m,n-2m)$ independent bits zero-padded (ignore spare bits).
Take $\lambda$ as the first coordinate functional and $l(a,j)$ as the
increasing bijection from $\{i\ne a\}$ to $0,\ldots,k-2$.
Use the bit
$$f=\sum_a\sum_{j\ne a}
 \lambda\left(x_a^{l(a,j)}y_j\prod_{i\ne a,j}z_i\right)$$
with zeroth powers one. Starting from the binary field, double degrees
by adjoining a root of $X^2+X+b$ for $b$ outside the image of $u^2+u$.
The linear map has kernel size two. Use elimination and a constant
number of smaller products per doubling, hence polynomial time.

Expand a path indicator by writing each equality to a bit as half of
one plus a signed parity sign. It suffices to bound correlation of
each subset parity with $(-1)^f$. For each $i\in H$ in turn average
inside over this leg, discard the signs missing it by absolute value,
and square by Cauchy–Schwarz on the rest. Expanding the square duplicates
that leg independently and differences all retained exponents. Other
omissions persist. The original absolute correlation to power $2^{|H|}$
is thus bounded by the final absolute mean. Dictionary terms still
give a single XOR choice since repeated occurrences cancel.

Leave $x_a$ free. Take the absolute inner mean before averaging
over the other variables, removing all terms indexed by other
anchors since these are constant in $x_a$ even after differencing. In the $a$-sum replace each $y_j,z_i$ from
a duplicated leg by its binary difference, by distributivity (each
monomial uses one factor per nonanchor). The chance any required
marker vanishes is at most $k2^{-n/5}$. Conditional on good markers
and the rest of leg $a$, the coefficients of powers $0,\ldots,k-2$
are independent uniform field elements from the $y$'s. We have not
conditioned on the XOR selection.

The resulting target signs on any $\le k-1$ distinct $x_a$ are
independent fair signs by polynomial interpolation (a polynomial of
degree below the point count vanishing there is zero), then applying
$\lambda$. For any fixed dictionary XOR let $Z$ be its signed
correlation on $x_a$. With $s=\lfloor(k-1)/2\rfloor$,
$$\mathbb E Z^{2s}\le (2s)^{2s}2^{-ms}.$$
Only tuples with even multiplicities survive. Pair positions and
choose one point per pair. Thus the expected maximum absolute
correlation, including marker failure, is at most
$$k2^{-n/5}+2^{-n/100}+
 2^L(2s)^{2s}2^{-s(m-2n/100)}=2^{-\Omega(n)}.$$
Indeed $.18/(2\ln 2)>.1$. This uses the moment tail inequality and a
union over choices after fixing the dictionary, allowing adversarial
selection. Take roots, sum over at most $2^c$ paths with output signs
and average over coins. Advantage is half the resulting correlation.
No duplication is used at $h=0$.

**OPEN.** Unrestricted paths at this party count. Arbitrary joint
decoding of this whole dictionary would allow reading all anchor bits.

## 2 · EXACT OBSTRUCTION · Universality of a single two-message leaf

Use full truth tensors, with $k\ge3$ and alphabet size $D$ per leg.
Two simultaneous senders missing respectively legs 1 and 2 can test
equality of all symbols by each testing equality among visible ones.
Their both-one leaf is the diagonal $\Delta_D$ since the views overlap.
Its subrank (largest diagonal obtainable by local linear maps) equals
$D$, maximal by the rank of any one-leg flattening. This holds at
every tensor power with $D$ replaced by $D^u$. Its geometric rank,
codimension of the zero set after currying the last leg over an
algebraic closure, is also maximal $D$. Each coordinate forces one
of the first $k-1$ entries there to vanish, giving a finite union
of coordinate spaces of codimension $D$. Every tensor vanishes when
the first vector is zero.

A normalized spectral point is a nonnegative restriction-monotone
function additive on direct sums, multiplicative on grouped tensor
products and one on the scalar unit. Every such point takes value
$D$ on this leaf. For $k\ge4$ a two-versus-rest matrix rank is also a spectral
point by block sums, Kronecker products and rank monotonicity, and
can reach $D^2$ by embedding an identity matrix.

For each Boolean table $T$ on $D$ symbols, over every field, there exists
a two-message leaf $L_T$ on alphabets enlarged to at most
$D\lceil D^{1/(k-2)}\rceil$ with $T=(\bigotimes_i A_i)L_T$. Encode the
second symbol in $k-2$ digits of radix $\lceil D^{1/(k-2)}\rceil$ and
append one digit to each shared leg. Sender 1 checks digits against
symbol 2; sender 2 evaluates $T$ from the digits (rejecting bad codes).
Each shared map $A_i$ sends $e_{(x,b)}\mapsto e_x$ (erasing digits). One
tuple per input survives, so summation gives $T$. Thus every spectral
point attains at least $\phi(T)$ with $\lceil\log D/(k-2)\rceil$ extra
bits per shared leg for binary words.

The exponent of the alphabet enlargement is necessary for universal
linear restriction at fixed $k$ over two. With shared alphabets of
size at most $A$, fixing all shared symbols leaves an outer product
on the missing pair. Expanding on shared basis vectors thus costs
at most $A^{k-2}$ simple tensors, also after local maps. Over two
length-$r$ lists of simple tensors describe at most $2^{rkD}$ tables,
so universality requires $A^{k-2}\ge D^{k-1}/k$.

**OPEN.** A separation using interactions between leaves at fixed
alphabet.

## 3 · PROVED · Independent column spaces, dense exceptions and CNFs

Use two $n$-bit arrays $x,y$ and an address giving $L$ ordered pairs
with distinct row and distinct column indices. Test equality on
those pairs. Reject malformed lists. This is in $AC^0$ by direct
index checks.

For $p\ge1$, take an XOR of $W$ products of $\le p$ Boolean tests of
individual integer quadratic residues mod 6. Each product may include a
width-$w$ CNF filter on the arrays, and each residue's binary component
may XOR any width-$w$ CNFs on the arrays ($K$ CNFs total, **no clause
bound**). Quadratics may involve the address. For each ternary mixed
matrix require
$$M=A+R+C+S.$$
For each column $i$ choose a separate fixed subspace $V_i$ of dimension
$\le t$ in $\mathbb F_3^n$. Each gate chooses $A_i\in V_i$ independently
for every column, and has $\operatorname{rank}R\le r$. Allow $C,S$
arbitrary within one group support each. Use at most $U$ column
groups of size $\le\alpha n$ for $C$, and $U$ cell groups of size
$\le\delta n^2$ for $S$.

Take $B=4(t+1)L\le n/2$, $w\ge1$, integers $e,j\ge1$, $u\ge2$,
$\xi=16wB/n\le1/2$, and $D_u=\sum_{i=0}^{\min(u,L)}\binom Li$.
The circuit fails if, writing $\mathrm e=\exp(1)$,
$$ U[(\mathrm e\alpha L/e)^e+(\mathrm e\delta BL/j)^j]
       +2K(n+1)^2\xi^u<1,\qquad
 W2^u(3D_u3^{r+e+2j})^p<2^L. \tag{1}$$

Choose uniform independent live sets of $B$ rows and $L$ columns,
fixing other bits fairly. For a specified group the probability of
$e$ exceptional columns or a matching of $j$ exceptional cells is
bounded by the respective powers in (1). Count unordered choices by
$(\alpha n)^e/e!$ or $(\delta n^2)^j/j!$, multiply by inclusion
probabilities at most $(L/n)^e$ or $(BL/n^2)^j$, and integrate ln
to bound factorials. Endpoints of a maximal matching cover every
surviving edge, so residual rank from $S$ is at most $2j$.

For clarity, first use independent live probabilities $B/n,L/n$.
In each CNF repeatedly query all live variables of the first clause
without a fixed true literal, stopping on a falsified clause or when
done. If some branch queries at least $u$ bits, select one
deterministically through the first complete batch reaching $u$,
say $v$ queried bits. Assume distinct variables within clauses and
remove tautologies. Encode the restriction by fixing those bits to
falsify their respective clauses. Record their positions within
clauses, batch ends and branch answers in at most $(4w)^v$ ways.
Decode by finding the first falsified clause and replacing its
recorded fixes by branch answers, then repeat. Earlier clauses
remain satisfied since their true literals were fixed before this
batch. Thus all newly fixed positions are recovered.
The probability ratio original to encoded is at most $(4B/n)^v$.
Summing gives $2\xi^u$. Conditioning on exact set sizes costs at most
$(n+1)^2$ since each mean is a mode by successive binomial ratios.
Thus (1) permits one restriction good for all events before addressing.

For each live column take a basis of its restricted $V_i$. Pigeonhole the at most $tL$
dot products with live binary row strings. One common fiber has size
at least $2^B3^{-tL}>2^{B/2}$. It projects onto a full cube on some
$L$ coordinates. Indeed the number of coordinate sets with full
projection is at least the family size by induction, splitting on
one coordinate. Take the union of the two projection lists without
that coordinate and their intersection with the coordinate appended.
If none has size $L$, the count is at most
$\sum_{i<L}\binom Bi\le4^L(5/4)^B<2^B3^{-tL}$ by the binomial
theorem, $2L+tL\log3\le B/2$ and $5/4<\sqrt2$.

Address these coordinates against the live columns, choosing one
row representative per pattern. The target is the identity of order
$2^L$. Work over $\mathbb F_4$ with a root of $z^2+z+1$. For a
ternary character the $A$ contribution depends only on the column
string on this fiber, and pure parts scale rows or columns. Remaining
mixed rank $\le r+e+2j$ gives at most $3^{r+e+2j}$ row frequencies.
Expand each test in the three ternary characters by geometric summation
with coefficients affine in its binary bit. That bit has degree
$\le u$ in the live columns since decision paths give products of
literals and $u\ge2$. Thus coefficient matrix rank is $\le D_u$ by
grouping monomials, regardless of the row representative map. The
filter costs rank at most $2^u$ by paths. Entrywise products multiply
rank bounds by pairing outer products. Subadditivity contradicts (1).

For fixed $p$, take $e=j=\lceil L/(100p)\rceil$, $r\le L/(100p)$,
$u=\lceil\eta L\rceil$ for sufficiently small fixed $\eta>0$, and
$L=\lfloor c_p n/((1+t)w)\rfloor\to\infty$. Take $\delta=1/n$ and
$\alpha,c_p$ sufficiently small positive constants. Each probability
base is then small, and $\log D_u\le u\log(\mathrm e L/u)$ for
$u<L$ by expanding $(1+u/L)^L$. Hence for $L/\log n\to\infty$,
$\max(W,K,U)=2^{\Omega_p(L)}$ uniformly in $w$; for fixed $w$ and
$t\le n^{1/8}$, $\max(W,K,U)=2^{\Omega_{p,w}(n^{7/8})}$ on this masked
target, including unrelated permutation errors. The column model contains $t$ shared generators by taking
their respective column spans. Even one fixed positive-fraction
exception set admits $3^{\Theta(n^2)}$ independent dense choices per
gate. A fixed dimension-$n^{1/8}$ pencil plus rank $o(n)$ and $n$
edits describes only $3^{o(n^2)}$ matrices by factoring the low-rank
part and listing edits. Even allowing selection of that pencil for
a list of $n$ gates adds only $O(n^{2+1/8})$ ternary digits.

**OPEN.** Arbitrary ternary columns throughout for the XOR top.
CNFs use no address bits.

## 4 · PROVED · Independent dense phases under a real threshold

On two $n$-bit words take the sign of $H=5[x^ty=0\bmod 5]-1$.
Consider any real score with this strict sign on every input, written
$$S=\sum_g Z_g\circ A_g,\qquad
Z_g(x,y)=\exp(2\pi i\,x^t(B_g/2+C_g/3)y).$$
Here $\circ$ is entrywise, $B,C$ are binary and ternary matrices
using integer lifts, and $A_g$ are arbitrary complex matrices of
ranks $r_g$ totaling $R$. For each distinct pair of centers require
one difference to have rank $\ge D$ over its own prime, integer $1\le D\le n$.
Then
$$16R^2\epsilon\ge1,\qquad
 \epsilon=((1+\cos(\pi/30))/2)^{D/4}. \tag{2}$$

This covers THR of arbitrary quadratic MOD-six tests after grouping
their six Fourier terms each (including the constant threshold).
Indeed summation of roots of unity gives the expansion, and the
two residues specify the original one. Pure terms are row and column
scalings. A term at binary and ternary rank distances $b,c$ from its
assigned center adds at most $2^b3^c$ to $R$ by counting frequencies.
Strictness costs nothing by shifting a tie threshold on a finite
domain. For $D=\Omega(n)$ and $b+c=o(n)$ this forces exponentially
many gates with unrestricted real weights. The same bound applies
to products of $p$ tests using $6^p$ terms and testing center
distances on those sums of frequencies.

For $\lfloor2^{n/10}\rfloor$ independent uniform matrix pairs, merge all formal
zero frequencies. Between any two remaining distinct gate-frequency
labels or one and zero, some component difference is uniform. Rank
below $\lfloor n/4\rfloor$ costs probability $\le q^{-n^2/2}$
over prime $q$ by listing two rectangular factors. Union bound gives
simultaneous separation with probability tending to one.

Put $N=2^n$. The operator norm of $\bar Z_g\circ Z_h$ for $g\ne h$,
or of $Z_g$ multiplied entrywise by a nontrivial fifth character
of $x^ty$, is at most $N\epsilon$. Indeed its fourth power is bounded
by the squared Frobenius norm of the row Gram matrix by singular
values. Divide by $N^4$ to obtain as upper bound the expected squared
absolute normalized row inner product. This inner product factors
over column bits. For a nonzero coefficient in the high-rank prime
component (use five for the second case), coprimality gives distance
at least $1/30$ from integers, hence modulus $\le a=\cos(\pi/30)$.
On $D$ independent columns any specified $j$ zero coefficients for
the row difference cost probability at most $2^{-j}$ by fixing one
row and solving for pivot bits of the other. Expand the product of
$a+(1-a)[{\rm zero}]$, dropping one power of the modulus. This gives
$((1+a)/2)^D$. Thus $\|H\circ Z_g\|_{\rm op}\le4N\epsilon$ by
summing the four nonconstant fifth characters.

Assume (2) fails, so $R<N$ (use $\epsilon\ge 2^{-n/4}$).
Factor all $A_g$ into $r_g$ outer products. Perturb their left and
right vector lists slightly so each concatenated $N\times R$ matrix
has all maximal minors nonzero. The product of those determinants
is a nonzero polynomial, which cannot vanish on an open ball by
successive univariate root bounds. Keep $\Re S$ of the required sign
and $|\Re S|\ge |S|/2$ by continuity.

For either list $V$ there is positive diagonal scaling of its rows
so the orthogonal projection on its column space has constant
diagonal $R/N$. Minimize
$\log\det(V^*\operatorname{diag}(\exp t_i)V)$ on $\sum t_i=0$.
By expanding the determinant in minors the argument is a sum of
positive weights times exponentials of $R$-subset sums. On the unit
sphere of this hyperplane the largest such sum has positive minimum
by averaging, compactness and equality only for constant coordinates.
Hence a minimum exists. By differentiating the determinant using
cofactors the derivatives are proportional to the projection diagonal
for scaling by $\exp(t_i/2)$, with projection $U(U^*U)^{-1}U^*$
for the scaled list $U$. Stationarity and trace give the assertion.

Apply both scalings to the score, preserving its pointwise conditions.
Every unit singular vector for a nonzero singular value of a scaled
$A_g$ has coordinates bounded by $\sqrt{R/N}$ by projection (conjugate
the right list if needed). Write $b_g=\|A_g\|_F$, $b^2=\sum b_g^2$.
Then $\max|S|\le (R/N)\sum b_g\le R^{3/2}b/N$ by projection on both
sides and the operator bound by Frobenius norm. Cross inner products
between different modulated summands are bounded by
$$N\epsilon(R/N)\sqrt{r_g r_h}\, b_g b_h.$$
Indeed each pair of singular terms tests the difference matrix on
two entrywise products of unit vectors, each product of norm
$\le\sqrt{R/N}$. Sum singular values by Cauchy–Schwarz. Consequently
$\|S\|_F^2\ge (1-\epsilon R^2)b^2\ge b^2/2$. Entrywise sign now gives
$$Nb/(4R^{3/2})\le\tfrac12\sum|S|\le
\Re\langle H,S\rangle\le4N\epsilon\sqrt R\,b,$$
using the maximum entry bound on the left and the four-character
estimate against the singular terms on the right. This contradicts
failure of (2).

**OPEN.** Removing separation for arbitrary multiscale lists.

## 5 · PROVED · A field bound with base nine

Curry a $(d+1)$-linear form, $d\ge2$, over $\mathbb F_q$ as a
$d$-linear map $F$. Write $r=-\log_q\Pr[F=0]$. Partition rank $P$
counts products of a scalar multilinear form on a nonempty input
subset with a vector multilinear map on the rest, summing to $F$.
Then
$$r\le P\le390\cdot9^d r,\qquad P\le9^d r\ (d\ge128),
 \qquad P\le87676r\ (d=4).$$
For context see [Chen–Ye](https://arxiv.org/abs/2611.30721) and
[extension stability](https://arxiv.org/abs/2409.04034). We refine
95X's triangular lifting and use jets on the projective line.

Force scalar factors to vanish at their last inputs, losing at most
one log unit per equation, proving the lower inequality. Dropping
terms independent of each successive input in a multiaffine map can
only increase zero probability by kernel translation. Thus simultaneous
vanishing of multilinear maps costs at most the sum of ranks $r$,
by applying this to $(U(x),V(x+y))$ then averaging $y$ and iterating.
Linear input restriction also increases zero probability weakly by
conditioning on the other inputs, as does output projection.

### PROVED · Suffix prices and one grid per image

Put $N=2^d$, choose integer $W>1$, and work first over size
$Q\ge\sum_{i=1}^d B_i$, $B_i=2W^{d-i}$. Set
$a=(W/(W-1))^d$, assume $\delta=N(a^{d-1}-1)<1$. We claim
$$P\le r\frac{\sum_{i=1}^d (2^{d-i+1}-1)a^{\max(d-1-i,0)}}
 {1-\delta}. \tag{3}$$

Use $d$ polynomial parameters, uniform evaluation $\alpha$, and
the algebra of $d$ commuting square-zero variables $e$ of dimension
$N$, with positive ideal $I$. For a polynomial matrix $L$ of width
$b$ and individual degrees $\le D_i=\sum_{j>i} B_j$, take its polynomial
kernel $U$ in individual degrees $<B_i$. Put
$\rho=\mathbb E_\alpha\operatorname{rank}L(\alpha)$.
The image of $L$ on all degree-box vectors injects by evaluation
on any grid of side $B_i+D_i$ by repeated root bounds. Its dimension
is bounded by summed point ranks there, hence by $(B_i+D_i)^d\rho$
averaging translations. Thus $\dim U\ge B_i^d(b-a_i\rho)$ with
$a_d=1$, other $a_i=a$ since $D_i/B_i<1/(W-1)$. Evaluating $U$ on grids of side $B_i$ or
with $+e$ on side $B_i/2$ is injective into the joint outputs.
The latter uses univariate double roots and tensoring left inverses.
Averaging translations again gives mean evaluated dimensions at
least $b-a_i\rho$ and $N(b-a_i\rho)$ respectively over the field.

Take $u$ uniform on zeros of $F$. From $i=d$ down to 1 sample $f_i$
uniformly from this kernel for $L_i(v)=F(u_{<i},v,f_{>i})$ at input
dimension $n_i$, $n=\sum n_i$. With independent $\alpha$ put
$p=f(\alpha),\hat p=f(\alpha+e)$, $\rho_i=\mathbb E\operatorname{rank}
L_i(\alpha)$, $\rho=\sum\rho_i$. Both solve
$G(x)=(F(u_{<i},x_{\ge i}))_i=0$.

Use entropy in base $Q$. The chain rule follows by factoring probabilities,
conditioning reduces entropy and uniform maximizes it by concavity
of $-x\log x$. Given $u_{<i},p_{>i}$, both $u_i,p_i$ lie in the
evaluated kernel by consecutive equations or $F(u)=0$, so conditional
entropies are $\le n_i-\rho_i$. Given $u,\alpha,f_{>i}$ the respective
entropies of $p_i,\hat p_i$ are at least $n_i-a_i\rho_i$ and $N$
times that by uniform images. Thus replacing $u_i$ by $p_i$ in reverse
order increases the deficit from $n$ by at most $(a_i-1)\rho_i$,
with preceding deficit at least $\rho_i$. Starting at $r$ gives
$\rho_i\le a^{\max(d-1-i,0)}r$ and total increases bounded by
$\delta r/N$ by geometric summation. Chain backwards and subtract
$H(p\mid u)\le n-\rho$ since $p$ is the constant term. Then
$$H(\hat p\mid u,p)\ge (N-1)(n-\rho)-\delta r.$$

At $p$ choose independent derivative rows from each block $i$ on
its diagonal columns, numbering $\operatorname{rank}L_i(\alpha)$.
They are jointly independent by triangularity. Complete with $b'$
more rows to derivative rank $s$. Use these components $g_j$ of
$G(p+z)$ completed by linear coordinates $w$ as new coordinates.
Invert through degree $d$ by inverting the linear part and cancelling
each homogeneous error with the same inverse. This is bijective on
ideal inputs since $I^{d+1}=0$. Group terms divisible by $g_j$ to write
$G(p+z)=\sum g_j M_j+\kappa(w)$ through degree $d$.
If $\kappa$ vanishes on fraction $Q^{-t}$ of uniform ideal inputs,
the solution count is $Q^{(N-1)(n-s)-t}$. Comparing with conditional
entropy gives $(N-1)\mathbb E b'+\mathbb E t\le\delta r$.

Extract $e_1\cdots e_d$ at $z=\sum e_i y_i$ with $y_i$ supported on
leg $i$, projecting to the first equation to recover $F$. Each selected
block-$i$ product costs at most $2^{d-i+1}-1$ partitions since $g_j$
uses only that suffix and has no constant. Extra rows cost $N-1$
each. For $\kappa$ on unrestricted ideal inputs fix coefficients above
order one. The extraction is multiaffine in singleton vectors and its
full multilinear part uses singletons alone. By dropping lower terms
and averaging the fixed coefficients, this part has zero probability
at least $Q^{-t}$ since whole vanishing implies extracted vanishing.
Composing with the linear $w$ and projecting preserves the rank
bound $t$. Maximize $P/r=C$ on nonzero maps of these dimensions
(trivial spaces omitted). As $C\ge1$, averaging charges the extras
and residual at most $C\delta r$, proving (3).

### PROVED · Descent and Hermite interpolation

Write $R(s,m)$ for the rank of multiplying $s$ degree-$m$ extension
elements, counting products of base linear forms times output vectors.
Finite extensions exist by splitting $X^{q^m}-X$ by irreducible
quotients. Its distinct roots form a field by Frobenius, containing
the base by the multiplicative group order. Elements of smaller degree
lie in subfields of proper divisor degrees by the dimension tower law.
Each such subfield consists of roots of the corresponding polynomial.
Their total size is bounded by $\sum_{i=1}^{\lfloor m/2\rfloor}q^i<q^m$,
giving a power basis. Extending $F$ by degree $m$ uses $R(d,m)$
copies over the base with linear substitutions, by expanding coefficient
products with one common multiplication formula. Force all copies
zero, giving extended rank $r'\le R(d,m)r/m$. Restricting a partition
formula back and projecting onto base outputs costs at most $m$ per
term by expanding its scalar in a basis. Hence multiply (3) by $R(d,m)$.

Represent inputs by degree-$<m$ polynomials. Recover the product
linearly before reduction from places with total multiplicity times
degree at least $M=s(m-1)+1$ (sum over places). At a degree-$k$
irreducible use the first $h$ coefficients at a root plus a formal
increment. Vanishing forces divisibility by its $h$th power by
separability and conjugacy. Infinity uses reversed polynomials at
zero with declared input degree $m-1$. Thus the degree bound gives
injectivity and a linear left inverse. Layer $h$ at that place costs
$\binom{s+h-2}{h-1}R(s,k)$ by distributing total order $h-1$.
One may always split factors into two groups and multiply their
constant output vectors pairwise, costing $R(l,k)R(s-l,k)$.

Available place counts dominate binary counts $p_1=3$ including
infinity and $kp_k=2^k-\sum_{i\mid k,i<k} i p_i+1$ for $k>1$
by counting full-degree elements. For $q\ge3$ subtracting all smaller
degrees through $\lfloor k/2\rfloor$ leaves at least $2^k$ (check
$k=2,3$ directly, then use $q^k/2$). In particular $kp_k\ge2^{k-1}$
for $k>1$ by the same binary sum, checking $2,3$ separately.

For four factors at degrees $2,3,4,5,6$ use costs $9,34,45,122,170$.
Pair over a quadratic by rank three (two coordinate products and
the product of sums). At degree three use rational lengths $3,2,2$
and one quadratic place. At five use three rational lengths three,
one quadratic and two cubic places. At four and six first pass to
degree two and three respectively, then multiply in a quadratic
extension there by five rational places including infinity, composing
the base formulas. At degree 31 use three rational lengths five, one
quadratic length two, then $2,3,6,9$ simple places in degrees 3 to 6.
This gives length 121 and cost 2720. With $W=1023$ the grid fits
$2^{31}$ and $2720(4+7a+15a^2)/(17-16a^3)<87676$.

### PROVED · All arities

Use $W=1+4d^2N$, $E=\lceil\log(4W^{d-1})\rceil\le8d^2$ by
$\log d\le d-1$. The grid fits. Since $a^{d-1}\le\exp(1/(4N))
\le4N/(4N-1)$, (3) costs $\le3N$ by geometric summation.

Finite recurrence. $V(s,m)$
returns $m$ if $s=1$ or $m=1$. Otherwise take the minimum of $m^s$,
the special costs above when applicable (including $R(2,2)=3$),
all two-group splits at $m$ when $m<50$, and this interpolation cost.
A split at $k$ uses $V(l,k)V(s-l,k)$ for $0<l<s$.

* For $k=1,\ldots,\lceil\log(2M)\rceil$ take the cheapest split,
  also allowing $V(s,k)$ if $k<m$. Multiply by the layer binomial
  for $h=1,\dots,9$ if $k<5$, else $h=1$.
* List each cost $v$ with length $k$ and multiplicity $p_k$.
  Sort by $(v/k,v,k)$ and sum costs until length reaches $M$.
  Layers occur in order. Recursion decreases $(s,m)$ lexicographically.

Check these finite inequalities. Each displayed split policy gives an
independent constructive upper bound on $R$ (no comparison between greedy
totals is needed); the probe certifies the restricted policy
$l\in\{1,2,4,8,16\}\cup\{j\lfloor s/(2j)\rfloor:j\in\{1,2,4,8\}\}$,
discarding invalid indices.

* For $2\le d<256$, $3V(d,E)2^d\le390\cdot9^d$, with multiplier
  one from 128. Ceilings of the maximum ratio to $9^d$ on successive
  ranges starting at $2,8,16,32,64,128$ are bounded by $87,258,390,330,43,1$.
* For $128\le s<256$, $1\le m\le40$,
  $24s\,20^s V(s,m)\le87^s$.

The latter bound for $R$ propagates to all $s\ge128$,
$m\le8+4\lceil\log s\rceil$. For $s\ge256$ take
$k=\lceil\log(2M)\rceil$ and split evenly at $\lceil M/k\rceil$
simple degree-$k$ places. This degree fits both child caps since
$M\le8s^3$ and $\lfloor s/2\rfloor\ge s/3$.
Also $m-1\le4k$ for $m>1$ (if $m-1>4\log s$ then $k>\log s+5$),
so the count is at most $5s\le24\lfloor s/2\rfloor\lceil s/2\rceil/s$,
closing induction. At the root $m=E$, $d\ge256$, the same degree
bound holds. Even $8d^3$ places as a cost bound give
$3R(d,E)/(9/2)^d\le(5d/24)(29/30)^d<1$ by checking 256 and ratios.

**OPEN.** Optimal base. The binary product of $d+1$ scalars has
$P=1$, $r=-\log(1-2^{-d})$.

## 6 · PROVED · Composite spectra and persistent cut loss

Use finite free modules over $\mathbb Z/6$ and subscript reductions
by 2 and 3. The orthogonal idempotents 3 and 4 split all coefficients,
inputs and linear maps independently. For rank by simple tensors
$R_6=\max(R_2,R_3)$ by reduction and padding the shorter list then
lifting paired factors. This holds at every grouped tensor power,
hence also for root limits. These limits exist by submultiplicativity,
writing the exponent as blocks of any fixed length plus bounded
remainder and taking the infimum of block roots. Every normalized
spectral point factors through one reduction. The two scalar idempotents
have prices zero or one by multiplication and sum of prices one since
their direct sum and the unit restrict to each other by componentwise
inclusions and projections. Multiplying by the price-one idempotent
kills the other component. Conversely reduction preserves the axioms.

For partition rank, pad separately per unordered cut. Thus
$\max P_p\le P_6\le P_2+P_3$, and $P_6$ minimizes the sum of cutwise
maximum counts over paired decompositions. Therefore the limsup of
power roots equals the maximum field limsup, and likewise for limits
when both field limits exist. Direct sums satisfy
$P_6(\bigoplus T_i)\ge\sum P_6(T_i)/(780\cdot9^d)$ by summing
the two field analytic ranks, additive by independent zero events,
and applying §5.

### EXACT OBSTRUCTION · The factor two survives every power

Take three legs padded to length $2m^2$. Over two use
$\sum_{i=1}^m\sum_{j=1}^{2m} x_i y_{ij}z_{ij}$, over three exchange
the first two legs. At power $u$ this replaces $m,2m$ in the two
ranges by $M=m^u,L=(2m)^u$. In a binary decomposition with fewer
than $M$ first-leg slices contract that leg by a nonzero short-block
vector killing those slices. A surviving diagonal block has matrix
rank $L$, so at least $L$ other slices are needed. Thus the field
rank is $M$ by coordinate expansion. The ternary argument forces
the second leg instead. A ring list shorter than $2M$ would need
$M$ positions of each type, impossible. Hence $P_6=2M$ exactly,
while all three root limits are $m$.
Also adding the example with its first two legs exchanged costs only
$2m$ by compatible padding and the binary contraction lower bound
on each summand if fewer than $m$ slices of either type occur.
Thus unnormalized direct-sum superadditivity fails.

**OPEN.** This argument leaves general partition root convergence undecided.
