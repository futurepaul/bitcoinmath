# Seam 91X — Local tests for exact quadratic residue circuits

**PROVED.** One phase of any polynomial-size exact real threshold for
the target below has neighbors at every required rank scale. A rank
regularization sufficient for relative fiber estimates has exponential
worst-case cost in output bits. A separate variable-cost comparison
argument gives a square-sum lower bound for arbitrary signed digit
localities, and for binary columns a bound using their whole overlap
distribution. The latter has no matrix hypothesis.

**OPEN.** These conclusions leave unrestricted superlinear middle
size open for each of PARITY, SYM and real THR. All calculations
below are direct. No inverse theorem, regularity black box, oracle,
noise or claim of priority is used.

## 1. Local tests on the Boolean cube — PROVED

Use $n=5h$ independent fair bits in blocks $x,y,z,v,u$. Put
$J(w)=w+1\bmod 2^h$ in little-endian order and
$$
 T=(-1)^{[u=0]+\sum_i J(x)_iJ(y)_iJ(z)_iJ(v)_i}.
$$
This takes linear time by binary carries. Each of $s$ middle bits
tests any residue set of an integer quadratic modulo six. Products
of two literals, arbitrary multiplicities, offsets and either prime
alone are included. SYM reads the count, PARITY its parity, THR an
affine comparison with arbitrary real coefficients. Shift ties to
strict signs on the finite domain. Logs are binary, $e(t)=\exp(2\pi i t)$.

The cost of a phase expansion is its absolute coefficient sum.
Costs add and multiply as upper bounds for sums and products. For
every real cubic or lower degree $P$,
$$
              |\mathbb E T e(P)|\le B=(7/8)^{h/8}.             \tag{1}
$$
Apply Cauchy three times, duplicating $x,y,z$ in turn, keeping the
other variables and previous copies outside each inner average.
The alternating phase difference contains no $v$, since surviving
monomials meet all three duplicated blocks. In the sign, $J(v)$ is
paired over the binary field with the pointwise product of three
independent uniform binary differences of permuted blocks. Averaging
$v$ kills every nonzero product. Survival probability is $(7/8)^h$,
bounding the eighth power.

For a quadratic phase $e(D/6)$ use squarefree coefficients and write
$r(D)$ for maximum mixed matrix rank over either prime on disjoint
row and column coordinates. This is subadditive by testing each
rectangle separately. For any real affine $L$,
$$
        |\mathbb E e(D/6+L)|\le(15/16)^{r(D)/2}\le 2^{-r(D)/32}.
                                                               \tag{2}
$$
Fix outside an invertible witnessing minor. Square by Cauchy,
duplicating rows, then average the columns. Each absolute linear
average is at most $7/8$ unless its difference coefficient vanishes
modulo six, by the six cosines. For any $j$ specified columns the
joint vanishing probability is at most $2^{-j}$. Condition on the
copy and all but $j$ independent pivot bits of the original rows,
then solve at the witnessing prime. Expand the product of
$7/8+[{\rm vanishes}]/8$ and average. Finally $(15/16)^{16}<1/2$.

A factor consists of a tuple $L$ of affine residues (moduli dividing
12 suffice) with formal alphabet size $2^a$, and a tuple $H$ of
binary and ternary quadratics with product alphabet $G$, $|G|=2^d$.
Here $a,d$ can be real. A character of $H$ is a phase modulo six
by lifting. Rank at least $R$ means every nonidentity character has
rank at least $R$. We work on bits throughout. Haar measure on the
whole product of prime fields would give a different input law.

On a product of cycles characters are an orthonormal basis by
geometric summation and counting. Thus a table bounded by one costs
at most the square root of its alphabet size by Cauchy, and a
point indicator costs one. For a set $E$ of affine outputs put
$\mu=\Pr[L\in E]>0$ and let $C_E$ be the character cost of its
indicator. In particular $C_E\le\sqrt{|E|}$, and a conjunction of
coordinate conditions can use the product of their costs. This
includes sets cutting out arcs of prescribed linear characters.
Expanding the two indicators and using (2) gives, for every $y$,
$$
 \left|\,|G|\Pr[H=y\mid L\in E]-1\right|
 \le (|G|-1) C_E\,2^{-R/32}/\mu.                              \tag{3}
$$
For a desired relative error $\epsilon$, the exact sufficient
inequality from this estimate is
$R\ge32\log((|G|-1)C_E/(\epsilon\mu))$ for $|G|>1$.
For singletons of mass $\ge\eta 2^{-a}$, a sufficient rank is
$32(a+d+\log(1/(\eta\epsilon)))$. Lighter atoms have total mass
at most $\eta$. Conditional orthogonality with the target follows
in a different range. Expansion and (1) give
$|\mathbb E T[L\in E][H=y]|\le BC_E$. Thus a monochromatic cell
requires $(1-\epsilon)\mu\le |G|BC_E$ under (3).

For **any** top computing $T$ (in sign encoding) from the factor, even without regularity,
$1\le B2^{(a+d)/2}$ by expansion. Hence $a+d=O(s^\alpha)$,
$0<\alpha<1$, forces $s=\Omega(h^{1/\alpha})$ including PARITY
and SYM. This is a restriction on compression. There is a separate
test for THR that allows very many quadratic coordinates.

Suppose the strict score $U$ computing $T$ ($TU=|U|>0$) has the form
$U=\sum_{j=1}^b f_j(L)\chi_j(H)$ for distinct characters, including
the identity if needed. Only pair differences need rank $\ge R$.
Let $F_j$ be the formal character cost of $f_j$, and assume
$F_j\le A M_j$, $M_j=\mathbb E|f_j(L)|$, $A\ge1$. One can always
zero unused table entries. If each attained affine atom has mass
at least $2^{-q}$ then $A=2^q$ works by adding point indicators.
With $M=\sum M_j>0$,
$$
 M^2/b-2^{-R/32}A^2M^2\le\mathbb E|U|^2
 \le AM\mathbb E|U|=AM\mathbb E TU\le BA^2M^2.                \tag{4}
$$
The left side uses (2) for the cross terms and Cauchy for the
diagonal. Thus $R\ge32\log(2bA^2)$ forces
$h=O(\log(2b)+\log A)$. In particular $b\le 6s+1$,
$q=O(s^\alpha)$ with this rank condition gives the same superlinear
bound without limiting $d$. For distinct pure quadratic characters
with constant amplitudes take $A=1$ and get exponential size.
This applies after collecting identical characters from the gate
expansions whenever the indicated separation holds.

**EXACT OBSTRUCTIONS.** If $|G|>2^n$ even full support is
impossible. This can coexist with linear rank. On $2m$ bits take
$3m$ independent random binary $m$ by $m$ bilinear coefficient
arrays. Each nonempty sum is uniform. A matrix of rank at most $t$
factors through $t$ coordinates, so the probability is at most
$2^{2mt-m^2}$. A union bound with $t=\lfloor m/4\rfloor$ works
for large $m$. Also $\sum_{i=1}^r x_i y_i$ modulo two has rank $r$
and is constant on the affine fiber $x=0$ of mass $2^{-r}$.
On the full cube its bias is exactly
$2^{-r}$ by averaging $y$. These examples separately require linear
dependence on output bits, log inverse fiber mass and log inverse
error in a worst-case relative guarantee, up to constants.

## 2. What the refinement costs — PROVED and EXACT OBSTRUCTIONS

Here are two different specifications. We measure a factor by
its **bits of formal output** $a+d$.
Require exact decoding of all $s\ge1$ original residues, even if the
subsequent top might discard some information.

**Elimination at fixed rank.** Start with at most $2s$ prime
quadratics. If a nonzero combination has rank below $R$ then one
prime component with nonzero coefficient does too. Eliminate one
participating coordinate over that prime, recording enough affine
coordinates to evaluate the combination. The eliminated coordinate
is recovered from the surviving ones and these records. For integer
$R\ge1$ this costs $O(R)$ bits per elimination.

Here are details also giving a useful sparse version of the claim.
At a prime take a largest nonsingular disjoint mixed minor $D_{IJ}$
of size $t$. Record its $2t$ input bits. Off their union the mixed
array has a symmetric completion of rank $\le t$ given by
$D_{iJ}D_{IJ}^{-1}D_{Ij}$, zero for $t=0$. For $i\ne j$ border
the minor and eliminate the border to see the formula. Record the
linear forms against the exceptional bits, at most $2t$ forms, and
the affine remainder. A symmetric matrix of rank $\le t$ is a sum
of at most $3t$ scalar multiples of $vv^T$. Eliminate nonzero
diagonal pivots by congruence or an invertible off-diagonal pair
when all diagonal entries vanish. A cross term uses the outer
square of a sum minus the two squares. Undo the basis changes.
Each resulting mixed part uses one linear form, via its square
divided by two with linear corrections over three, or through
$\binom{v\cdot x}2$ modulo two on ordinary binary lifts, hence a
form modulo four. This takes at most $16(t+1)$ bits at one prime.
Consequently a phase of rank $\le r$ modulo six expands into at
most $2^{32(r+1)}$ affine phases modulo 12 by full table expansion.
For fixed $R$ the construction gives $a\le32sR$, $d\le s\log 6$.
Disjoint sums of $R-1$ binary pairs per score for $R\ge2$ cost
$\Omega(sR)$ affine bits if all quadratic coordinates are removed,
since their combined parity has rank $s(R-1)$ and (2) applies to
each term of the decoded table of cost $\le2^{a/2}$. The displayed elimination can
indeed delete every score here by taking the originals one at a time.

**Sharp fixed-rank cost with auxiliary coordinates.** For exact
decoding under minimum rank $R$ alone, the worst-case minimum of
$a+d$ is $\Theta(s+R)$ over all input lengths. Take
$m=\lceil4R+2\sqrt{s}\rceil$. If $n<2m$, record the input.
Otherwise choose two disjoint $m$-bit blocks. At each prime $p$
add independent uniform bilinears on the blocks to the $s$ original
components. For each nonzero coefficient vector the shifted mixed
array is uniform. As in Section 1 the union bound for rank below
$R$ is at most $p^{s+2m(R-1)-m^2}<1$ at each prime. Choose the
two families separately and record the $2m$ bits to undo the shifts.
Even identically zero scores can be encoded this way with all new
scores constant on each affine fiber.

For the converse $s$ independent bits force $s$ output bits.
Separately for $R\ge2$ use a binary matching of size $r=\lfloor R/2\rfloor$.
Pair its sign with its exact decoded sign, extended arbitrarily by
signs off the image. Every character in the expansion after pairing
has rank at least $\min(r,R-r)=r$ before affine shifts, by the
triangle inequality including the identity case. By (2),
$1\le2^{(a+d)/2-r/32}$. This proves the other lower bound.

**Adaptive rank.** Fix the concrete requirement
$$
 R(a,d)=\left\lceil512(a+d+\log(2s))\right\rceil.              \tag{5}
$$
It more than suffices in (3) for $\eta=\epsilon=1/(2s)$.
Worst-case necessary and sufficient total output bits are
$2^{\Theta(s)}$ for this requirement, with the input length free.
Indeed recompute (5) before each elimination. At most $2s$ times
one adds at most $16R(a,d)$ bits, with $d\le s\log 6$ throughout.
Iteration gives $2^{O(s)}$. This bound requires no regularity
assumption on the original family.

For the converse put $\ell=\lceil\log(2s)\rceil$. Use $s$ binary
scores $Q_i$ summing $r_i=2^{i-1}\ell$ disjoint pair products
modulo two, disjoint also across scores. Consider **any** factor
with (5) and arbitrary exact decoders. Whenever $r_i\le R/2$,
expand the decoded sign in $H$ and average out the formal $H$
coordinate, giving a real contraction $g_i(L)$ in $[-1,1]$.
Pair the original sign with the decoded expression. Every discarded
term has mixed rank at least $R-r_i$ after multiplication by the
sign, before its affine shift. Thus
$$
  \mathbb E (-1)^{Q_i}g_i(L)
  \ge1-2^{(a+d)/2-R/64}\ge1-(2s)^{-8}.
$$
If this applies through $i$, multiplying the contractions gives
correlation at least $1-i(2s)^{-8}\ge1/2$ with the joint parity by
telescoping. Its rank is exactly $S_i=\sum_{j\le i}r_j$ by the
disjoint matching (one possible crossing per edge). Hence by (2)
$$
                  1/2\le 2^{a/2-S_i/32},
       \qquad a\ge S_i/16-2.                                 \tag{6}
$$
The first score qualifies. Given (6), $R/2\ge256(a+\log(2s))$
is at least $r_{i+1}=S_i+\ell$. For $S_i\ge64$ use
$a\ge S_i/32$ and otherwise use $\ell\le S_i$. Induction proves
the exponential lower bound even for nonlinear decoding. Binary
scores can be lifted as residues $3Q_i$.

This exponential order concerns (5) specifically. For $n=O(s)$ one
can just record all input bits. Such a factor can already encode
every target. In particular a bound for an inverse problem about
one function would need a further simultaneous refinement argument
to give the desired gate lower bound by this route.

## 3. Center isolation at unequal radii — PROVED

Expand a real THR score $U$ computing $T$ ($TU=|U|>0$) into $m\le6s+1$ quadratic phases including
the cut, ignoring zero terms. Distances are $r(Q_i-Q_j)$ on their
modulo-six exponents. For any partition take one center per part,
and write $U=\sum_j e(Q_j/6)f_j$ with the centers now indexed by $j$.
If a part has radius $t_j$, then $f_j$ is a sum of at most
$K_j=m2^{32(t_j+1)}$ affine phases by Section 2. One may use
the distinct count after collection, with minimum budget one.

For such a sum of at most $K$ terms on at most $n$ bits there is
an affine expansion of cost at most
$$
 A(K)\mathbb E|f|,\qquad
 A(K)=(2n+1)^{\lceil\log_{12/11} K\rceil}.                    \tag{7}
$$
Divide by a phase with a modal coefficient separately on each bit.
In the resulting $g$, each difference $g_i=g|_{x_i=1}-g|_{x_i=0}$
has at most $11K/12$ terms. Its mean magnitude is at most twice
the original one. For independent uniform $z$ telescope
$$
 g(x)=\mathbb E_z g(z)+
       \sum_i\mathbb E_z (x_i-z_i)g_i(x_{<i},z_{>i}).
$$
For fixed $z$, restriction does not increase expansion cost and
$x_i-z_i$ costs one by the binary character. Induction with a single
term as base gives (7) after restoring the phase. Zero sums use the
empty expansion.

Set $A_j=A(K_j)$, $A=\max A_j$, $M_j=\mathbb E|f_j|$,
$M=\sum M_j$. For $b$ parts join two centers when their distance
is at most $32\log(2bA_iA_j)$. For the isolated set $I$,
$$
 \sum_{j\in I} M_j^2
 \le B\left(\sum_j A_jM_j\right)^2+M^2/(2b)
 \le (BA^2+1/(2b))M^2.                                      \tag{8}
$$
Indeed retain the whole nonisolated sum as one nonnegative square.
All other off-diagonal inner products are bounded in magnitude by
$M_iM_j/(2b)$ using (2) and (7). Bound the total square above as
in (4). With the common larger edge threshold $64\log(2bA^2)$
the proposed isolation inequality follows as well. In particular
if $2bBA^2<1$, all centers cannot be isolated. Tiny coefficients
or exact cancellations within parts need no exclusions.

**One common pivot.** For every fixed $C_0$, $s\le n^{C_0}$,
and all sufficiently large $n$, there are constants $c,C>0$
depending only on $C_0$ such that a **single** phase $i$ satisfies
for every integer $0\le t\le cn/\log n$
$$
        t< r(Q_i-Q_j)\le C(t+\log n)\log n                    \tag{9}
$$
for some $j$ depending on $t$. To prove this let
$A_t=A(m2^{32(t+1)})$. If every pivot has an empty such annulus,
choose one witnessing radius per pivot. Process in decreasing
radius, selecting its closed ball if the pivot is still uncovered.
The upper endpoint can be taken at least
$\max(3t,32\log(2m A_t^2))$ by (7). A later selected center is
outside the earlier ball, hence beyond this upper endpoint, so
their balls are disjoint by the triangle inequality. They cover
all terms. For small enough $c$, $2mB A_t^2<1$ throughout since
$\log A_t=O_{C_0}((t+\log n)\log n)$. Every selected center is
isolated, contradicting (8). This proves (9). Starting at
$\lceil\log n\rceil$ and rounding each upper endpoint up for the
next radius forces $\Omega(\log n/\log\log n)$ distinct neighbors
of the same pivot. Any polynomial-size family lacking such a pivot
is excluded, without requiring a common missing scale.

**EXACT OBSTRUCTIONS.** The pivot requirement alone permits even
a list of prefix sums on one matching with zero pivot and
geometrically increasing sizes $1,2,4,\ldots$ up to the largest
power below $n/2$. Also a nearest-center tie gives no automatic
dictionary saving. Use disjoint binary matchings $P,Q$ of $2t$
edges each and private disjoint $t$-edge matchings $E_i$. Centers
$0,P+Q$ have distance $4t$. Each $P+E_i$ is at distance $3t$
from both. After either assignment the residual is $P+E_i$ or
$Q+E_i$. In the binary linear character expansion a pair sign
$(-1)^{xy}$ has all four coefficients nonzero by direct summation.
Thus each residual has $4^{2t}(4^t-1)$ frequencies involving its
private bits, disjoint across $i$. Even allowing arbitrary real
affine phases, a single residual needs at least $2^{3t}$ terms by
flattening across the matching. The matrix is a tensor product
of invertible two-by-two sign matrices, whereas each affine phase
has rank one. The disjoint support count concerns Walsh expansions.

## 4. A tensor obstruction beyond single cuts — EXACT OBSTRUCTION

Fix four parties of $h$ bits each, $N=2^h$. A tensor price here
is a finite nonnegative functional subadditive under addition and
nonincreasing under separate linear maps on the four legs, including
singular maps. It need not be multiplicative, symmetric or computed
from a flattening. Let $P$ be the maximum price of one **zero-one**
quadratic residue gate on these parties. We show the target price is at most a constant times $P$ (hence a bounded ratio whenever $P>0$). Use real scalars for
real sums or binary scalars for XOR sums. Scalar factors can be
absorbed in a leg. Fix $u$ for the four-party test of $T$.

Write $\Delta_N=\sum_x e_x^{\otimes4}$ for the diagonal in the
coordinate basis. Over the reals the star
$$
             (-1)^{x\cdot(y+z+v)}
$$
is the difference of two legal gates. Its three outer matrices
are copies of $((-1)^{x\cdot y})_{x,y}$, invertible by character
orthogonality. Applying their inverses in the appropriate orientation
gives $\Delta_N$. More explicitly the tensor is the sum over $x$
of $e_x$ tensored with three copies of row $x$ of this matrix.
Every sum of at most $N$ pure tensors is a local image of the
diagonal, by mapping the basis vectors to its factors. Its price
is therefore at most $2P$.

Over the binary field use a primitive cube root $\omega$ in the
quadratic extension obtained from $X^2+X+1$ (no binary root).
The ternary star $\omega^{x\cdot(y+z+v)}$ is a linear combination
of three gates. Its outer matrix is the $h$-fold tensor power of
the invertible matrix with rows $(1,1),(1,\omega)$. To get back
to base-field prices use the following descent rule. If a base
tensor is obtained by applying four extension matrices to a base
tensor over an extension of dimension $e$, expand each matrix
in a fixed basis containing one and project the answer onto the
coefficient of one. This costs at most $e^4$ base local images.
The rule applies termwise to a sum with base-valued **total**.
Thus the binary price of $\Delta_N$ is at most $3\cdot2^4 P$.

With $u$ fixed the real sign $T$ is, up to sign and independent
permutations, the tensor power of $1-2xy zv$ on four single bits,
a sum of two pure tensors per copy. Its binary output bit is a
constant plus $h$ pure tensors, and $h+1\le N$. The preceding
bounds apply. For any residue table of $\sum_i x_i y_i z_i v_i$
modulo five with base-field values, expand in five characters.
Each character is the tensor power of
$1+(\zeta^j-1)xyzv$ for a primitive fifth root $\zeta$. It has
at most $N$ pure summands over the extension. Use the complex
numbers for reals. In characteristic two take the quotient by an
irreducible factor of $1+X+\cdots+X^4$ (one is not a root),
of dimension at most four. Geometric inversion works since five
is invertible. Descent now bounds the price by
$5\cdot4^4$ times that of $\Delta_N$, independently of $h$.
The rank decomposition also holds directly for powers of a single
character kernel over its splitting field.

For strict thresholds one could take the infimum price of a real
matrix or tensor with the correct signs. The sign tensor itself
already gives the same ceiling. These are obstructions to charging
by a maximum per gate under the stated axioms. The local maps can
be computationally costly. Nothing here simulates them by gates,
bounds an arbitrary SYM by an additive sum, or excludes prices that
charge for the local maps themselves.

## 5. Unequal-cost escape filters — PROVED

Suppose the first nonzero in an ordered list of symbols
$a_j\in\{0,1,-1\}$ always exists and gives $T$. Each symbol is a
table on at most $k_j\ge1$ middle bits, with unbounded overlap
between tables. In fact the following proofs only need the relevant
tables $a_j,a_j^2,1-a_j^2$ to cost at most $6^{k_j/2}$ in phases of
degree at most three. This holds by character expansion on their
scores. Take integral charges, rounding up if necessary.

**Product proof.** Partition into $g$ nonempty classes of sizes
$p_i$ with upper charges $K_i$. They can be dyadic. Put
$t_{ij}=\sum_{l<j,\ l\text{ in }i} a_l^2$. For the least odd
$m_i\ge2\sqrt{p_i}$ use
$$
 R_i(z)=\frac1{m_i}\sum_{r=0}^{(m_i-1)/2}
 (-1)^r {m_i\choose 2r+1} z^r(1-z)^{(m_i-1)/2-r}.
$$
This is one at zero and equals
$\sin(m_i\arcsin\sqrt z)/(m_i\sqrt z)$ for $0<z\le1$ by binomial
expansion. Use the witness
$$
      \sum_j a_j\prod_i R_i(t_{ij}/p_i)^{4a}.
$$
The proposed $a=\lceil\log(2g)\rceil$ works. In fact take $a=1$.
For each positive count $t_i=t_{ij}$ the fourth power is at most
$1/(16t_i^2)$. Since $4uv\ge u+v$ for positive integers,
$\prod_{t_i>0}4t_i\ge4\sum t_i$ when the sum is positive.
Thus the tail after the winning symbol costs at most
$\sum_{t\ge1}1/(16t^2)\le1/8$ by integral comparison, as the total
earlier count at nonzeros runs through consecutive integers. The winner has
multiplier one. Each $R_i$ has absolute coefficient sum at most
$4^{m_i}$ by expansion, and $t_{ij}/p_i$ costs at most
$6^{K_i/2}$ by averaging. Taking logs of the expansion cost gives
$O(a\sum K_i\sqrt{p_i})$, including the leading symbol and sum
over positions since $\log(2\sum p_i)=O(\sum\sqrt{p_i})$.
Pair with (1) to get $h=O(\sum_i K_i\sqrt{p_i})$.

**A sharper bound without classes.** We prove
$$
                 h=O(W),\qquad W^2=\sum_j k_j^2.          \tag{10}
$$
We give the filter explicitly to control both its degree and its
coefficient sum after substitution. Use a star of paths from root
$o$, one path of length $k_i$ per symbol, each edge on it of
conductance $k_i$. Give $o$ mass $4W^2$ and each nonroot vertex
on path $i$ mass $2k_i$. Form transition matrix $P$ by dividing
each incident conductance by the mass at the departure vertex
and using holding probability for the remainder. Row sums are one
and detailed balance makes $P$ self-adjoint in the mass inner
product. Its spectrum lies in $[-1,1]$ by the maximum coordinate
of an eigenvector. For position $j$ mark the tips $i<j$ with
$a_i^2=1$ and take the submatrix $D$ on surviving vertices. The
same statements hold with row sums at most one.

For $m=\lceil8W\rceil$ put
$$
 F_m(x)=\frac{1-T_m(x)}{m^2(1-x)}
 =\frac1m+\frac2{m^2}\sum_{l=1}^{m-1}(m-l)T_l(x),
 \qquad T_l(\cos\theta)=\cos(l\theta).
$$
The identity follows by squaring the modulus of a geometric sum.
This polynomial is nonnegative on the spectrum, equals one at one
and is at most $2/(m^2(1-x))$ below one. With no marks,
$b=(F_m(P))_{oo}\ge 2/3$ from the constant eigenvector, since
the root has this fraction of total mass. A diagonal entry is
the quadratic form at the normalized coordinate vector.

With $t>0$ marks, $I-D$ is positive definite. Its mass quadratic
form sums conductance times squared differences with zero values
at marks, so a null vector vanishes by connectivity. Moreover
$$
                    ((I-D)^{-1})_{oo}=4W^2/t.
$$
Indeed solve $(I-D)f=1_o$. Along unmarked paths $f$ is constant
by the tip equation and along marked ones it interpolates linearly
to zero at the tip. Each marked branch contributes $f(o)$ to the
root equation multiplied by root mass. Thus by spectral expansion
$$
             0\le (F_m(D))_{oo}/b\le 12W^2/(m^2t)\le3/(16t).
$$
Use the square of this normalized entry as multiplier on $a_j$
and sum over $j$. It is exactly one at the winner. The tail is
bounded by $2(3/16)^2<1/8$.

For cost, $(D^l)_{oo}$ sums the original probabilities of
length-$l$ return paths times a product of $1-a_i^2$ over distinct
earlier tips visited. Traversing a branch to its tip takes $k_i$
steps on its own edges. Therefore the sum of charges for the
product is at most $l$. The probabilities total at most one, so
this entry costs at most $6^{l/2}$. The recurrence
$T_{l+1}=2xT_l-T_{l-1}$ starting at $1,x$ bounds the coefficient
sum by $3^l$. The displayed mixture has nonnegative weights summing
to one. Hence each normalized entry costs at most
$(3/2)(3\sqrt6)^m$. Squaring, multiplying by $a_j$ and adding at
most $W^2$ positions costs $2^{O(W)}$. Equation (1) proves (10).
For $p_i=4^{g-i}$ and $K_i=2^i$ constant within classes this saves
a factor $\sqrt g$ over the product estimate. If $u_0$ middle bits (or input bits, or any controls whose branch indicators have degree-$\le3$ phase cost $\le6^{u_0/2}$) select different lists, each correct on its selected branch, sum the witnesses multiplied by their branch indicators. Only one is active and total cost increases by
at most $(2\sqrt6)^{u_0}$ over the maximum. Add $u_0$ to (10).

## 6. Carry boundaries, heavy columns and scope — PROVED / OPEN

Consider any integer representative computing $T$ on attained middle strings,
sign positive at zero. Real THR always admits one by moving ties,
approximating within the positive finite margin and clearing
denominators. The following bounds concern the parameters of each
such representation. With most significant digit first let
$P_0=0$, $P_j=B_j P_{j-1}+D_j$ for $1\le j\le p$ and require
integer digits and radices and nonnegative integral carry bounds
$c_0,\ldots,c_p$ with
$$
 B_j>2c_j,\qquad |D_j|+c_j\le B_j c_{j-1}.
$$
The tentative prefix $\widehat P_j$ is the unique representative
of $D_j\bmod B_j$ in $[-c_j,c_j]$, or zero if missing. Start at
zero. Test $B_j\widehat P_{j-1}+D_j$, emitting zero inside this
interval and the sign outside. Append the sign of $\widehat P_p$.
Up to the first escape tentative values equal actual prefixes
by induction, and $P_{j-1}>c_{j-1}$ forces $P_j>c_j$, likewise
for the negative side. The first nonzero therefore decides.
If digit $j$ uses $v_j$ bits the support bound is
$v_{j-1}+v_j$ with $v_0=v_{p+1}=0$, including the appended test.
Delete constant zeros and truncate after the first constant
nonzero. Only one charge of one for a constant is necessary.
Since $\sum_{j=1}^{p+1}(v_{j-1}+v_j)^2\le4\sum_{j=1}^p v_j^2$,
(10) gives $h^2=O(1+\sum_j v_j^2)$.

**Binary columns of arbitrary span.** At position $l\ge0$ allow
$d_l$ signed unit occurrences of bits or complements and one
additional signed constant digit. Multiplicities count. Use any
finite span with zero padding. We claim
$$
         h^2=O\left(1+\sum_l d_l^2\log(2+d_l)\right).         \tag{11}
$$
At the boundary below column $l$ take
$c(l)=\lceil\sum_{i<l}(1+d_i)2^{i-l}\rceil$ with $i\ge0$.
Build blocks from the bottom, starting at $l=0$, of width
$w=\max(1,\lceil\log(2c(l)+1)\rceil)$.
Pad the last block to its full width. Read blocks in reverse order,
with radix $2^w$ and bounds $c(l+w),c(l)$ before and after.
The second carry inequality follows because $2^wc(l+w)$ is an
integer at least the block's integer absolute digit budget plus
the unrounded suffix budget, hence at least their rounded sum.

Only occupied blocks (some $d_i>0$) contribute to $\sum v_j^2$.
In one such block the square of total occurrences is at most
$w\sum d_i^2$. For $d_i\ge2^{w/2}$ charge this summand to
$2d_i^2\log(2+d_i)$. All smaller entries together cost at most
$w^2 2^w=O(1+c(l)^2)$ by the width choice and boundedness of
$w^2 2^{-w}$. Since $c(l)\le2+\sum_{i<l}d_i2^{i-l}$,
Cauchy with geometric weights bounds its square by
$8+2\sum_{i<l}d_i^2 2^{i-l}$. Summing over occupied starts costs
$O(\sum d_i^2)$ by geometric summation and their number. This
proves (11) with no dependence on gaps or constant-only columns.

For example sort the nonzero overlaps in decreasing order and
suppose $d_{(j)}\le C(s/j)^\beta$ on $O(s)$ occupied columns,
with fixed $C$ and $0\le\beta<1$. Splitting into dyadic ranges
of $j$ gives
$$
 s=\begin{cases}
 \Omega(h^2)&\beta<1/2,\\
 \Omega(h^2/\log^2(2h))&\beta=1/2,\\
 \Omega((h^2/\log(2h))^{1/(2\beta)})&1/2<\beta<1 .
 \end{cases}
$$
Indeed for $j\asymp s2^{-l}$ the sum is bounded per scale by
$O(s(1+l)2^{(2\beta-1)l})$, up to $l=O(1)+\log s$.
Here $j>s$ contributes $O(s)$ in total. For inversion assume $s<h^2$. For another profile take
$\Theta(s^{1/3})$ columns of overlap $\Theta(s^{2/3})$ among
$\Theta(s)$ unit columns. The maximum-only estimate
$h=O(d_{\max}\sqrt{s\log(2+d_{\max})})$ allows linear size.
Deleting all heavy incidences by branching can cost $\Theta(s)$
controls for disjoint supports. Directly (11) forces
$s=\Omega(h^{6/5}/\log^{3/5}(2h))$ for this profile.
Exponents and the cut may be arbitrarily large.

**OPEN.** Dense weight representations can make (11) vacuous
already at linear size. The regularity bound prices the whole
tuple, (8) permits nonisolated mass and the tensor argument has
specific monotonicity hypotheses. None settles unrestricted
noiseless superlinear size on a polynomial-time target.

**Finite scope.** The probe checks (2) on all 1,296 two-by-two
mixed arrays modulo six with all 36 shifts on one row and one column
variable. It tests small completion, interval packing, private
Walsh supports, the two-bit ternary star and fifth-root expansion.
The product tests reach class size 64. Five path lists give 124
nonzero sign lists, with exact Green equations and polynomial
recurrences. Binary checks cover 50,625 signed four-column examples
and 240 further examples with gaps up to 512. The asymptotic
claims rest on the proofs.
