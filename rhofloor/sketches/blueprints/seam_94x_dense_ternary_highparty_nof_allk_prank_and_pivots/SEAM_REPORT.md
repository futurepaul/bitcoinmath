# 94X · Six loops on composite circuits, rank and NOF

Logs are binary unless subscripted; samples independent uniform unless
stated. Write $e(t)=\exp(2\pi i t)$, $\omega=e(1/3)$,
$[z=0\bmod m]=m^{-1}\sum_{j<m}e(jz/m)$ (geometric sum, indices from 0).
Cost means absolute coefficient sum. No priority claims.

## 1 · EXACT OBSTRUCTION · A connected family defeats every graph test

In 93X let $r$ be max mixed-matrix rank of a quadratic on disjoint row/column sets over either prime dividing 6;
distance is $\min_H r(Q-Q'-H)$ with mixed edges of $H$ in the graph (integer pseudometric by rank subadditivity). A $D$-degenerate graph has an order with $\le D$ earlier neighbors per vertex, hence $\le Dv$ edges on $v$ vertices.

For $n\ge2$ use two $b=\lfloor n/2\rfloor$ bit blocks. Include zero and all
$$
 Q_{s,j}=3\sum_{i=0}^{j-1}x_i y_{(i+s)\bmod b},\qquad
 0\le s<b,\quad 1\le j\le b .
$$
These are legal quadratic MOD-six tests with signs $e(Q/6)$.
For **every** graph with $D\le b/4$, **every** family member as center reaches each
integer distance through $\lceil b/(8(8D+1))\rceil$.

Indeed some full shift meets at most $2D$ graph edges by averaging the
disjoint matchings. At least $b/2$ diagonal positions survive. Join two
such positions if a cross entry in either direction could be edited.
There are at most $2bD$ conflicts. On $v$ positions with $m$ conflicts
there is an independent set of size $\ge v^2/(v+2m)$ by taking vertices
earliest among their closed neighbors in random order and using Cauchy.
The corresponding binary identity minor survives every correction. Thus
the diameter is at least $b/(2(1+8D))$. Every center is at least half
this distance from some endpoint. Paths through zero changing one edge
at a time have steps at most one, so cannot skip an integer.

In particular this supplies $t+1$ throughout $0\le t\le cn/a$ in
93X (4)'s annulus condition, $a=12^{D+1}(D+\log(2n))$, for small absolute $c$ and large
$n$ (distance check itself needs neither $n=5h$ nor $a\log(2mnq)\le cn$). The upper bound
$Ka(t+\log(2mnq))$ is automatic for $K,m,q\ge1$. Even the phases are
linearly independent. In a dependence fix $x$ to the last unit
vector. Full shifts give distinct column signs and all shorter prefixes
give constants. Thus all full-shift coefficients vanish. Now take a
longest remaining nonzero prefix of length $j>0$. The Walsh coefficient
on all its row and column signs is $(-1/2)^j$ by the two-bit identity
$(-1)^{xy}=(1+(-1)^x+(-1)^y-(-1)^{x+y})/2$. No other prefix of
length at most $j$ has this support since a nonempty proper cyclic
column interval determines its start. This eliminates all prefixes
and then the constant.

**OPEN.** An unrestricted threshold lower bound. This obstruction is to
the distance test alone.

## 2 · PROVED · Dense ternary quadratics with the lattice differential

For a quadratic bit $q$ let $R$ be the binary rank of its polar matrix
(mixed coefficients, symmetric with zero diagonal), and $b$ its largest
disjoint rectangle rank. Let $A$ be **any** ternary quadratic in the same
bits. For Boolean $C$ computed at depth $H$, size including inputs
$\le2^\ell$ ($\ell\ge2$ integral), allow unbounded AND/OR, NOT,
arbitrary gates of fan-in $\le u$, and Boolean input functions that are
integer Walsh sums divided by $2^{w_0}$, integral $w_0\ge1$.
Set $w=w_0\max(16\ell^2,u)^H$ and $M=\max(\sqrt b,R^{1/4})$.
Then for integral $t\ge1$,
$$
 |\mathbb E(-1)^{q+C}\omega^A|
 \le 2^{1-t/8}+O(2^{-\Omega(M/(tw+1)^2)}).                 \tag{1}
$$
In particular an adaptive depth-$s$ tree of integer quadratic MOD-6
queries (paths refined to full residue answers, $\le6^s$ paths) with such leaves has sign correlation against IP $\le6^s$ times (1) using uniform lower bounds on $M$ for IP plus each path's binary part. Each refined path indicator has cost 1; characters split via $1/6=1/2-1/3$. Invertible binary affine coordinates may vary per character with $A$ quadratic there. For pure ternary queries on
$m$-pair IP $\sum x_i y_i\bmod2$ ($m\ge2$), $M=\sqrt m$ in raw bits. Taking $t$ of order $(M/w^2)^{1/3}$ when
large gives stretched exponential decay up to small constant times that
many queries. Ternary rank and density are unrestricted.

### Pairing inside ternary fibers

On $l$ bits, with $h$ ternary linear observations, one can pair points
within fibers to flip a specified parity of weight $a$, except for
fraction $\le3^h(\sqrt3/2)^a$. Match opposite signs maximally and sum
absolute signed masses by fiber. Expand each fiber at cost one. Each
parity coordinate contributes modulus $|1-\omega^j|/2\le\sqrt3/2$.
Alternatively on $l$ bits with an invertible binary matrix $B$, pair
greedily within fibers whenever the two images under $B$ differ in
at least $l/8$ places. Leftovers in each fiber fit in a ball of radius
$l/8$ about any leftover, so total exceptional fraction is at most
$3^h 2^{l/8}(3/4)^l$ by weighting distances by $2^{-j}$.

A pair of strings gives one free binary parameter. On disjoint supports
this is both binary affine and ordinary affine (each bit is fixed, the
parameter or its complement). For each previous parameter require that
its interaction with the new block in $A$ take equal values at paired
points, one linear observation. Thus $A$ ends affine on all free bits.
Blocks are chosen using only exposed cells, leaving unused bits fair.
Singletons fix bits. We show that except for mass $2^{-\Omega(k)}$
we retain polar rank $\Omega(k)$ whenever either
$b\ge4096 k^2$ or $R\ge 10^{11}k^4$, for integers $k\ge1$.

In the first case run $k$ trials. Maintain the Schur complement on
unused bits after successful pairs of parameters (rank bookkeeping
only). In the original witnessing rectangle, each trial deletes at most
$2l$ indices and changes rank by at most another two from the update,
$l=1024k$. Thus a disjoint invertible $l$ by $l$ submatrix always
remains. Pair on its rows by the image rule (map to column pairings).
On success pair on the columns to flip that image parity, also observing
the new row interaction in $A$. There are at most $2k$ observations per
step, and each failure fraction is below $1/8$ by the displayed bounds.
Fix both blocks pointwise if either fails. Success contributes an
invertible alternating pair. Indeed eliminating a nonsingular block $P$
in $\left(\begin{smallmatrix}P&U\\U^t&V\end{smallmatrix}\right)$
leaves $V-U^tP^{-1}U$ by row and column subtraction. Restricting the
remaining variables commutes with this update. Final rank is twice
the number of successes after fixing unused bits.

Otherwise take a maximum disjoint minor $B_{IJ}$ of the polar matrix $B$.
Outside $I\cup J$ the matrix equals a diagonal plus a matrix of rank
$\le b$ since off diagonal $B_{ij}=B_{iJ}B_{IJ}^{-1}B_{Ij}$ by bordering
(use zero for the empty minor). Thus the diagonal has at least $R-5b$
ones, deletion costing at most $4b$. Run $m=4(4096k^2+k)$ trials on
disjoint groups of $64m$ such ones, possible by the bound on $R$.
Pair to flip total parity with at most $m$ observations, failure below
$1/8$. On surviving directions the diagonal becomes identity by odd
weight and disjointness, so rank is at least successes minus $b$.
In either procedure, for $j$ trials with conditional failure at most
$1/4$, the mass below $j/2$ successes is at most
$2^{-j/2}(5/4)^j$ by iterating the moment of two to the failure count.

Finally remove the affine ternary twist. While current polar rank
exceeds 36, discard for selection the coefficient classes of size
below seven (at most 18 bits). Two disjoint triples, each internally
monochromatic, pair to one. Otherwise each eligible triple pairs to
zero with every retained coordinate outside it, since triples span
on four or more indices (differences give all even vectors and a triple
is odd). Spanning again with triples avoiding a fixed index kills
every retained off-diagonal entry, impossible by rank. On both triples
keep the line $000,111$ if both lie on it, else fix all six bits.
This has success probability $1/16$, keeps the twist constant on free
directions and costs at most 14 rank per step including Schur update.
Run a fixed linear number of steps in the starting rank. For $j$ steps
and $a$ successes, $\mathbb E2^{-a}=(31/32)^j$, hence the mass below
$j/64$ successes is exponentially small. Fix leftovers. This proves a
partition into constant-twist flats of rank $\Omega(M)$ except for
exponentially small mass, taking the largest available $k$ (bounded
$M$ is harmless).

### Equality on each flat

Here are details of the 93X engine to make (1) independent of prior
results. For $P$ an integer Walsh sum divided by $2^v$ ($v\ge0$ integral)
and polar rank $2a$, we have
$$
 2\Pr[P=q]-1\le 2^{-\lfloor a/L\rfloor},\qquad L=64(v+1)^2 .
$$
Split off pairs of directions pairing to one, recursing on their
orthogonal complement. Translate away paired linear terms, fix radical
bits and complement both outputs if needed. Affine substitutions preserve
Walsh budgets. Make $\lfloor a/L\rfloor$ blocks of at least $L$ pairs
(the zero-block case is trivial).

In the integral Walsh lattice on a pair with signs $X,Y$ use the
unimodular basis $1,2J=1+X+Y-XY,1+X,1+Y$, $J=(-1)^{xy}$.
Multiplication by $J$ interchanges the first two with factors $1/2,2$
and fixes the others. Tensor within a block. Its sign $J_i$ takes
$u$ to $2^{-\delta}\bar u$ swapping first and second choices, with
$\delta$ first count minus second. Choose representatives $\delta\ge0$.
For block bit $q_i$ put $e_0=(1-q_i)u,e_1=q_i u$. These give projection
bases omitting zeros, since $\bar u=2^\delta(e_0-e_1)$ and fixed
orbits have only side zero. The original lattice intersected with
side one has basis $2^{1+\delta}e_1$ by cancellation on side zero.

Put $c=2^{v+1}$. Add $c^{-2}$ times this intersection to the sum of
projections, obtaining lattice with basis $e_0$ and
$2^{-\max(0,2v+1-\delta)}e_1$. Integral Walsh multipliers preserve it
by the ring property and preservation of sides. So does
$d_i:e_0\mapsto e_1\mapsto0$, anticommuting with $J_i$.
For integral multiplier $p$, $[d_i,p]$ maps into $c^2$ times the lattice.
Indeed on side zero subtract $p(z+d_i z)$ from $pz+d_i(pz)$, original
lattice elements with identical zero side. On side one it vanishes.
Modulo two a pair survives if $\delta\ge2v+1$. On $l$ pairs before
choosing representatives the fraction at signed count $j$ is
$4^{-l}\binom{2l}{l+j}$ by expansion, at most $1/\sqrt{l+1}$ by
induction on the central coefficient. Thus at most
$(4v+3)/\sqrt{L+1}\le1/2$ remain unpaired.

Tensor these lattices and set $J=\prod J_i$, $d=\sum_i J_1\cdots
J_{i-1}d_i$. Then $d^2=0,dJ=-Jd$ by cancellation and the commutator
inclusion persists by testing products. Modulo two each summand with
a surviving pair has half rank since reversing one such pair gives
$dS+Sd=1$, hence kernel equals image. For $G=1+d/c$,
$GpG^{-1}=p+[d,p]/c+d[d,p]/c^2$ preserves the lattice. Therefore
$cG(q-P)G^{-1}=cq+Jd-2G(2^vP)G^{-1}$ reduces to $Jd$.
Rational rank counts errors and dominates reduced rank by minors.

Approximate OR by $1-\prod(1-\sum_{i\in Z}z_i)$ with $8\ell$
independent subsets at each inclusion rate $2^{-j}$, $1\le j\le\ell+1$.
For $s>0$ true inputs some rate $p$ has $1/2\le sp<1$, so exactly
one hit has probability $sp(1-p)^{s-1}\ge1/(2\exp(1))>1/6$. Zero is exact.
Complement for AND and interpolate bounded gates by integer point
indicators. Union at true gate inputs gives pointwise error $\le2^{-\ell}$
and budget $w$ since multiplication adds budgets. Multilinearly
interpolate strict majority on $t$ independent copies. Fixing a correct
strict majority makes this constant even at arbitrary remaining inputs
by multilinear uniqueness. Error is at most $2^{-t/2}(5/4)^t\le2^{-t/8}$
by the failure moment. Average to fix a budget-$tw$ approximant on each
flat. The equality bound on it and its complement gives (1) after
averaging, since a mistaken approximant costs at most one agreement.

## 3 · PROVED · High-party NOF with path-dependent algebraic restrictions

In number on the forehead (NOF), player $j$ sees all but leg $j$.
Give each of $k\ge2$ players an $n$-bit leg. Let
$b=\lceil\log(4k)\rceil$, $m=\lfloor n/b\rfloor$. Embed successive $b$-bit
words $X_{ji}$ (leg $j$, position $i$) in a basis of $K=\mathbb F_{3^b}$
as vectors of bits. Ignore leftovers. For nonzero linear
$\lambda:K\to\mathbb F_3$ output
$$
 Y=\sum_{i=1}^m\lambda(\prod_{j=1}^k X_{ji}) .
$$
Finite extensions used here and below exist since in a splitting field
(adjoin roots by successive irreducible quotients) the $q^a$ distinct
roots of $z^{q^a}-z$ are closed under field operations by Frobenius and
contain the base field since each nonzero base element permutes its
nonzero elements by multiplication, hence has $(q-1)$st power one. Thus dimension is $a$.

Fix randomness and uniform $0\le h<k$ across paths/coins. Per path pick an anchor leg
and $\le h$ distinguished legs. Each sent bit as a node function is an XOR of arbitrary functions each missing some distinguished leg, plus a degree-$\le d$ $\mathbb F_2$-polynomial in anchor bits with arbitrary other-leg coefficients (full-cube equalities). Distinguished/anchor senders are unrestricted; others use visible legs subject to this XOR form. Cost $c$ counts
worst-case bits, output determined by transcript, randomness input-independent.

For power of two $D> d$, $D\ge2$, put
$\epsilon=\exp(-\Omega(m/(2^hD^2)))$. Success on uniform input
is at most $1/3+2^c\epsilon$ and for the Boolean promise $Y\in\{0,1\}$
under uniform conditioning at most $1/2+O(2^c\epsilon)$ when
$\epsilon$ is small. Indeed expand the path indicator at cost one
in signs of sums of its bits. Against $\omega^{aY}$, $a=1,2$, square
by Cauchy successively duplicating each distinguished leg, first
averaging over that leg inside the square and dropping unit factors
missing it. This bounds the $2^h$ power by an average with each duplicated leg
replaced in the product by its independent difference. All omitted-leg
terms disappear, and the sign polynomial still has anchor degree
$\le d$. Fix all but the anchor. Each word independently has a nonzero
multiplier with probability $\ge1-(k-1)2^{-b}\ge3/4$, since each
difference vanishes with probability $2^{-b}$. A nonzero multiplier
gives at least one nonzero ternary coefficient by invertibility. The
wave lemma of loop 5 bounds the conditional modulus by
$\cos(\pi/(3D))^W$ for $W$ such words. Averaging gives at most
$[1-3(1-\cos(\pi/(3D)))/4]^m$ before taking roots. Fourier-expand
output equality and sum over leaves, counting the constant once.
For the promise, each leaf's masses at 0 and 1 differ by at most
$2\epsilon$, and the unconditioned promise mass is $2/3+O(\epsilon)$
by the same calculation with constant sign. Average over randomness.

Take $k=\lceil\log n\rceil$ or $\lceil\log^2 n\rceil$,
$h=\min(k-1,\lfloor\log n-6\log\log n\rfloor)$, $d=\lceil\log n\rceil$.
Take $d<D\le2d$. Constant advantage needs $\Omega(\log^4 n/\log\log n)$ bits. The
predicate has polynomial-size constant-depth AC circuits with MOD six.
Reduce products in groups of $\lfloor\log n/(10b)\rfloor$ by full
tables on at most $2b$ bits per operand in a constant number of rounds,
then table the functional and sum mod three (double weights).
**EXACT OBSTRUCTION.** For unrestricted paths the contraction estimate
in loop 4 gives at best $2^{-n/2^{k-1}}$ on uniform binary $n$-bit vector spaces
since zero first leg already forces contraction zero. This is bounded
below by a constant for $k\ge\log n$.
**OPEN.** Superlogarithmic cost there for unrestricted protocols.

## 4 · PROVED · All arities over every finite field

Over a field of size $q$, for $k=d+1\ge3$ curry the last leg of a multilinear form into the
output, giving a $d$-linear map $F$ on dimensions $n_i$ totaling $n$.
Let $r=-\log_q\Pr[F=0]$, and $P$ count the fewest products of a scalar
multilinear form on a nonempty set of legs and a vector multilinear
map on the complement summing to $F$ (partition rank). Put
$$
 N=2^d,\quad W=1+16d^2N,\quad E=\lceil\log(2W^{d-1})\rceil.
 \qquad r\le P\le 4dN E^d r .                               \tag{2}
$$
This generalizes the triangular construction of 93X. For the first
inequality force each scalar factor to zero at its last participating
leg, paying at most $q$ per homogeneous linear constraint. Neither
rank increases under separate linear substitutions or output projection.
For $r$ condition on other legs and count kernels. Also a multiaffine
map has zero probability no greater than that of its full multilinear
part, by dropping terms independent of each leg in turn (a coset is
no larger than the kernel).

First work over a field of size $Q\ge2W^{d-1}$, measuring $r$ in
base $Q$. Use $d$ polynomial parameters, and
$R=K[e_1,\ldots,e_d]/(e_i^2)$ over this field $K$, with positive-degree
ideal $I$. Write $\eta=1/(4dN)$, $\theta=1/(W-1)$.

For a polynomial matrix $L$ with $b$ columns and individual degrees
$\le\theta B$ for even $B\le Q$, let $U$ be its polynomial kernel
restricted to individual degrees $<B$. At a uniform parameter $\alpha$
put $\rho=\mathbb E\operatorname{rank}L(\alpha)$. Then
$$
 \mathbb E\dim U(\alpha)\ge b-(1+\eta)\rho,\qquad
 \mathbb E\dim U(\alpha+e)\ge N(b-(1+\eta)\rho).
$$
Dimensions are over $K$. Generic rank $g$ over rational functions
satisfies $\rho\ge(1-\theta)^dg$. Specialize one parameter at a time.
A current maximal nonzero minor loses at least the matrix rank drop in
root multiplicity (make that many columns vanish at the point by
constant column operations over the remaining rational functions).
Total multiplicity is at most current rank times $\theta B$. Imposing
$g$ generically spanning rows costs at most $g((1+\theta)B)^d$
conditions on $bB^d$ coefficients. Here
$((1+\theta)/(1-\theta))^d\le\exp(3d\theta)\le1+\eta$
by $\exp(x)\le1/(1-x)$ for $0\le x<1$.
Evaluation on a translated grid of side $B$ is injective. Evaluation
at grid points plus $e$ needs only side $B/2$ by univariate double
roots and tensoring injections (tensor left inverses). Sum image
dimensions and average translations.

Choose $u$ uniformly among zeros of $F$. For $i=d,\ldots,1$ choose
$f_i$ uniformly in this kernel for $L_i(v)=F(u_{<i},v,f_{>i})$
with $B_i=2W^{d-i}$, since later bounds sum to at most $\theta B_i$.
Take independent $\alpha$, set $p=f(\alpha),\hat p=f(\alpha+e)$,
$\rho_i=\mathbb E\operatorname{rank}L_i(\alpha)$, $\rho=\sum\rho_i$.
Both points solve $G(x)=(F(u_{<i},x_{\ge i}))_i=0$.

Use entropy $H$ in base $Q$ (chain rule by factoring probabilities,
conditioning decreases entropy and uniform maximizes it by concavity
of $-x\log x$). Given $u_{<i},p_{>i}$, both $u_i,p_i$ lie in the
known kernel by the next equation or $F(u)=0$, so each conditional
entropy is at most $n_i-\rho_i$. Given $u,\alpha,f_{>i}$ (averaged conditional entropies including random $\alpha$), entropies
of $p_i,\hat p_i$ are at least $n_i-(1+\eta)\rho_i$ and $N$ times
that respectively, by uniform images. Start with entropy deficit $r$
from $n$ for $u$. Replacing $u_i$ by $p_i$ raises deficit by at most
$\eta\rho_i$ and the previous deficit is at least $\rho_i$. Thus
$\rho\le d(1+\eta)^{d-1}r\le2dr$. Chaining backwards for $\hat p$
and subtracting $H(p\mid u)\le n-\rho$ gives
$$ H(\hat p\mid u,p)\ge N(n-(1+\eta)\rho)-(n-\rho). $$

Let $s=\operatorname{rank}G'(p)$ so $\mathbb E s\ge\rho$ by triangular
diagonal blocks. Write the solution count for $G(p+z)=0$ on $I^n$
as $Q^{(N-1)(n-s)-t}$. Use $s$ components $g_i$ of $G(p+z)$ with
independent linear parts, completed by linear coordinates $w$, as new
coordinates. Invert through degree $d$ by inverting the linear part
and canceling each successive homogeneous error with that same inverse.
Higher terms vanish on $I$. Group terms divisible by new components
to get $G(p+z)=\sum g_i M_i+\kappa(w)$ through degree $d$. This
bijection makes $Q^{-t}$ the probability that $\kappa=0$ on uniform
ideal vectors, so $t\ge0$.

Extract the coefficient of $e_1\cdots e_d$ at $z=\sum e_i y_i$.
Each product contributes at most $N-1$ partition terms by assigning
a nonempty subset to $g_i$. For $\kappa$ on uniform ideal vectors,
fix all coefficients of degrees above one. The extracted coefficient
is multiaffine in the singleton vectors because repeated indices vanish.
Its full multilinear part is the extraction on singleton inputs and
does not depend on the fixed values. The coset bound thus gives this
part analytic rank at most $t$ since vanishing of the whole implies
vanishing of the extraction. Compose with $w$, restrict $y_i$ to leg
$i$ and project to the first group of equations to recover $F$.

The count bounds conditional entropy above by
$(N-1)(n-\mathbb E s)-\mathbb E t$. Hence
$(N-1)(\mathbb E s-\rho)+\mathbb E t\le N\eta\rho\le r/2$.
Maximize $P/r=C$ over nonzero maps of these dimensions (finite).
Averaging the decomposition for a maximizer gives
$Cr\le (N-1)2dr+Cr/2$ since $C\ge1$. Thus $C\le4dN$.

Finally extend size $q$ by degree $E$. Vanishing on all $E^d$ tuples
of basis components of uniform inputs suffices for extended vanishing.
Replicating each leg in turn lowers the probability to at worst its
$E$-th power by conditioning on all other legs and convexity.
Thus extended analytic rank is at most $E^{d-1}r$. Restrict to base
arguments and project output linearly back fixing the base. Expand each
scalar factor in the basis, costing $E$ products, proving (2).

For $s$ outputs over prime $p$, let $P_b,r_b$ refer to combination
$b\ne0$. A $c$-bit NOF protocol has joint success
$$ \le p^{-s}\left(1+2^c\sum_{b\ne0}p^{-r_b/2^d}\right),
 \qquad r_b\ge P_b/(4dNE^d). $$
Indeed each transcript checks messages by a product of indicators
missing their senders' legs. Duplicate the first $d$ legs as in loop 3.
Their differences are uniform, and averaging the final leg gives
exactly the zero contraction probability. Expand equality and sum as
before. For coded outputs $\sum_i a_i F_i$ with disjoint inputs and
column vectors $a_i$, $r_b=\sum_{b\cdot a_i\ne0}r_i$ by independent
contractions, so (2) applies even termwise.

## 5 · PROVED · Mixed circuits by wave separation

For binary polynomial $P$ of degree $<D$, a power of two $D\ge2$,
and arbitrary real frequencies, the 000207 method gives
$$
 |\mathbb E(-1)^P e(\sum_i\theta_i x_i)|
 \le\prod_i\cos(\pi\,\operatorname{dist}(\theta_i,D^{-1}\mathbb Z)).
                                                               \tag{3}
$$

Here is a self-contained proof. On $j$-subsets of $[n]$ use the binary
basis $[S\subseteq T]$ indexed by $S=\{s_1<\dots<s_i\}$,
$s_a\ge2a$, $i\le\min(j,n-j)$. Induct on $n$ from zero. For
$j\le n/2$ the vectors containing $n$ in their index give the basis on
the containing half by induction at $j-1$ (empty half if $j=0$).
The others project to the basis on the avoiding half at $j$ since
$i=j$ is impossible there when $2j=n$. For $j>n/2$ complement $T$
and expand disjointness by inclusion-exclusion, triangular since
subsets of eligible indices are eligible. Thus exactly
$\binom ni-\binom n{i-1}$ indices have size $i\le n/2$ by subtraction.

Let $\sigma_D$ sum all squarefree degree-$D$ monomials. Multiplication
by $\sigma_D+P$ has rank its number of ones in point coordinates.
In squarefree monomials (a basis by subset triangularity), its degree
rise $D$ blocks are inclusion matrices from $j$ to $j+D$. Their ranks
add as a lower bound by joining invertible minors into a block triangular
minor. For $j\le m=\lfloor(n-D)/2\rfloor$, each basis vector above
maps to the same index times $\binom{D+j-i}D$ by counting. This is odd
exactly when $t=j-i$ has $t\bmod 2D<D$, by factoring
$(1+z)^w$ into $1+z^{2^a}$ for set bits of $w$ in characteristic two.
Summing ranks at each such $t$ telescopes to $\binom n{m-t}$.
Complement-transpose gives for $j>m$ the sum of $\binom n{m+D+1+t}$
over the same $t$ (out-of-range binomials zero). These count alternating
width-$D$ stripes outside the central $m+1,\ldots,m+D$ stripe.
Apply also to $P+1$. Absolute sign bias is at most the mean of the
weight wave equal to one on the central stripe, changing sign every
$D$ steps. Its Fourier expansion modulo $2D$ uses only odd frequencies
with coefficients at most one, so this is $\le D\cos^n(\pi/(2D))$.

For odd $c_i$ reduced modulo $2D$, digit $E$ (power of two $\le D$)
of $L=\sum c_ix_i$ is $\sigma_E$ plus lower degree by taking
$[z^E]\prod_i(1+x_i((1+z)^{c_i}-1))$. Thus $e(L/(2D))$ is digit-$D$
sign times a function of lower digits. Expanding the latter in Walsh
signs costs at most $D$, giving bound $D^2\cos^n\tau$ against
$(-1)^P$, $\tau=\pi/(2D)$. Write $\theta_i=j/D+\delta$ with
$|\delta|\le1/(2D)$. On $x_i-1/2=\pm1/2$ blend frequencies
$\pm1/(2D)$ with weights
$(\cos(\pi\delta)/\cos\tau\pm\sin(\pi\delta)/\sin\tau)/2$,
nonnegative by the angle bound. Restoring the center and $j/D$ gives
odd frequencies over $2D$ at cost $\cos(\pi\delta)/\cos\tau$.
Multiply and remove $D^2$ by applying the result to arbitrarily many
independent copies (sum polynomials, take roots). This proves (3).

**PROVED.** Target digit $D$ ($\lfloor L/D\rfloor\bmod2$, power of two $D\ge4$) of $L=\sum_{i=1}^n x_i y_i$. A depth-$s$
adaptive MOD-six quadratic tree (refined residue paths, quadratics in displayed $x,y$) with AC$^0[2]$ leaves of size $S$ and
depth $H$ has absolute sign correlation at most
$$ 2S2^{-l}+ 6^s\,2D\exp(-\Omega(n/D^2)),\qquad l^H<D $$
for integral $l\ge1$. Leaves may read arbitrary functions of $x$ and
raw $y$. Replace each OR by OR of $l$ independent random subset
parities (AND by duality), failure $\le2^{-l}$ at true inputs. XOR
takes the maximum degree bound. OR multiplies it by $l$ via
complement products, giving degree $\le l^H$ in $y$. Only the true leaf counts
for error. Fix randomness. Expand paths as in loop 2 and digit sign
in at most $2D$ odd waves over $2D$. Binary query parts have degree
at most two. Square by Cauchy duplicating $x$.
In $y$ the ternary quadratic cancels down to affine, and each changed
coordinate gives frequency $\pm c/(2D)+a/3$ with $c$ odd, at least
$1/(6D)$ from the grid by odd numerator. Apply (3), average over
independent changes of probability half and take roots, using
$\cos z\le\exp(-z^2/2)$ for $0\le z<\pi/2$ by integrating
$\tan z\ge z$. This permits $s\le c n/D^2$ for small $c$ when $n/D^2\gg\log D$.
This includes an AC$^0[2]$ circuit reading $s$ dense MOD-3 tests
of arbitrary quadratics. Unlimited extra tests work if, given $x$
and queried residues, each test's remaining residue depends on
$\le u$ bits of $y$ (positions may vary with $x$, path, test),
requiring $ul^H<D$ ($u\ge1$) by multilinear interpolation. For poly size,
const depth, $s\le cn/D^2$ (small $c$), $l=\lceil n^{1/(2H+2)}\rceil$
and least $D>l^H$ give stretched-exponential decay.

**EXACT OBSTRUCTION · 000148.** The Hilbert score cannot stay uniformly
close to acceptance for even $[|x|\ne0\bmod6]$ in either characteristic.
For $V_r$ the degree-$\le r$ space let $w_r$ be its restriction
dimension on accepted inputs. For $r<n/2$, $w_r=\dim V_r$. Indeed
multiply a kernel member by $z^{|x|}$ with $z$ of order three in
characteristic two (extend by a root of $X^2+X+1$), or $-1$ in
characteristic three. This fixes the member, yet $V_r$ and its
multiple intersect trivially. In the tensor basis $1,z^{x_i}$
they use respectively at most $r$ and at least $n-r$ second choices.
Field extension preserves ranks by minors. At fixed $0<q<1$ the score
$(1-q)\sum q^r w_r/(1+q)^n$ tends to one. Replacing by full dimensions
gives one by binomial expansion and weights distributed as a binomial
$(n,q/(1+q))$ plus independent geometric mass $(1-q)q^j$, below
$n/2$ with probability tending to one by variance $O_q(n)$.
Acceptance tends to $5/6$ by the six-character filter since nonconstant
means decay geometrically. So no uniform $O(1-q)$ surplus as $q\to1$.
**OPEN.** Forrelation for unrestricted mixed gates.

## 6 · PROVED · Rigidity transfer and a depth barrier

In the sparse-plus-low-rank framework of 000157 let $R$ be minimum
rank of $M-S$ over $\mathbb F_5$ after at most $E$ entry edits ($S$ has
support $\le E$, fixed before sampling). On fair bit vectors predict $x^tMy$ modulo five
by $x^tSy$ plus the output of a $c$-bit two-party protocol, allowing each
leaf an extra sum mod five of a constant number of bits from loop 5's
model with total query count $s$. Success is at most
$$1/5+O(S_0 2^{-l}+2^c6^s\exp(-\Omega(R/D^2))),$$
with combined size $S_0$ per leaf, same degree conditions, power of two $D\ge4$.
Indeed expand equality. Each nonzero frequency on a correction bit
costs at most two in its sign basis, products add binary polynomials.
Each transcript is a rectangle by checking each side's messages.
Repeat loop 5's duplication, dropping the $y$ indicator and bounding
the two $x$ indicators by one after averaging $y$. Each nonzero entry
of $(x-x')^t(M-S)$ now gives grid distance at least $1/(15D)$ even
after ternary shift by coprimality. Among $R$ independent columns any
$j$ specified zeros cost probability at most $2^{-j}$ by solving for
pivot bits given the copy and remaining bits. Expand the cosine bound
as a product of $a+(1-a)[zero]$, $a=\cos(\pi/(15D))$, obtaining
$((1+a)/2)^R$. Conversely a rank factorization sends $R$ field symbols
then one answer symbol exactly for optimal $S$, sharp in order at
constant advantage for bounded $D,s$ and sufficiently small approximation error.

**EXACT OBSTRUCTION · 000160.** Recovering evaluation at zero for
individual degrees $<Q-1$ on a size-$Q$ field from the nonzero grid
in $h$ variables forces all $(Q-1)^h$ linear weights nonzero. Univariate
Lagrange point polynomials are nonzero at zero, and their products
isolate every grid point. Even on constant one all contributions
overlap. This rules out saving overlap by reweighting the full
scalar identity alone. Smaller degree ranges may behave differently.
**OPEN.** General composite circuit transfer.
