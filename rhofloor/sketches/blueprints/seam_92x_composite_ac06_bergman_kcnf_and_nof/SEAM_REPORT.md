# 92X · Six tests for composite gates and shared slices

**PROVED below.** Few dense ternary controls in a shared parity basis
give stretched-exponentially small advantage in $N$ (in the regime of (1))
against inner product. A positive density gives a localized common pivot
test. A width-$k$ bottom layer on 91X's target costs $\Theta(h/k)$
in one model, with a quadratic tradeoff for ordered comparisons.
A rank-defect bound and direct product bound apply to cylinder intersections.

**OPEN.** General composite circuits, unrestricted real weights at
superlinear middle size, and superlogarithmic NOF remain open. Staged
notes enter only as mathematical inputs, without priority claims. Primary
bounds are proved here; two implications state their external hypotheses.
Logs are binary, $e(t)=\exp(2\pi i t)$, expectations uniform.

## 1 · PROVED · Dense ternary controls above a change of binary basis

Let $N=2m$ fair bits have target $f=\sum_{i\le m}x_i y_i\bmod 2$.
An adaptive tree of depth $r$ reads residues mod 6 of affine integer
sums of bits in a common invertible binary linear coordinate system
plus at most $a$ extra parity coordinates. Coefficients, offsets and
the dictionary may vary by leaf provided one such dictionary
works along that path. Each leaf computes an arbitrary depth-$H$
AND/OR/NOT circuit, also allowing arbitrary Boolean gates of fan-in
$\le b$ (including MOD 6), on unrestricted parity inputs. Count all nodes including distinct inputs, $\le 2^\ell$ per leaf, $\ell\ge2$.
More generally allow Boolean inputs of granularity $\le w_0$ ($w_0\ge1$).
Set $w=w_0\max(16\ell^2,b)^H$ (upper bounds on $1/D$-grid budgets). For integer $t\ge1$,
$$
 |\Pr[C=f]-1/2|
 \le 6^r2^{a/2}\big(2^{-t/8}+2^{-\Omega(N/(tw+1)^2)}\big)            \tag{1}
$$
for sufficiently large $N$, with absolute constants. Thus polynomial
size per leaf, fixed depth and polylogarithmic $b,w_0$ give
$2^{-\Omega((N/w^2)^{1/3})}$ for $r+a$ at most a sufficiently small
constant times $(N/w^2)^{1/3}$, taking $t$ of this order. The tree
also models a shared bank of dense controls feeding a small circuit.

**Equality engine (000149, with weights).** Put $\pi=2^{1/D}$,
$R=\mathbb Z[\pi]$, $D$ a positive integer. Reduction modulo $\pi$
gives the binary field, by Eisenstein at 2. Write $\Lambda$ for the
$R$-span of Walsh characters. This is an algebra. Granularity $v$
means $2^vP\in\Lambda$, $v$ a nonnegative multiple of $1/D$.
Affine binary substitutions preserve this budget. Sums take the
maximum and products add budgets.

For a binary quadratic of polar rank $2M$ and any such $P$,
$$
 \Pr[P=f]\le(1+2^{-\lfloor M/L\rfloor})/2,\qquad
 L=\lceil 64(v+1)^2\rceil .                                      \tag{2}
$$
Here $f$ denotes the quadratic bit in question. Split off hyperbolic
pairs by choosing two vectors pairing to one and taking their
orthogonal complement repeatedly. Translate away linear terms on
pairs, condition on radical coordinates and complement $P$ if needed.
Partition the pairs into $\lfloor M/L\rfloor$ blocks each of size at
least $L$, with the zero-block bound trivial.

On a pair with Walsh signs $A,B$ put $J=(-1)^{xy}$. The list
$1,2J=1+A+B-AB,1+A,1+B$ is a unimodular basis. Multiplication by
$J$ swaps the first two with factors $1/2,2$ and fixes the others.
Tensoring within a block gives $Ju_\tau=2^{-\delta}u_{\bar\tau}$
for the block sign $J$, where $\delta$ counts first choices minus
second choices. Take one per orbit with $\delta\ge0$. With block
bit $f_i$, set $e_0=(1-f_i)u_\tau,e_1=f_i u_\tau$. The projections
of $\Lambda$ on the two sides have these bases (omit zero vectors).
Its intersection with side one has basis $2^{1+\delta}e_1$ since
$u_{\bar\tau}=2^\delta(e_0-e_1)$ on two-element orbits.

Put $c=2^{v+1}$. Enlarge the sum of projected modules by adding
$c^{-2}$ times that intersection, giving module $M_i$ with basis
$e_0,2^{-\max(0,2v+1-\delta)}e_1$. Multiplication by $\Lambda$
preserves it. The map $\partial_i:e_0\mapsto e_1\mapsto0$ preserves
it and anticommutes with $J$. For $p\in\Lambda$ the commutator maps
$M_i$ into $c^2M_i$. On side zero subtract $p(a+\partial_i a)$
from $pa+\partial_i(pa)$, both in $\Lambda$ with equal side zero.
On side one it vanishes. Modulo $\pi$ a pair survives when
$\delta\ge2v+1$. For $l$ pairs the signed count has probabilities
$4^{-l}\binom{2l}{l+j}$ at $j$, with maximum $\le1/\sqrt{l+1}$
by induction. Thus the unpaired fraction is at most
$(4v+3)/\sqrt{L+1}\le1/2$.

Tensor these modules, set $J=\prod J_i$, and
$\partial=\sum_i J_1\cdots J_{i-1}\partial_i$. Cross terms cancel,
$\partial^2=0$, and $\partial J=-J\partial$. The commutator inclusion
persists by testing products. Modulo $\pi$ every choice of local
Jordan summands containing a pair is contractible. Reverse that pair
with the same preceding signs to get $S$ with
$\partial S+S\partial=1$. Hence rank is half on these summands.
For $G=1+\partial/c$,
$GpG^{-1}=p+[\partial,p]/c+\partial[\partial,p]/c^2$ preserves the
module. Thus $cG(f-P)G^{-1}=cf+J\partial-2G(2^vP)G^{-1}$
reduces to $J\partial$. Characteristic-zero rank counts errors and
dominates reduced rank by minors. This proves (2).

For OR take $1-\prod(1-\sum_{i\in Z}v_i)$ with $\lceil 8\ell\rceil$
independent subsets at each rate $2^{-j}$, $1\le j\le\lfloor\ell\rfloor+1$
(at most $(\ell+1)(8\ell+1)\le16\ell^2$ factors for $\ell\ge2$).
For $s>0$ true inputs pick $1/2\le s2^{-j}<1$: hitting one has
chance $\ge1/(2e)>1/6$. All-zero inputs are exact. Complement for AND;
interpolate bounded gates over $\mathbb Z$. Union over gates at true
inputs gives pointwise error $\le 2^{-\ell}$ at $1/D$-grid budget $\le w$.
Take the multilinear strict-majority polynomial on $t$ independent
copies: fixing $>t/2$ copies to the right bit makes it constant by
multilinear uniqueness, even at non-Boolean remaining inputs.
For error count $E$, $\Pr[E\ge t/2]\le (5/4)^t2^{-t/2}\le2^{-t/8}$.
Fix an approximant by averaging and apply (2) to it and its complement
at $1/D$-grid budget $\le tw$. This bounds absolute sign correlation of a Boolean
leaf by twice the approximation error plus $2^{-\lfloor M/L\rfloor}$.
All steps survive affine conditioning; no granularity inference is made
for a real score's sign.

**Removing a twist.** Expand each path indicator in characters
(cost, i.e. sum of absolute coefficients, one). A character gives a
Walsh twist and a ternary linear twist by CRT. Expand the extra
coordinates in Walsh signs at cost $\le2^{a/2}$ by Parseval on
their formal cube. Absorb Walsh factors into the target, leaving
polar rank $N$ in dictionary coordinates. Partition the coordinates
by the three ternary coefficients.

Maintain the
alternating polar matrix on unused coordinates after Schur elimination
of successful pairs. Discard classes of size below seven for the
purpose of finding pivots (at most 18 indices). At rank $>36$
there are disjoint triples, each monochromatic, whose indicator
vectors pair to one. Indeed otherwise, fixing the first triple, its
pairings with every outside coordinate in the retained classes are
zero since triples span on any set of size at least four by taking
differences and one odd vector. Now fix an outside coordinate and
span by first triples avoiding it. All off-diagonal entries on
retained indices vanish, a contradiction.

On each selected triple partition the eight strings into the line
$\{000,111\}$ and six singletons. The ternary twist is constant on
each cell. If both lines occur, retain two free bits and eliminate
their invertible two-by-two block in the polar matrix of the
restricted quadratic. Otherwise fix all six bits, further splitting
the cell if necessary. This partitions into affine flats. Earlier
successful variables stay free, as Schur elimination here only
computes ranks. On the unused coordinates the rank drops by at
most 14 per step (delete six rows and columns, then subtract rank
at most two). A fixed $\lfloor(N-37)/14\rfloor$ steps are available.
The successes have independent probability $1/16$ by deferred
exposure. Fix remaining unused bits. Polar rank is twice the number
$M$ of successes by successive Schur complements. Consequently
$\mathbb E 2^{-\lfloor M/L\rfloor}\le
2(1-(1-2^{-1/L})/16)^{\lfloor(N-37)/14\rfloor}$.
Sum over at most $6^r$ paths and halve sign correlation to get (1).
For a fixed bank of linear residues of ternary row rank $r$, branch
only on a ternary basis ($3^r$ paths). The remaining ternary values
are determined and all binary parts are parity inputs.

For an exact strict threshold of signed leaves use only the
discriminator inequality $\mathbb E|U|=\mathbb E(-1)^f U
\le\sum_i|w_i||\mathbb E(-1)^f C_i|$ with score $U=\sum_i w_i C_i$
including its constant. Small relative margins remain possible.

**EXACT OBSTRUCTION.** The real Walsh coefficient at full support
of $[|x|\equiv0\bmod3]$ on $2d$ bits is
$2\cdot3^{d-1}\cos(d\pi/3)/2^{2d}$ by the roots filter.
Its denominator is divisible by $2^{2d-1}$. Adjoining $3^{1/E}$
cannot make $1/2$ an algebraic integer. A second
radical alone does not grant cheap granularity to dense MOD 3.

## 2 · PROVED · A positive dual and simultaneous localization

On $n=5h$ bits in blocks $x,y,z,v,u$ use 91X's
$T=(-1)^{[u=0]+\sum_i J(x)_iJ(y)_iJ(z)_iJ(v)_i}$,
$J(w)=w+1\bmod 2^h$ in little endian. A cylinder product has one
factor of modulus at most one missing each of the first four blocks
respectively. For every such product $A$,
$$
 |\mathbb E TA|\le B=(7/8)^{h/8}.
$$
Fix $u$. Apply Cauchy successively duplicating $x,y,z$, dropping
the factor independent of the duplicated variable before each
squaring. Average $v$ last. Its coefficient is the coordinatewise
product of three independent uniform binary differences after
permutations, zero with probability $(7/8)^h$. This bounds the
eighth power. Every real cubic phase is such a product, by assigning
each monomial to a missing block.

Let $m\le n^C$ phases $e(Q_i/6)$ for integer quadratics include
the constant and span a real threshold score $U$ (allow complex
coefficients). A residue-set gate contributes at most six phases.
Distance is maximum mixed coefficient rank of the difference on
disjoint row and column sets over either prime, a pseudometric.
Put $q\ge1$, $l=\log(2mnq)$. For a sufficiently large absolute
$D_0$ and small absolute $c>0$, consider the pivot condition
$$
 \exists i\ \forall\,0\le t\le cn/\log(2n)\ \exists j:\quad
 t<r(Q_i-Q_j)\le D_0(t+l)\log(2n) .                             \tag{3}
$$
Radii are integers. Assume $\log q\le cn/\log(2n)$ and large $n$.

If (3) fails, for every dictionary of $q$ affine phases mod 12
there is a real density $W$, $\|W-1\|_\infty\le2^{-\Omega(h)}$,
such that
$$
 \mathbb E T W U |g|^2=0
$$
simultaneously for all real scores in the span and all $g$ in the
dictionary span. In fact the evaluation on $\{TU\le0\}$ is
injective on the dictionary span for each real score. This gives
(3) even with errors that fail to determine that space. For
example all assignments of any $\lfloor\log q\rfloor$ binary
parities that occur must occur among errors or ties, by using all
their characters. A pivot satisfying (3) works across scales. Starting at
$\lceil l\rceil$ and iterating rounded upper endpoints forces
$\Omega(\log n/\log\log n)$ neighbors for polynomial $q$.

Here are the details. A quadratic of rank $r$ has bias against
any affine twist at most $2^{-r/32}$. Condition off a witnessing
minor, square by duplicating rows and average columns. Each column
costs at most $7/8+[{\rm difference\ vanishes\ mod\ }6]/8$
by the six angles. Vanishing on $j$ specified columns costs at
most $2^{-j}$ by solving for independent row pivots given the copy.
Expansion gives squared bias $\le(15/16)^r$.

Rank $\le t$ permits an expansion in $\le2^{32(t+1)}$ affine
phases mod 12. At each prime take a largest disjoint invertible
minor $D_{IJ}$ of order $a\le t$. Record its $2a$ input bits and
their $2a$ linear interactions with the rest. Off $I\cup J$ the
off-diagonal entries equal $D_{iJ}D_{IJ}^{-1}D_{Ij}$ by bordering,
giving a symmetric completion of rank $\le a$ (zero if empty).
By congruence eliminate diagonal pivots or invertible zero-diagonal
pairs. Each pair uses at most three outer squares by expanding the
square of a sum. For each of $\le3a$ squares record one linear form,
using half its square with diagonal correction at three, and
$\binom{v\cdot x}{2}$ on integer binary lifts mod four at two.
Include the affine remainder. The alphabet takes $\le16(t+1)$
bits per prime. Expand the resulting table in its characters.

A sum $F$ of at most $K$ affine phases with coefficients has an
expansion costing at most $A(K)\mathbb E|F|$ where
$A(K)=(2n+1)^{\lceil\log_{12/11} K\rceil}$. Divide by the modal
phase coordinatewise. Each bit difference of the quotient has
at most $11K/12$ terms and mean magnitude $\le2\mathbb E|F|$.
Telescope from a uniform copy changing one bit at a time and
average the copy. Restrictions preserve cost and a bit minus its
fixed copy costs one. Induct starting with a single term.

Choose an empty annulus per center if (3) fails. In decreasing
radius take the closed inner ball whenever its center is uncovered.
Selected balls cover and are disjoint since later centers exceed
the earlier outer radius, at least three times the inner one.
Enlarge the phase span by multiplying each phase by all dictionary
pair quotients. Write a member as $\sum_i e(Q_i/6)F_i$ over the
selected centers. Put $A_i=A(mq^2 2^{32(t_i+1)})$, $A_*=\max A_i$,
$M_i=\mathbb E|F_i|$. Then $F_i$ costs $\le A_i M_i$.
Outer radii dominate $32\log(2m A_i^2)$ by choosing $D_0$ large.
Every cross inner product is at most $M_iM_j/(2m)$ in magnitude.
Thus squared norm is $\ge\sum M_i^2/2$ and total phase cost is
$\le L\|\cdot\|_2$, $L=\sqrt{2m}A_*$. In particular $L^2B$
is exponentially small by choosing $c$ small.

For orthogonal projection $P$ onto this enlarged span,
$\|PT\|_2\le LB$ by duality, and $\|PT\|_\infty\le L^2B$.
Take the real part in the projection identity for real tests.
Normalize $1-T\operatorname{Re}(PT)$ to mean one to get $W$.
Indeed $U|g|^2$ is a real member of the enlarged span.
For a given real score take an orthonormal basis $g_i$ of the
dictionary subspace vanishing on errors and ties. Its Bergman
kernel $K=\sum|g_i|^2$ vanishes there and has mean the dimension.
If nonzero, $TWUK$ has positive mean, a contradiction. This use
of the kernel replaces the abandonment argument in 000207.
Exact isotropy can fail since
$\mathbb E T=(1-2^{1-h})(7/8)^h\ne0$ for $h>1$, so even a constant
can have positive equality advantage.

## 3 · PROVED · Width reduction on columns and its closure limit

For $A=e(P)$ with $P$ real of degree $\le3$ and any $k$-CNF $F$ (clauses on at most
$k$ bits, no clause count limit), $1\le k\le h$,
$$
 |\mathbb E T A F|\le 2\exp(-c_1 h/k) .                           \tag{4}
$$
The same holds for cylinder products $A$. To see this, expose $u$
and the even positions (starting at zero) in all four blocks.
Keep only odd positions with all four preceding bits zero. Fix all
other positions. On retained columns addition has no carry in or
out, so up to sign the target is the product of independent
$(-1)^{xyzv}$ on $d$ columns, $d$ binomial with parameters
$\lfloor h/2\rfloor,1/16$. A clause is now a forbidden product of
subsets on at most $k$ letters of alphabet size $Q=16$.

Here is the column version of 000150. Leave letters free at rate
$p$ independently, otherwise fix uniformly. For **any** weight
$g$, let $\mu_j$ maximize absolute conditional pairing with a
width-$j$ CNF in free letters, allowing constants. Then
$$
 |\mathbb E gF|\le(1-\gamma)^{-1}\mathbb E_\rho\mu_{j-1}(g,\rho),
 \quad\gamma=\sum_{w=j}^k\binom kw (p/(1-p))^w<1 .                 \tag{5}
$$
Order clauses. In a restricted prefix multiply the narrow clauses
(fewer than $j$ free letters) by one minus the sum over wide
clauses of their falsity indicators times all preceding clauses.
Ignore satisfied clauses. This identity selects the first failure
when all narrow clauses hold. Split a wide failure into all fixing
assignments to its free letters causing failure and recurse on the
earlier prefix. Each chain ends at a restriction with a product
of narrow clauses. Discard zero terms. The last chosen clause is
the earliest fully falsified clause at that restriction, since
an earlier one would be a narrow zero. Recover the preceding
restriction by freeing its recorded subset of clause positions,
then repeat backwards. Thus the final restriction and sequence of
position subsets encode the chain including actual values. Fixing
$w$ letters costs $(Qp/(1-p))^w$ in restriction probability ratio
and $Q^{-w}$ in relative volume. Summing over subset sequences
gives (5), also for complex weights by the same triangle inequality.

Take $j=2$, $p/(1-p)=1/(4k)$, so $\gamma<1/2$.
For $b=0$, $\mu_1\le1=\lambda^0$ directly; assume $b\ge1$ for the product
and closure argument. A width-1 solution set is a product of letter sets,
its 1-closure (matching an observed pattern on every set of that size).
Proper letter sets cost $\le15/16$ in mass; on full letters, fixing others
gives $(7/8)^{1/8}$ per letter. Thus $\mu_1\le\lambda^b$ for
$\lambda=\max(15/16,(7/8)^{1/8})<1$. Averaging yields
$2(1-p(1-\lambda)/16)^{\lfloor h/2\rfloor}$, proving (4)
(adjusting $h=1$). Taking $g=TWA$ from §2 adds at most $\|W-1\|_\infty$
to (4) by splitting before reduction.

**Decomposition and EXACT OBSTRUCTION.** More generally on $d$
letters a width-$j$ solution set, $1\le j,u'\le d$, splits into
a remainder of density $\le2^{-u'}$ and at most
$\sum_{w<u'}\binom dw Q^w$ disjoint $j$-closures generated by
$\le\lceil\Lambda^j\ln(2\binom dj Q^j)\rceil$ points each,
$\Lambda=4eQd/u'$. Indeed split at any nonempty pattern event
of relative mass $<\Lambda^{-w}$ on $w\le j$ unrecorded letters,
recording it on the yes branch only. Both branches remain width
$j$. Stop at $u'$ recorded letters or no split. Leaf records
are distinct by the first divergence, and mass is $\le\Lambda^{-w}$
at record size $w$. The long leaves cost at most
$\sum_{w\ge u'}4^{-w}\le2^{-u'}$. At other leaves every realized
$j$-pattern has mass at least $\Lambda^{-j}$ after deleting recorded
positions. Sample the stated number uniformly and use a union
bound. Matching every pattern recovers the leaf since violated
clauses forbid a pattern.

At width one a single closure from at most $Q$ points suffices
by listing projections in parallel. For $1\le j<d$, both signs
of the column target have full $j$-closure since one unused letter
can force either sign. Even $O(Q^{j+1}\ln(2\binom dj Q^j))$
points of each sign suffice since each specified pattern and
sign has probability at least $Q^{-j-1}$. At $j=d$ closure is
identity. Thus small generators of one sign do not certify purity.

## 4 · PROVED · Ordered comparisons over wide CNFs

A middle bit tests any residue set mod six of an integer cubic
plus an integer weighted sum of $b_i$ arbitrary $k$-CNFs. Counts may
include repetitions. For a table bounded by one on a set $I$ of
middle bits, put $d_I=\max(1,\sum_{i\in I}(1+b_i))$. The table
expands into cubic phases times single $k$-CNFs at cost $\le 3^{d_I}$.
Fourier-expand on formal residues at cost $\le6^{|I|/2}$ and use
$e(\theta F)=1+(e(\theta)-1)F$ for each exceptional input.
Products stay in the dictionary. Thus (4) already bounds the
correlation of a single table by $2\cdot3^{d_I}\exp(-c_1h/k)$.
If $U$ lacks (3) and $T(U+\sum_i w_i B_i)>0$ for these middle
bits $B_i$, §2 also gives
$$
 (1-\delta)\mathbb E|U+\sum w_i B_i|
 \le \sum |w_i|3^{1+b_i}(2\exp(-c_1h/k)+\delta),
 \qquad \delta=\|W-1\|_\infty .
$$
This uses no size or weight bound on $U$ beyond §2.

Suppose the first nonzero of tables $a_j\in\{0,\pm1\}$ on sets
$I_j$ always exists, defining sign $S$. Put $d_j=d_{I_j}$,
$D^2=\sum_j d_j^2$. For each integer $r\ge1$,
$$
 |\mathbb E TS|\le 2(3/16)^{2r}
       +2^{O(rD)}\exp(-c_1 h/k).                                \tag{6}
$$
In particular constant correlation forces $D=\Omega(h/k)$.
When $h/(kD)$ grows, optimizing $r$ gives
$\exp(-\Omega(h/(kD)))$. These are actual real thresholds if
the symbols are signed middle bits with constant fallback, using
decreasing powers of three. For fixed positive $|\mathbb E TS|$, $s$ active terms and
$b_i\le b$ force $s+1=\Omega(h^2/(k^2(1+b)^2))$, superlinear when
$k(1+b)=o(\sqrt h)$. Bounded reuse and table arity give the same
bound in used gates after deleting zero constants and truncating at
the first constant winner.

For completeness, use the 91X star with branch lengths and edge
conductances $d_i$, root mass $4D^2$, other masses $2d_i$ on
branch $i$. Transition $P$ divides conductances by departure
mass and holds with remaining probability. At position $j$ delete
tips of earlier nonzero symbols, obtaining principal submatrix $H$.
These matrices are self-adjoint for mass weights, spectra in
$[-1,1]$ by the maximum coordinate. For $m=\lceil8D\rceil$ use
$$
 F_m(x)=\frac{1-T_m(x)}{m^2(1-x)}
 =\frac1m+\frac2{m^2}\sum_{l=1}^{m-1}(m-l)T_l(x)
$$
with $T_l(\cos t)=\cos(lt)$. Squaring a geometric sum proves
the formula and positivity, with value one at one. At root $o$,
$b_0=F_m(P)_{oo}\ge2/3$ by the constant eigenvector. With $t>0$
deletions $I-H$ is positive definite by the sum of edge energies
with zero boundary. Its inverse root entry is $4D^2/t$ by solving
against the root unit vector. Interpolate linearly to deleted tips
and stay constant elsewhere, each deleted path carrying root value
as current. Hence $R_j=F_m(H)_{oo}/b_0$ equals one before any
deletion and otherwise lies in $[0,12D^2/(tm^2)]$ since
$F_m(x)\le2/(m^2(1-x))$ below one. The witness $V=\sum_j a_j R_j^{2r}$ differs from $S$
pointwise by at most $2(3/16)^{2r}$ since successive nonzero
terms have successive counts and $\sum t^{-2}\le2$.

A length-$l$ return probability in $H$ expands over original walks,
multiplying by $1-a_i^2$ for distinct earlier tips visited. Total
visited charge is $\le l$ by path lengths. Thus its cost is
$\le3^l$. Chebyshev coefficient sum is $\le3^l$ by the recurrence
$T_{l+1}=2xT_l-T_{l-1}$. The mixture weights sum to one, giving
$R_j$ cost $\le(3/2)9^m$. With at most $D^2$ positions the total
cost is $2^{O(rD)}$. Apply (4) termwise, equivalently taking each
real or imaginary part of the phase times the target as the weight
in (5). This proves (6).

**EXACT OBSTRUCTION, matching the one-gate order.** For $k\ge4$
chunk the positions into runs of length $\lfloor k/4\rfloor$.
The binary sum of products of incremented bits in one run is a
Boolean function of its four substrings and four incoming carries.
Expand over the binary field in carry monomials, at most 16.
Each coefficient is an arbitrary truth table on at most $k$ bits,
hence a $k$-CNF by excluding rows. Positive carries are conjunctions
of all lower bits, so adjoining their unit clauses preserves width.
Add $[u=0]$ by unit clauses and take parity in a single MOD 6 gate.
For $k<4$ expand each incremented bit as its bit plus incoming
carry over the binary field, giving at most 16 conjunctions per
position. Thus $\Theta(h/k)$ CNF inputs suffice and are necessary
as $h/k$ grows, even allowing a free cubic in the lower bound.
No growing lower bound on middle-gate count alone holds here if a gate
may receive arbitrarily many $k$-CNFs.

## 5 · PROVED · Cubics, filters and a two-sided rank test

With $b_i=0$ in §4 the normalized weight
$Z=TV/(1+2(3/16)^{2r})$ is 1-bounded. It pairs with every
cylinder product by at most $\epsilon=2^{O(rD)}B$, since each
term of $V$ is a cubic phase. This includes every product of
integer powers of $e(x_i/8), e(x_ix_j/4), e(x_ix_jx_k/2)$,
also with repeated indices. Indeed any non-classical binary cubic
has a multilinear expansion mod one by inclusion-exclusion.
A coefficient on $s$ distinct indices is the corresponding
difference at zero. Further repeating one difference multiplies
by $-2$ each time. Fourth differences vanish, giving zero for
$s>3$ and denominator dividing $2^{4-s}$ for $1\le s\le3$.
A constant phase is harmless.

On full ternary letters replace $T$ by $e(\sum x_i y_i z_i v_i/3)$,
omit $u$ and use real cubics in integer representatives in the
phase expansion. The same proof uses $(19/27)^{h/8}$ by the probability
of a zero triple product and covers classical ternary cubics.
**Implication of 000210.** Conditionally assuming 000210's inverse
theorem—for 1-bounded $Z$ on uniform $\mathbb F_p$ vectors, $\|Z\|_{U^4}\ge\eta$
($0<\eta<1/2$) gives a phase with vanishing 4th additive differences pairing
at $|\mathbb E Z\phi|\ge\eta^{C(p)}$—gives $\|Z\|_{U^4}\le\epsilon^{1/C(p)}$
when $<1/2$ (testing every larger $\eta<1/2$). The ternary conclusion concerns
uniform trits; restricting to bits keeps the pairing bound on bits without
transferring the uniform-trit inverse theorem.

**EXACT OBSTRUCTION.** The unmodified filter does not guarantee exact
annihilation of all cubics. For $h>1$ and one constant winning symbol, $V=1$
and $TV$ has §2's nonzero mean. A bare filter can be constant; removing
only the constant frequency cannot kill every nonconstant Walsh character
of a nonconstant weight by Fourier inversion. Large $rD$ can be vacuous.

Here is a direct rank test with no inverse-theorem constant.
Use either field, and write the first two blocks as $a,b$ and
the other two as $c,d$. Let $\Phi:\mathbb F_p^{2h}\to
\mathbb F_p^{h\times h}$ be arbitrary. Put
$\Delta(s,t)=\Phi(s)+\Phi(t)-\Phi(s+t)$.
For every integer $R\ge0$,
$$
 |\mathbb E Z e(c^T\Phi(a,b)d/p)|
 \le p^{R/2}\epsilon+\Pr_{s,t}[\operatorname{rank}\Delta(s,t)>R].       \tag{7}
$$
Insert independent uniform $u'$ and put
$s=(a,0)+u',\ t=(0,b)-u'$. These are jointly uniform since their
sum recovers $(a,b)$ and then $u'$ is determined. With $u'$ fixed,
the two summand phases miss $b,a$ respectively. On good pairs factor
$\Delta=L M$ through $R$ coordinates by a fixed choice per pair.
Put $z=L^Tc,w=Md$. Then $e(-z\cdot w/p)=q(z+w)/(q(z)q(w))$
with $q(z)=i^{|z|}$ at two and $q(z)=e(-2^{-1}z\cdot z/p)$
at three (field inverse). Fourier-expand $q(z+w)$ at cost
$\le p^{R/2}$ by Parseval and Cauchy. Each term separates
$c,d$ conditional on $a,b$, so with the good indicator and the
two summand phases it is a cylinder product. Bad pairs cost
their actual mass. This proves (7). In particular constant pairing
when $\epsilon\le p^{-\Omega(h)}$ forces mean defect $\Omega(h)$.
The separation cost is sharp for the kernel on full $z,w$.
Its matrix has orthogonal rows of norm $p^{R/2}$, so normalized
pairing with any product of bounded unit-disc functions is at
most $p^{-R/2}$ by Cauchy. Pair a proposed expansion with the
conjugate kernel to get the matching lower bound.

## 6 · PROVED · Multi-output NOF and a shared-selector obstruction

Over $\mathbb F_p$ let $F_i$ ($1\le i\le s$) be 4-linear forms on disjoint
independent uniform 4-tuples, with $r_i=-\log_p\Pr[F_i(x,y,z,\cdot)=0]$.
A 4-player blackboard NOF protocol (player $j$ misses the tuple of $j$th
legs across all $s$ instances) with input-independent coins, worst-case
cost $c$ bits, and transcript-determined output has joint success at most
$$
 p^{-s}\left[1+2^c\left(\prod_{i=1}^s(1+(p-1)p^{-r_i/8})-1\right)\right]. \tag{8}
$$
Fix coins: each transcript is a 4-cylinder intersection (grouping messages
per sender). Expand output-vector equality in characters: the constant term
gives $p^{-s}$; for a nonzero frequency on $I$, §2's three duplications leave
the last leg paired with the sum's contraction on uniform differences,
vanishing with probability $\prod_{i\in I}p^{-r_i}$ by disjointness.
Sum over transcripts and frequencies; for shared inputs use each linear
combination's contraction probability (identical slices cancel at opposite
frequencies).

**Implication of 000211.** Conditionally assuming 000211's bound
$\operatorname{prank}(F)\le8^8 r(F)$ for 4-linear $\mathbb F_p$-forms
(base-$p$ analytic rank $r$) gives $r_i\ge\operatorname{prank}(F_i)/8^8$
with no log loss in (8). Partition rank minimizes multilinear products
across nontrivial cuts and dominates analytic rank: for each product, pick
a factor missing the final leg and expose the first three legs in order,
enforcing its zero at its last participating leg (homogeneous linear
equations, costing $\le p$ each). Additivity of analytic rank on direct sums
then gives the partition-rank direct-sum bound with divisor $8^8$.
For binary diagonal forms on $h_i$ coordinates,
$r_i=h_i\log(8/7)$ unconditionally.

**EXACT OBSTRUCTION.** Consider any subadditive price monotone
under arbitrary separate linear maps including on the selector leg. With $N=2^h$ use the single five-leg star
$(-1)^{x\cdot(y+z+v+a)}$ with selector $a$. It is a difference of
two legal quadratic gates. Invert the four outer Walsh matrices
to obtain $\sum_x e_x^{\otimes5}$. Thus every family of slices
sharing at most $N$ pure four-leg terms with arbitrary selector
coefficients costs at most twice the maximum gate price, by
mapping the five bases to the factors. This covers all masks
$(-1)^{\sum_{i\in I(a)}x_i y_i z_i v_i}$ simultaneously by expanding
$\prod_{i\in I(a)}(1-2x_i y_i z_i v_i)$ by subsets.
Over the binary field replace the Walsh star by a ternary-root
star over $\mathbb F_4$. Its outer matrices are tensor powers
of the invertible two-row matrix $(1,1),(1,\omega)$ with
$\omega^2+\omega+1=0$. Expand in three residue gates, absorbing
scalars in one leg. Decompose the five maps in the basis
$1,\omega$ and project to the constant coordinate for a binary
total. This costs at most $3\cdot2^5$ gate prices. This ceiling
concerns local linear maps. In particular (8)
does not give more than order $\log N$ for a single diagonal.

**Finite scope.** The probe checks small tensor differentials,
triple spans, a localized density, width and carry examples, 700
filter cases, cubic and rank identities, contractions and masks.
The asymptotic conclusions rely on the proofs.
