# 93X · Six loops on composite gates and cylinder products

**OPEN.** Unrestricted depth three and general multiscale thresholds.
Logs are binary, $e(t)=\exp(2\pi i t)$, samples
uniform and independent by default.

## 1 · PROVED · IP with nonlinear twists

On $N=2m$ bits target $f=x\cdot y$ over the binary field. Allow a depth
$r$ adaptive tree reading integer functions mod six. A leaf of size
$\le2^\ell$ (count inputs, integer $\ell\ge2$) and depth $H$ has unbounded
AND/OR, NOT, arbitrary gates on $\le b$ wires, and Boolean inputs whose
Walsh expansions have denominators dividing $2^{w_0}$, $w_0\ge1$ integral.
Parities qualify. Write $w=w_0\max(16\ell^2,b)^H$.

By CRT write each path character, including zero, as $(-1)^P e(A/3)$. In some invertible binary
affine coordinates, $f+P$ is quadratic of polar rank $\ge R$ (polar means
the matrix of second differences). $A$ is a sum mod three of arbitrary
local tables, joining any two coordinates used together by an edge. Let
$D$ bound the maximum degree. Coordinates and graph may vary. Put $M=R/(D+1)$. For $M$ sufficiently large,
$$
 |\Pr[C=f]-1/2|\le 6^r\big(2^{-t/8}+2^{-\Omega(M/(tw+1)^2)}\big)
 \quad(t\ge1\text{ integral}). \tag{1}
$$
Taking $t\asymp(M/w^2)^{1/3}$ gives exponent before path cost $\Omega((M/w^2)^{1/3})$ when
this grows. With $E$ edges one can instead take $M=\Theta(R^2/(E+R))$
by fixing vertices of degree above $8E/R$ first, losing at most $R/2$ rank.
For example take cyclic distances $1,\ldots,N^{1/3}$
(rounded down), with unrelated ternary coefficients, on arbitrary dense
binary basis parities. Binary components can include arbitrary quadratic
forms on the $x$ half alone since the off-diagonal identity keeps rank
$N$. Pure ternary queries use even lifts.

### Exact equality engine

For an integer Walsh sum divided by $2^v$, called $P_0$, and any quadratic
bit $q$ of polar rank $2a$,
$$
 \Pr[P_0=q]\le (1+2^{-\lfloor a/L\rfloor})/2,\qquad L=64(v+1)^2.       \tag{2}
$$
Here $v$ is a nonnegative integer. Split the polar space into pairs by
choosing two vectors pairing to one and recurring on their orthogonal
complement. Translate away paired linear terms, fix radical bits and
complement both sides if necessary. Affine substitutions preserve Walsh
budgets. Make $\lfloor a/L\rfloor$ blocks each with at least $L$ pairs
(the empty case is trivial).

On each pair with its Walsh signs $A,B$, multiplication by $J=(-1)^{xy}$
on the integral Walsh lattice extended to rational scalars interchanges
the first two vectors of the unimodular basis
$1,2J=1+A+B-AB,1+A,1+B$ with factors $1/2,2$ and fixes the rest.
In one block tensor these bases. Its sign $J_i$ sends $u$ to
$2^{-\delta}\bar u$ where the bar swaps choices one and two, and
$\delta$ counts first choices minus second. Pick one per orbit with
$\delta\ge0$. For block bit $q_i$ put $e_0=(1-q_i)u,e_1=q_i u$.
These are bases of the projected lattices omitting zeros, since
$\bar u=2^\delta(e_0-e_1)$ and fixed orbits have only side zero.
The intersection of the original lattice with side one therefore has
basis $2^{1+\delta}e_1$.

Set $c=2^{v+1}$. Add $c^{-2}$ times this intersection to the sum of
projections. The resulting lattice $M_i$ has basis $e_0$ and
$2^{-\max(0,2v+1-\delta)}e_1$. Integral Walsh multiplications preserve
it since they preserve the original ring and the sides. The differential
$d_i:e_0\mapsto e_1\mapsto0$ preserves it and anticommutes with $J_i$.
To see $[d_i,p]M_i\subseteq c^2 M_i$ for integral Walsh $p$, on side zero
subtract $p(z+d_i z)$ from $pz+d_i(pz)$, two original lattice elements
with equal zero side. On side one the commutator vanishes.
Modulo two a pair survives for $\delta\ge2v+1$. On $l$ pairs the signed
count before choosing representatives has probabilities
$4^{-l}\binom{2l}{l+j}$ at $j$ by the generating function. The maximum
is $\le1/\sqrt{l+1}$ by induction. Thus the unpaired fraction is at most
$(4v+3)/\sqrt{L+1}\le1/2$.

On the tensor lattice use $J=\prod J_i$ and $d=\sum_i J_1\cdots
J_{i-1}d_i$. Anticommutation gives $d^2=0,dJ=-Jd$, and testing products
gives the same commutator inclusion. Modulo two each tensor summand
with a surviving pair is contractible by reversing one such pair,
giving $dS+Sd=1$ and half rank. For $G=1+d/c$,
$GpG^{-1}=p+[d,p]/c+d[d,p]/c^2$ preserves the lattice. Therefore
$cG(q-P_0)G^{-1}=cq+Jd-2G(2^vP_0)G^{-1}$ reduces to $Jd$.
Over the rationals its rank counts errors and dominates reduced rank
by minors. This proves (2).

Approximate OR by $1-\prod(1-\sum_{i\in Z}u_i)$ with $8\ell$
independent subsets at each inclusion rate $2^{-j}$, $1\le j\le\ell+1$.
For $s>0$ true inputs some rate has $1/2\le s2^{-j}<1$ and hits exactly
one with probability at least $1/(2e)>1/6$.
Zero is exact. Complement for AND, use multilinear integer interpolation
for bounded gates, and union bound at true inputs. Error is $\le2^{-\ell}$
pointwise and budget at most $w$ since multiplication adds budgets.
Interpolate strict majority on $t$ independent copies. Fixing a correct
strict majority makes the polynomial identically correct by multilinear
uniqueness, even at nonbinary other inputs. For error count $X$,
$\Pr[X\ge t/2]\le(5/4)^t2^{-t/2}\le2^{-t/8}$. Average to fix a budget
$tw$ approximant. Applying (2) also to its complement bounds absolute
sign correlation by $2\cdot2^{-t/8}+2^{-\lfloor a/L\rfloor}$ on any flat.

### Finding flats

Choose a current polar pivot pair, delete
its other graph neighbors and eliminate the pair by Schur complement. Deleting
one index costs at most two rank and elimination costs two. Thus we can
save $\Omega(M)$ pairs whose joint principal matrix is nonsingular
(reverse elimination), with no graph edges between different pairs.
Fix everything else. The ternary phase now adds separate two-bit tables.

In this pool maintain the Schur complement after successful planes.
At rank $\ge8K$ with $K=7\cdot3^4$, take $K$ disjoint units each formed
from the one or two pool pairs meeting a current nonzero entry, marking
the two coordinates of that entry. This is possible by temporary principal
deletion costing at most eight rank per unit. Set unmarked bits in the
units provisionally to zero. Seven units have identical ternary tables on
their ordered marks. On these fourteen marks there is a constant-twist
linear plane with polar pairing one. Indeed try a direction on one mark
type on a triple of units and another on either type on a disjoint triple.
Each direction repeats a change three times. If all pairings vanish,
all cross-unit entries vanish by fixing the first triple, spanning the
other four positions by triples, then fixing an outside index and spanning by
triples avoiding it (differences give even vectors and a triple is odd).
Now vary both marks in parallel on three identical units. Their three
internal pairings sum to one.

Partition the chosen units into this plane (unused bits zero) and all
other points singly. Success has conditional probability at least
$2^{2-4K}$. Keep the plane free on success, eliminate its invertible block
for rank accounting only and remove the units. Rank loss is at most
$8K+2$, including the rank-two update. Earlier free bits never enter
later tables. Run a fixed $\Omega(M)$ steps, fixing leftovers. Final
polar rank is twice the success count $a$. By iterated conditioning
$\mathbb E2^{-\lfloor a/L\rfloor}\le2(1-2^{2-4K}(1-2^{-1/L}))^{\Omega(M)}$.
Expand each residue path indicator by geometric summation (absolute
coefficient sum one), apply the flat bound, sum over paths and halve.
This proves (1).

**PROVED · Two extensions.** After branching, allow arbitrarily many
controls whose residues are known offsets plus sums of $\le b$
parity bits or allowed leaf inputs, budgeted as one extra bounded
layer in leaf size and depth. For example $S+x_i y_j\bmod 3$ for all $i,j$
with one shared dense ternary $S$ on linear coordinates gives $m^2$
ternary functions linearly independent over $\mathbb F_3$ (for linear $S$),
by distinct quadratic coefficients.

For target $\sum x_i y_i z_i\bmod2$ on three $m$-bit blocks, allow
$r$ arbitrary dense integer quadratic residue queries in the raw bits,
even with an arbitrary additional sign factor depending on $y,z$ in
each leaf. Expand paths. Cauchy in $y,z$ duplicates $x$, dropping the
extra factor. Query differences are affine in $y,z$ and the two leaf
signs multiply by one bounded XOR layer. The target becomes IP on
$|x+x'|$ pairs (binary sum), others fixed. Below $m/4$ pairs has
probability $\le2^{m/4}(3/4)^m$ by averaging $2^{-|x+x'|}$.
Apply (1)'s leaf estimate with $D=0$ and take square roots,
retaining exponent order at the new budget. With constant
leaves, Fourier expansion of an arbitrary residue-set top MOD six
costs at most six for the top, and all middle gates missing $x$ together
contribute just one unit phase before Cauchy (which equally drops it).
Only the $r$ mixed middle outputs need branching.

**EXACT OBSTRUCTION.** Without residual rank a single binary part
$3\sum x_i y_i$ reads IP. Even ternary-only $S+x_i y_i$ together with
$S$ recover every pair product: after one bounded comparison per pair,
XOR the resulting bits to compute IP.

## 2 · PROVED · Carry-free addressing

Take $h=2^d$ data bits $Y_a$ and $d$ rows of $L=\lceil h/d\rceil$
bits. Output the data bit at the address of row parities. Time and
input length are $\Theta(h)$. For $1\le k\le L/C$ with $C$ a sufficiently
large absolute constant, the minimum number of arbitrary $k$-CNF inputs
to one integer-weighted MOD six gate with any acceptance set is
$$
 2^{\Theta(d\log(L/k))}. \tag{3}
$$
Count CNFs, with no clause limit. In particular for $k\le h^{1-\delta}$
with fixed $\delta>0$ the exponent is quadratic in $\log h$.
Even $s\le h^{1-\delta}$ such gates followed by any SYM or real THR
have correlation $h^{-\Omega_\delta(1)}$ or less if their total distinct
CNF count is below $2^{c_\delta d\log(L/k)}$ ($C$ may now depend on
$\delta$). Free degree-$o(d)$ integer summands in each gate are allowed
in these lower bounds. Take $0<\delta<1$.

Leave exactly one uniform star per address row, fix all other bits
fairly, including data. The target table on the $d$ stars consists of
$h$ independent fair bits since addresses permute, conditioning only on
star positions and fixed address bits.

For one CNF first fix data arbitrarily. Under independent stars with
rate $p=1/L$, its canonical decision tree has depth at least $t$ with
probability at most $\sum_{q\ge t}(8kp/(1-p))^q$. Delete tautologies
and duplicates within clauses. Take the first clause without a true
literal, stop on an empty residual clause or if all are satisfied,
otherwise query all its stars in order before continuing. Choose one
deep path deterministically and finish the batch reaching $t$, for
$q$ total queries. Change these stars to values falsifying their
respective clauses. Record each position within its clause, batch-end
flag and actual path bit, at most $(4k)^q$ choices. Decode by taking the first fully false clause,
since earlier ones had a true fixed literal. Restore its recorded path
bits and repeat. The queried positions recover all changed stars.
The restriction probability ratio is $(2p/(1-p))^q$, proving the bound.
Exactly one star per row costs a conditioning factor at most $e^d$,
since $(1-1/L)^{L-1}\ge e^{-1}$. With $t=\lfloor\alpha d\rfloor$
and fixed small $\alpha>0$, union over the stated CNF budget now costs
$2^{-\Omega_\alpha(d\log(L/k))}$ for $C$ large and $c_\delta$ small.

On success each restricted sum is a mod-six multilinear polynomial of
degree $\le t$ by adding its accepting paths as products of literals.
There are $\le(64\cdot6^B)^s$ lists of resulting gates, where
$B=\sum_{i\le t}\binom di\le( e/\alpha)^{\alpha d}$ by weighting the
binomial sum by $\alpha^i$. Take $\alpha$ so $B\le h^{\delta/4}$.
SYM adds $s+1$ description bits. For THR the $h$ evaluations cut weight
and bias space into $\le\sum_{i\le s+1}\binom hi$ regions by Pascal
induction (each new plane splits at most its induced region count). Shift ties on this finite set. So all
possible tables have log count $\le h^{1-\delta/2}$ for large $h$.
For each table absolute sign correlation $\ge u$ with fair signs has
probability $\le2\exp(-hu^2/2)$ by exponential moments
($\cosh z\le\exp(z^2/2)$ by series). Union at $u=h^{-\delta/8}$
and average restrictions. No independence from simplification was used.

For the upper bound split each row into $\lceil L/k\rceil$ chunks.
The test for one address bit equals a constant plus the XOR of chunk
parities. Expand the product of tests and data over the binary field.
Every term is a conjunction of chunk tests and possibly a data literal,
hence one $k$-CNF by excluding false rows locally. Parity uses at most
$h(1+\lceil L/k\rceil)^d$ such inputs. This proves (3).
**EXACT OBSTRUCTION.** At $k=L$ even $h$ inputs suffice, one per
address. Unlimited CNFs always suffice by singleton expansion.

## 3 · PROVED · Testing multiscale pivots modulo a graph

Use $n=5h$ and the 91X sign $T=(-1)^{[u=0]+\sum J(x)_iJ(y)_iJ(z)_iJ(v)_i}$
where $J$ increments an $h$-bit word cyclically. A cylinder product
has four unit-disc factors missing respectively $x,y,z,v$. Then
$|\mathbb E T A|\le B=(7/8)^{h/8}$ for such products $A$.
Fix $u$ and duplicate $x,y,z$ successively by Cauchy, each time
dropping the factors missing that variable before squaring. Averaging
$v$ kills the result unless the coordinatewise product of three
independent uniform differences of permuted words vanishes, probability
$(7/8)^h$. This bounds the eighth power. Every cubic phase qualifies
by grouping monomials according to a missing block.

Consider $m$ integer quadratic phases $e(Q_i/6)$ including a constant
(spanning scores of residue gates by the six characters). Choose **any**
graph $\Gamma$ on the bits with an order having at most $D$ earlier
neighbors per vertex. Write $r(Q)$ for maximum mixed coefficient rank
over either prime on disjoint row and column sets, after multilinearizing.
Use the quotient distance
$$
 d(i,j)=\min_{H\ {\rm supported\ on}\ \Gamma}r(Q_i-Q_j-H)
$$
where $H$ is an integer quadratic with mixed edges in the graph.
Subadditivity on every rectangle gives the triangle inequality.
Put $l=\log(2mnq)$ for a dictionary of $q\ge1$ affine phases mod 12,
and $a=12^{D+1}(D+\log(2n))$. For absolute large $K$ and sufficiently
small $c$, assume $al\le cn$. A strict real score for $T$ forces
$$
 \exists i\ \forall\text{ integers }0\le t\le cn/a\ \exists j:
 t<d(i,j)\le Ka(t+l). \tag{4}
$$
Indeed failure gives a positive mean-one density within $2^{-\Omega(n)}$
of one annihilating $TU|g|^2$ simultaneously for all real scores in the
span and $g$ in the dictionary span.

Against affine twists a quadratic phase has bias at most $2^{-r/32}$. Fix outside a witnessing minor,
square duplicating rows by Cauchy, then average columns. Each absolute
factor is at most $7/8+[{\rm difference\ zero\ mod\ six}]/8$ by the
six angles. For any $j$ specified columns simultaneous vanishing costs
$\le2^{-j}$ by solving for $j$ pivot bits given the copy and other rows.
Expanding gives squared bias $\le(15/16)^r$.

Rank $\le t$ allows expansion in at most $2^{32(t+1)}$ affine phases
mod 12. At each prime take a maximum disjoint invertible minor $D_{IJ}$
of size $b\le t$. Record its $2b$ bits and as many linear interactions
with the rest. Off $I\cup J$ the off-diagonal array has symmetric
completion $D_{iJ}D_{IJ}^{-1}D_{Ij}$ by bordering (zero if empty).
It has rank $\le b$. Congruence elimination of diagonal pivots or
invertible zero-diagonal pairs expresses it as $\le3b$ scalar outer
squares (expand the square of a sum for a cross). Record one linear
form per square, using half its square with diagonal correction at
three and $\binom{v\cdot x}{2}$ on binary lifts mod four at two to
realize mixed terms. Include the affine remainder, at most $16(t+1)$
bits per prime. Expand the finite table in characters by geometric sums.

Consider sums $F$ of $s$ phases with arbitrary
coefficients, mixed terms on $\Gamma$ mod six, linear terms mod 12.
Their least expansion cost (absolute coefficient sum in this same
class) is at most $2^{O(a\log s)}\mathbb E|F|$ for $s\ge1$.
Telescope from a fair copy $z$ to $x$ in vertex order. At step $i$,
later variables are $z_{>i}$, earlier ones $x_{<i}$. Among the $s$
ratios of phase values at bit one versus zero choose the most frequent
as a **function** of earlier bits, say $b_i$. There are at most
$12^{D+1}$ possibilities. Transport the old sum by multiplying by
$b_i^{x_i-z_i}$. The difference from the new sum is
$$
 (x_i-z_i)b_i^{-z_i}(F_1-b_i F_0)
$$
with $F_j$ at the corresponding intermediate point. All transport
factors are legal phases for fixed $z$. At least $s/12^{D+1}$ terms
cancel. Fix the earlier neighbors in the bracket and the remaining
terms each collapse to one phase since the ratios are then constants.
Restore by point indicators (Walsh cost one). Each level costs at most
$1+2n2^D$ times the previous relative cost since the base averages
$|F(z)|$, the bracket costs in mean at most $2\mathbb E|F|$ after
averaging $z$ and earlier bits, and summing neighbor restrictions loses
at most $2^D$. The bit difference costs one. Induct down to a single
term in $O(12^{D+1}\log s)$ levels.

On failure of (4), choose an empty annulus per center. In decreasing
inner radius take the inner closed ball whenever its center remains
uncovered. These balls cover disjointly since each later chosen center
lies beyond the earlier outer radius, more than twice the earlier
inner one. Enlarge the score span by dictionary pair quotients.
Write any member as $\sum_i e(Q_i/6)F_i$ over selected centers.
For inner radius $t_i$, each amplitude has at most
$mq^2 2^{32(t_i+1)}$ graph terms by the quotient definition. Thus its
cost is at most $A_i M_i$, $M_i=\mathbb E|F_i|$,
$A_i=2^{C a(t_i+l)}$ for an absolute $C$. Every cross inner product
has modulus at most $M_i M_j/(2m)$ by the bias bound, since subtracting
graph phases cannot reduce rank below quotient distance and $K$ can
dominate $C$. Squared norm is therefore $\ge\sum M_i^2/2$.
Total quadratic phase cost is $\le L\|\cdot\|_2$ with
$L=\sqrt{2m}\max A_i$ and $L^2 B$ exponentially small by choice of $c$.

For orthogonal projection $P$ onto the enlarged span this gives
$\|PT\|_2\le LB$ by duality and $\|PT\|_\infty\le L^2B$.
Normalize $1-T\operatorname{Re}PT$ by its mean. Projection orthogonality
against the real member $U|g|^2$ gives the assertion. Evaluation on
errors or ties is injective on the dictionary span since a nonzero
kernel element $g$ gives strictly positive weighted pairing.

**PROVED · Test case.** Polynomially many phases within quotient radius
$o(n/a)$ of one phase fail (4) when $a\log n=o(n)$ (by diameter), even
with independent graph perturbations and low-rank errors up to
$D\le(\log_{12} n)/3$. The zero pivot and binary matching prefixes of
lengths $1,2,4,\ldots\le n/2$ have ordinary distances equal to these
lengths (one crossing per edge), so for every $0\le t<n/4$ a neighbor
lies in $(t,2(t+1)]$ (ordinary multiscale pivot), yet have quotient
diameter zero on the matching even with polynomially many graph phases.
**OPEN.** Persistent pivots across all quotients.

## 4 · PROVED · Filtered $U^4$

Write $\epsilon$ for the supremum of $|\mathbb E ZA|$ over cylinder
products of §3. For **every** 1-bounded $Z$ on four vector blocks
and optional auxiliary coordinates over a prime field,
$$
 \|Z\|_{U^4}^{16}\le\epsilon. \tag{5}
$$
The left side averages the product of $Z$ at $X+\sum_{i\in S}H_i$ over all
subsets of four directions, conjugating for odd size. It is nonnegative
by averaging the last direction as a square. Replace block $i$ of $H_i$
by $Y_i-X_i$ with independent uniform $Y_i$. Fix the $Y_i$, off-diagonal
direction entries and auxiliary base and direction coordinates. Every
nonempty vertex misses $X_i$ for any $i\in S$. Group these factors by
one such index. The empty vertex is $Z(X)$. Apply the cylinder bound,
allowing auxiliary-dependent factors (choose them separately for each
auxiliary base value to align the conditional averages).

Thus for $Z=TV/C$, $|V|\le C$, with $V$ a sum of cubic phases of cost
$L$, the bound is $(LB/C)^{1/16}$ on the norm by §3. On uniform trits
use $T=e(\sum xyzv/3)$ with coordinatewise products and $B=(19/27)^{h/8}$
by the same three duplications. For clarity, the star-walk filter cost is $2^{O(rD)}$ even without pointwise approximation.
Take symbols $a_i\in\{0,\pm1\}$ reading $\le d_i$ cubic residues mod six,
$d_i\ge1,D^2=\sum d_i^2$. Both $a_i,1-a_i^2$ cost $\le6^{d_i}$
by finite Fourier expansion. In a rooted star walk with branch lengths
$d_i$, kill at earlier nonzero tips for position $j$. Root return at
step $l$ costs $\le6^l$ by averaging original walks times $1-a_i^2$
for distinct visited earlier tips. Thus any convex mixture of root
entries of Chebyshev polynomials through degree $\lceil8D\rceil$
of this killed transition costs $2^{O(D)}$ since
$T_{l+1}=2xT_l-T_{l-1}$ gives coefficient sum $\le3^l$.
Divide by any constant $\ge2/3$ to get $R_j$. Then
$V=\sum_j a_j R_j^{2r}$ has the claimed cost for integer $r\ge1$
by multiplication and at most $D^2$ terms. Use (5) at any
$C\ge\max(1,\|V\|_\infty)$.

Note: the matrix-fitting inverse route in 000210 invokes external BSG/PFR/$U^3$ tools; (5) above is direct.
**EXACT OBSTRUCTION.** Taking $V=C=1$ leaves nonzero binary mean
$(1-2^{1-h})(7/8)^h$ at $h>1$ by averaging the last binary leg.

## 5 · PROVED · Four-linear rank with constant $58\cdot21^3<8^8$

Self-contained specialization (cf. 000211): curry the
fourth leg into the output, giving trilinear $F$ on dimensions $n_i$
of sum $n$ over a field of size $Q$. Write $r=-\log_Q\Pr[F=0]$ and
$P$ for least number of products of a scalar multilinear form on a
nonempty subset of the three legs with a vector multilinear map on
the complement. Linear substitutions and output projections cannot
increase either rank (fix other legs and count kernels). Get $r\le P$ by
zeroing each scalar factor at its last participating
leg in order, paying at most $Q$ per homogeneous linear equation.
A multiaffine map vanishes no more often than its full multilinear
part since in each leg we may drop terms independent of it by the coset bound.

Suppose $Q\ge2^{21}$. Work with three parameters $\tau$ and
$R=K[e_1,e_2,e_3]/(e_i^2)$ over this field $K$, with positive-degree
ideal $I$. Put $\eta=1/64,\theta=\eta/12$. If a polynomial matrix
$L$ on $b$ columns has individual degrees $\le\theta B$ for even
$B\le Q$, write $\rho=\mathbb E\operatorname{rank}L(\alpha)$ for
uniform $\alpha\in K^3$. Let $N$ be its polynomial kernel of individual
degrees $<B$. Then
$$
 \mathbb E\dim N(\alpha)\ge b-(1+\eta)\rho,\qquad
 \mathbb E\dim N(\alpha+e)\ge8(b-(1+\eta)\rho).
$$
Indeed generic rank $g$ over rational functions satisfies
$\rho\ge(1-\theta)^3g$. Specialize one variable at a time. In a maximal
nonzero minor each rank drop costs that many roots with multiplicity
by column elimination at the point, total at most current rank times
$\theta B$. Impose only $g$ generically spanning rows, costing at most
$g((1+\theta)B)^3$ linear conditions on $bB^3$ coefficients.
Use $((1+\theta)/(1-\theta))^3\le1+\eta$. Evaluation on a translated
grid of side $B$ is injective, as is evaluation at grid points plus
$e$ for side $B/2$ by univariate double-root counting and tensoring injections.
Sum image dimensions and average translations to conclude.

Draw $u$ uniformly among zeros of $F$. For $i=3,2,1$ choose $f_i$
uniformly in that kernel for
$L_i(v)=F(u_{<i},v,f_{>i})$, $B_i=2\cdot1024^{3-i}$.
Later bounds sum to $\le\theta B_i$. Draw independent $\alpha$ and put
$p=f(\alpha),\hat p=f(\alpha+e)$, $\rho_i=\mathbb E\operatorname{rank}
L_i(\alpha)$, $\rho=\sum\rho_i$. Both points solve the triangular system
$G(x)=(F(u_{<i},x_{\ge i}))_i=0$ by construction.

Use entropy in base $Q$ (chain rule by factoring probabilities,
conditioning decreases entropy and uniform maximizes it by concavity
of $-x\log x$). Given $(u_{<i},p_{>i})$, both $u_i,p_i$ lie in the
known kernel at $\alpha$, so each conditional entropy is at most
$n_i-\rho_i$. Given $(u,\alpha,f_{>i})$, entropies of $p_i,\hat p_i$
are at least $n_i-(1+\eta)\rho_i$ and eight times that respectively,
by uniform images. Starting with entropy deficit $r$ from $n$ for $u$,
each replacement by $p_i$ increases deficit by at most $\eta\rho_i$
and the previous deficit is at least $\rho_i$. Thus $\rho\le
3(1+\eta)^2r\le4r$. Chaining backwards and subtracting the entropy
of the constant terms gives
$$
 H(\hat p\mid u,p)\ge8(n-(1+\eta)\rho)-(n-\rho).
$$

Let $s=\operatorname{rank}G'(p)$, so $\mathbb E s\ge\rho$ by its
diagonal blocks. Count solutions $G(p+z)=0$ on $I^n$ as
$Q^{7(n-s)-t}$. Translate $p$ to zero. Use $s$ components $g_i$ with
independent linear parts and complementary linear coordinates $w$
as new coordinates. Invert through degree three by inverting the
linear part then successively subtracting each homogeneous error in
those coordinates. Higher degrees vanish on $I$. Group terms divisible
by a new component to get
$G=\sum g_i M_i+\kappa(w)$ through degree three. This coordinate
bijection makes $Q^{-t}$ the probability $\kappa=0$ on $I^{n-s}$,
so $t\ge0$.

Extract $e_1e_2e_3$ at $\sum e_i y_i$. Each product contributes at most
seven partition terms by assigning a nonempty subset to $g_i$.
For $\kappa$ evaluated on uniform ideal vectors, fix coefficients of
degree two and three. Its top coefficient is multiaffine in the three
singleton vectors since repeated indices vanish. Its trilinear part
is exactly the extraction on singleton inputs. The coset bound thus
gives this extraction analytic rank $\le t$, also after composing
with $w$. Restrict $y_i$ to leg $i$ and project onto the first group
of equations to recover $F$ itself, with the same decomposition bounds.

The count bounds conditional entropy above by $7(n-\mathbb E s)-
\mathbb E t$. Hence $7(\mathbb E s-\rho)+\mathbb E t\le8\eta\rho\le r/2$.
Maximizing $P/r=C$ among nonzero maps of these dimensions gives
$Cr\le29r+Cr/2$ by subadditivity and the decomposition, so $C\le58$.

For base size $q$ extend by degree 21 (in a splitting field the
$q^{21}$ distinct roots of $X^{q^{21}}-X$ form the required field
by Frobenius, containing the base). Expand uniform inputs in a basis.
Vanishing on all $21^3$ base triples suffices. Replicating each leg
in turn raises the previous probability to at worst its 21st power
by conditioning on other legs and convexity. Thus extended analytic
rank is at most $21^2r$. On base arguments project the output back
by a linear map fixing base scalars. Expand the scalar factor of
each product in the basis, costing at most 21 products. This proves
the constant. In particular partition rank of a direct sum is at
least the sum of partition ranks divided by that constant since zero
probabilities multiply.

## 6 · PROVED · Coded outputs, shared selectors and overlap

For $k=3,4$ players missing respective legs of a vector of $s$ $k$-linear
forms over a prime field, put $r_b$ equal to analytic rank of combination
$b$ (contract all but last). Each nonzero output character pairs with
cylinder products by at most $D_b=p^{-r_b/2^{k-1}}$ by §3's duplications,
since uniform differences replace the first $k-1$ legs by multilinearity.
For four players one may substitute partition rank divided by §5's
constant. A worst-case $c$-bit blackboard protocol with transcript output
has joint success
$$
 \le p^{-s}(1+2^c\sum_{b\ne0}D_b).
$$
Fix independent coins. Each transcript is a cylinder intersection
checking each sender's lines. Fourier-expand equality, count frequency 0
once and sum over $\le 2^c$ transcripts. On independent instances ranks add
over nonzero positions, giving $\prod_i(1+(p-1)p^{-r_i/2^{k-1}})-1$.

Set $h=2^{s-1}$, $N=2^h$, $m=sh$, $s\ge3$. Use $m$ independent binary
forms $F_i$, one per column of the list $(1,a)$ for all $(s-1)$-bit
$a$, repeated $s$ times. Sum each form times its column to give $Y$.
Use $xyz$ on bits for three parties, or $(x\cdot z)(y\cdot v)$ on
two-bit legs for four. Contraction probabilities are $3/4$ and $23/32$
(the latter fails with probability $(3/8)(3/4)$). Every nonzero mask
uses at least half the list by balance, so $D_b\le2^{-\Omega(m)}$.
Even the one bit $Y_1+Y_2Y_3$ needs $\Omega(m)=\omega(\log N)$ bits
for constant advantage since its sign expands in four nonconstant characters
by the two-bit Walsh table. Sum correlations over transcripts as above.


**PROVED.** Over $\mathbb R$ or $\mathbb C$, the 4-leg sign of $Y_1$ needs
$\ge10^m$ shared pure summands (each a product of one scalar function per
leg, with arbitrary shared output coefficients). Flatten across $xy|zv$:
one copy is all-ones minus $2B\otimes B$, with $B$ the 2-bit dot-product
matrix of rank 3 (nonzero block is permuted off-diagonal). Subtracting the
zero row gives rank 10, then tensoring exceeds the leg alphabet $4^m$,
escaping shared diagonal representations (no general price claim).

Suppose $M$ Boolean cylinder intersections have max overlap $1\le t\le M$
(capping any loose bound at $M$; cf. shallow XOR decompositions in 000161).
Their XOR sign $\prod(1-2A_j)$ costs $\le\sum_{i\le t}2^i\binom Mi\le(2eM/t)^t$
(weighting at $t/(2M)$). Constant advantage on $Y_1$ or its nonlinear
variant forces $t\log(2eM/t)=\Omega(m)$, matching $t\le m$ chunks for $Y_1$
(each a disjoint sum of $2^{O(\lceil m/t\rceil)}$ products by enumerating one leg).
**EXACT OBSTRUCTION.** With leg alphabet $N$, revealing one leg to the
player missing it and writing the bit uses at most $\lceil\log N\rceil+1$
bits, sharp in order for the 3-party $h$-bit $xyz$ sum family; coded gains
use larger legs.

