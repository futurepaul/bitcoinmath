# Seam 86X · Private pairs and simultaneous scales

Logs are binary except for ln. Averages are uniform by default.
Loop 2 gives logarithmic NOF bounds for typical Latin tables, Loop 4
for explicit sparse tensors. Loop 5 proves $\Omega(h\log^2 h)$ wires.

## 1 · TRY 3, N to X. A sharp core cap inside cylinder pieces

Let $L:X\times Y\to Z$ be Latin, so any two entries of a triple
$(x,y,L(x,y))$ determine the third. Initially all sides have size $N$.
A selection $S$ is free if its three pair projections form no other
triangle. Equivalently it is a cylinder intersection (an AND of three
pair tests) contained in the graph. Indeed projecting and intersecting
can only shrink the defining tests. In a box restriction keep only
surviving triples and recompute projections. This preserves freeness.

At middle $y$ the first and last neighborhoods $A_y,B_y$ are matched
bijectively. For $x\in A_y$ the allowable last positions are
$$
 D_{xy}=B_y\setminus\bigcup_{v\ne y:x\in A_v} B_v .
$$
Otherwise the outer pair closes a false triangle at $v$. Thus for every
$U\subset A_y$, the union of its lists has size at least $|U|$, and the
other middles containing all of $U$ occupy at most $|B_y|-|U|$ of $B_y$.
In particular the full Cartesian product of the two incidence relations (with every solution present) fails already for one $x$. In each
factor first and last incidence with $(v,s)$ require
$t+s=u\cdot v, t'+s=u'\cdot v$ over a field of order $q$. If consistent
there are at least $q^{b-1}$ solutions in vector dimension $b$ by
subtraction. For two factors of dimensions at least two no list survives.

Write $M=|Y|, P=|Z|$ locally. Cap extensions of **every** $u$-set of
first vertices, $u>0$. If $k$ middles extend it, each has $u$ reserved
positions private among those middles. They are all disjoint. For any
$i$ of the middles the other reserves make an empty rectangle in the
last projection of area $iu(k-i)$. Thus with maximum empty relative
area $\tau$,
$$
 ku\le P,\qquad u\lfloor k^2/4\rfloor\le\tau MP.
$$
With $K_u$ the largest admissible $k\le M$, summing $k(k-1)\le k(K_u-1)$ over cores gives
$$
 \sum_{y\ne v}\binom{|A_y\cap A_v|}u
 \le (K_u-1)\sum_y\binom{|A_y|}u
$$
when $K_u\ge1$. The area constant is exact even for free selections.
In a sufficiently large cyclic addition table take $Y=[0,k-1]$,
$U=\{0,k,\ldots,(u-1)k\}$. For each $y$ take the pairs from $U$,
and for each of $b$ common last values $z=(u+j)k$, $1\le j\le b$,
add $x=z-y$ at $y$. These extra first vertices are globally distinct
and outside $U$. Every matched pair is private, so the selection is free.
On the used last vertices holes use only other reserves.

Here is a simultaneous decomposition. Suppose ambient Latin mass
(count divided by $N^2$) on every box is at most relative volume plus
$\eta$. Split a box with a hole of relative area $>\tau$ in any
projection into the two boxes outside the hole (first coordinate
outside its side, or inside with second outside). Iterate on unresolved
pieces for $s$ rounds. They have total volume at most $(1-\tau)^s$,
so lose at most $(1-\tau)^s+2^s\eta$ mass by discarding them. All
remaining pieces obey the caps in every orientation.
At regular degree $pN$, $p=2^{-l}$, in a full box the displayed factorial bound divided by $N^2\binom{pN}u$
costs $(K_u-1)/N$. To get even $(Cp)^u$ from this cap alone at
$u=16l$ and $l^2=o(\log N)$ requires $\tau\le 2^{-\Omega(l^2)}$
for fixed $C>0$ and growing $l$, by trying $k=\lceil 2N(Cp)^u\rceil+2$.
The estimate with $\eta=N^{-c}$ only budgets $O(\log N)$ rounds,
insufficient for example at $\log N=l^4$.

## 2 · Count the private completions together

With probability tending to one a uniform Latin square has box error
$O(N^{-1/4})$ and **every free selection has size $O(N^{5/3})$**.

First there are at least $(N/e^2)^{N^2}$ squares. For a nonnegative
matrix with row and column sums one, form the product $f$ of its row linear forms. It has capacity
$\inf_{x_i>0} f(x)/\prod x_i\ge1$ by weighted AM-GM (concavity of ln).
It is stable, meaning nonzero if all imaginary parts are positive.
Extracting the coefficient linear in one variable preserves stability
and loses at most a factor $e$ in capacity.

A coefficient limit of stable polynomials of bounded degree
is stable or identically zero. At a zero inside restrict to a
complex line through it where the limit is nonzero as a polynomial.
On a small disk the approximants have no zeros. Factoring about its
center, each normalized factor is $1-z/r$ with $|r|$ at least the radius,
so vanishing constant terms in the limit force every coefficient to
vanish. Polynomial factorization follows by minimizing modulus (it grows
at infinity, and at a positive minimum the first nonconstant Taylor term
can be directed opposite the value to decrease it), then dividing.
Thus real specialization follows by limits. The leading coefficient
in a variable of positive degree is stable by sending that variable
to $iR$ and dividing by its top power. Hence at upper half-plane
values of the others the degree persists. The logarithmic derivative
is a sum of reciprocals of differences from roots, with negative
imaginary part. Differentiate and specialize at zero to extract.
For positive real remaining arguments the univariate polynomial $g$
has only nonpositive real roots by specialization, conjugation and
nonnegative coefficients. If $g(0)>0$ then
$g(t)\le g(0)\exp(tg'(0)/g(0))$ for $t>0$ by factoring, so
$\inf g(t)/t\le e g'(0)$ (also for constant $g$). At a zero constant
term take the limit at zero. This proves the capacity claim, excluding
identically zero outputs at positive capacity. After all extractions
we counted weighted perfect matchings. For a $d$-regular allowed board
divide by $d$ to get at least $(d/e)^N$ matchings on the original board.
Fill Latin rows successively with symbols matched to columns, degrees
$N$ down to one. Use $\ln N!\ge N\ln N-N$ by integration.

Use nats in the next count. For any nonempty family of completions with $t$ fixed entries, assign
weights $w_{ij}(a)\in[e^{-1},e]$ to possible symbols, mean $m_{ij}$
over all $N$. Its log size plus the mean sum of log weights on
unfixed cells for a uniform member is at most
$$
 \sum_{ij\ \mathrm{unfixed}}(\ln(Nm_{ij})-2+O(N^{-1/2})).
$$
Indeed reveal unfixed cells in decreasing order of independent uniform
priorities on $[0,1]$. Log size is summed conditional entropy by factoring
probabilities given the order. Entropy plus mean log weight costs at
most log available weight by Jensen applied to weight divided by
probability. Conditional on the full square and current priority $u$,
every other symbol needs both its distinct row and column blockers
unrevealed, probability at most $u^2$. By Jensen the cost averages at
most $\int_0^1\ln(e+Nm_{ij}u^2)du$. Replacing $e$ by zero costs
$O(N^{-1/2})$ by scaling, since $\ln(1+v^{-2})$ is integrable at zero
and infinity.

With no fixed cells take log weights $\lambda$ on a box, zero elsewhere.
For symbol fraction $a$ in the box, $\ln(1+a(e^\lambda-1))\le
a\lambda+2\lambda^2$ for $|\lambda|\le1$ by Taylor expansion.
Apply the estimate to squares deviating in a specified direction by
$D N^{7/4}$ entries, with $\lambda=\pm N^{-1/4}$ of that sign.
Their probability is at most $\exp((O(1)-D)N^{3/2})$. Choose $D$
large and sum over at most $2^{3N+1}$ tests.

With unit weights any $t$ prescribed entries cost probability at most
$(e^2/N)^t\exp(O(N^{3/2}))$. For a free selection of size $t$ choose
the two projections at $y$ in at most $(eN^2/t)^{2t}$ ways by the
factorial estimate. Now $\sum_{xy:x\in A_y}|D_{xy}|\le N^2$, since
each outer pair occurs in at most one list. Thus all assignments cost
at most $(N^2/t)^t$ by AM-GM, ignoring even injectivity. The union bound
becomes
$$
 \exp(O(N^{3/2}))(e^4 N^5/t^3)^t .
$$
Take $t=\lceil 5N^{5/3}\rceil$ and use heredity under deleting triples.

In three-party number-on-forehead communication each speaker sees one
pair. A fixed accepting transcript imposes three pair tests by grouping
messages by speaker. Thus even a nondeterministic cover needs
$\Omega(N^{1/3})$ cylinders, or $(\log N)/3-O(1)$ bits.
Over a fixed field of order $q$, a sum of $r$ products
$a(x,y)b(x,z)c(y,z)$ nonzero precisely on the graph gives at most
$q^{2r}$ accepting cylinders by fixing both vectors of first factors
$a,b$ and testing the remaining pair. Hence support rank and exact
indicator rank are $\Omega_q(\log N)$. Public random equality of
$L(x,y)$ and $z$ takes constant bits by comparing two independent fair
random bit labels (false acceptance $1/4$). The logarithmic lower
bound for the $\mathrm{SL}_2$ graph remains open.

## 3 · A product code from Laurent series

Take $q=32$, $F$ of order $Q=q^2$, and $d=q^n$. There is an
$F$-linear code of dimension $m=64d$ on $l=q(q-1)d$ coordinates
such that the span of componentwise products of three or four words has
distance at least $l-512d$.

Use characteristic two and an algebraically closed constant field $K$
algebraic over the binary field. One can build it by repeatedly taking
finite splitting fields of all polynomials of bounded degree over the
current finite field, increasing the bound (adjoin roots by quotienting
by irreducible factors). Roots of $X^Q-X$ form $F$ by Frobenius and
have no repeats by differentiation, likewise for $q$.
Start with $x_0=t$ and adjoin successively
$$
 x_{i+1}^q+x_{i+1}=f(x_i),\qquad
 f(x)=x^q/(1+x^{q-1}),\qquad i<n.
$$
Use the monomial basis in $x_1,\ldots,x_n$ with exponents below $q$.

At $t=\beta$ use Laurent series with parameter $s=t-\beta$, at infinity
$s=1/t$. Order means smallest exponent, regular means nonnegative order.
Extending coefficients of the tower from $K(t)$ to these series gives
a product of series fields by the following rules on each current branch
(parameter $s$ denotes its current parameter).

* For regular right side the equation splits into $q$ series roots.
Choose the constant then solve successive coefficients, as the $q$-th
power only uses earlier ones. Evaluation identifies the algebra with
the product by interpolation, and the basis change has determinant a
unit (invertible modulo $s$ since constants differ). Translating the
unknown by any series to reach this case has unit triangular matrix.
* For right side $g$ of order $-1$, put $v=1/x_{i+1}$. Then
$1/g=v^q/(1+v^{q-1})$ determines $s$ as series of order $q$ in $v$
by recursively inverting a series with nonzero linear term. The field
of $v$-series has basis $1,s/v,\ldots,s/v^{q-1}$ over the $s$-series.
Their orders represent all residues modulo $q$, hence independence,
and successive leading-term subtraction represents every series,
using only regular coefficients for regular series. This realizes
the degree $q$ quotient as a field and the regular basis costs
determinant order $q-1$ relative to powers of the new unknown.

Infinity always follows the second rule since $f(x)-x$ is regular at
a pole. Thus the global successive quotients really are fields of
the stated degrees (they inject after scalar extension by the monic
power basis). At finite constants outside the field of order $q$
all steps split regularly, since a nonzero finite value of $f$ gives
roots outside that small field. At nonzero small-field constants the
first pole is simple by differentiation, as are all later poles.

At zero one branch continues with zeros of orders $q^i$. Suppose
$x_k$ first takes a nonzero constant $a$, $k\ge1$. Then $x_k-a$ has
the same order as $f(x_{k-1})$. Modulo regular terms,
$$
 f(x_k)=x_k^{q+1}/f(x_{k-1})
 \equiv a^2(1/x_{k-1}^q+1/x_{k-1}).
$$
Translate by $a^2/x_{k-1}$ and split. The next right side is congruent
to that translation. At earlier zero values
$1/x_j\equiv1/(x_j^q+x_j)=1/x_{j-1}^q+1/x_{j-1}$ for $1\le j<k$.
Hence there are $k$ split steps using translations down through $a^2/t$,
then simple-pole steps starting at $i=2k$.

At each base point let $c_i$ be the order in the base parameter of
the determinant of a regular product basis relative to the global
monomials at height $i$. Then $c_0=0$ and
$$
 c_{i+1}=q c_i+(q-1)\#\{\text{simple-pole branches at step }i\}.
$$
Indeed first copy the old change $q$ times. A unit change over each
regular series ring stays invertible over the base regular ring, and
multiplication by a branch parameter has cokernel one constant, hence
determinant order one. Here and below inclusion of full series lattices
(free regular modules spanning the space) costs codimension equal to
relative determinant order. Pivot on an entry of least order and clear
its row and column by regular operations, reducing to powers of the
parameter on the diagonal.

Consequently $c_n/d\le1$ at each nonzero exceptional point including
infinity. At zero it is at most
$\sum_{k\ge1}(q-1)q^k q^{-2k}=1$, since $(q-1)q^k$ branches first
ramify at step $2k$ and never split again.

Require regularity everywhere except infinity, allowing there pole
order $M=128d$ in the final parameter. At the $q+1$ exceptional base
points this prescribes lattices with total determinant order
$\sum c_n-M$. To see the dimension count, allow each monomial
coefficient poles up to order $R$ at each exceptional point and none
else. This gives $d(1+(q+1)R)$ parameters by partial fractions
(or a common denominator). For large $R$ the expanded local modules
contain the prescribed ones, hence intersecting all conditions costs
at most $d(q+1)R+\sum c_n-M$. Outside these points the monomials
are regular. This leaves more than $64d$ dimensions. All conditions
are invariant under raising constants to power $Q$, which permutes
branches and preserves orders. In the rational partial fraction basis
the unique reduced echelon basis is therefore fixed and defined over
$F$. For an algorithm simply increase $R$, imposing the finitely many
negative-coefficient conditions below the allowed orders by series
expansion, until dimension $m$ is reached or exceeded.

Evaluate at all branches over $t\in F$ outside the small field.
Here $f(t)=t^{q+1}/(t^q+t)$ lies in the nonzero small field and
$u^q+u$ maps $F$ onto that field by kernel size, so all $l$ evaluations
lie in $F$. A nonzero function with only infinity pole of order at most
$4M$ vanishes at most $4M$ times there. Indeed its multiplication
determinant over $K(t)$ is nonzero, regular at finite points and thus
polynomial, of degree at most $4M$ by the branch-parameter determinant
calculation. Each zero at split points contributes at least one to
its order by the product decomposition. Taking any $m$ independent
functions (first echelon rows, for instance) now proves both injectivity
and the claimed product distance.

## 4 · Sparse coupled output and dense slots

Write $C$ for this code and $E$ for the product span above, $e=\dim E$.
Each input has a mask in $E$ and $2r$ words from $C$,
$r=128$. Name the positions $x_i,x'_i$ on the first side, $y_i,y'_i$
on the second, $z_i,w_i$ on the third. Accept if the sum of the three
masks plus
$$
 \sum_{i=1}^r (x_i y_i z_i+x_i^2 y_i w_i+x'_i y'_i w_i)
$$
is zero. Each pair has fraction $Q^{-e}$ completions. We have $e\ge m$
by taking cubes of words forming the identity on $m$ independent
evaluation positions (choose independent columns of a generator).
Thus density is polynomially small in side size $N=Q^{2rm+e}$.
Check two public random positions with constant communication.
Error is at most $(512/992)^2<1/3$ by distance.

On those $m$ positions sum the masked coordinates and apply a
nontrivial additive sign character (any nonzero binary linear bit in
the exponent). This sign is one throughout acceptance. Every product
of three unit-bounded pair functions has absolute correlation at most
$(2/Q)^{rm/4}$ with it. Freeze masks, primed words and $w$, absorb
all remaining lower terms into pair functions. We are left with $rm$
independent triples and phase $\chi(\sum xyz)$. Cauchy first over
$(x,y)$ removes their pair factor and doubles $z$ to $z,z'$. Cauchy
over $(x,z,z')$ removes the first-third factors and doubles $y$ to
$y,y'$. Now averaging $x$ vanishes unless every
$(y-y')(z-z')=0$ by translating a nontrivial character. This costs
at most $(2/Q)^{rm}$ for the fourth power. Consequently the number
of accepting cylinders is at least $Q^{-e}(Q/2)^{rm/4}=N^{\Omega(1)}$
since $e\le992d$. The same transcript and field argument of Loop 2
gives $\Omega(\log N)$ nondeterministic bits and fixed-field support
and exact rank. Sending one input gives logarithmic deterministic cost.

**Separate linear slot result.** There exist sign arrays $T$ on three
$n$-sets satisfying for all unit-bounded complex $b,c$
$$
 \sum_{xy}|\mathbb E_z T_{xyz}b_{xz}c_{yz}|^2\le C n.
$$
Indeed use independent fair signs and dualize against a complex unit
Euclidean vector on $xy$. For fixed choices the real and imaginary
parts have coefficient square sum at most $1/n$. Thus the probability
of magnitude above $A\sqrt n$ is at most $4\exp(-A^2n^2/4)$ by
exponential Markov using $\cosh t\le\exp(t^2/2)$ from the series.
Net the three unit balls (Euclidean, sup, sup) at radius $1/6$.
Each needs at most $13^{2n^2}$ points by packing disjoint half-radius
balls inside the enlarged ball and comparing volumes. Choose $A$ large
and telescope one argument at a time, losing at most half the supremum.

For binary vector alphabets this forces $\Omega((1-\delta)n)$ slots
for mean square error $\delta$. Use arbitrary coefficients on $xy$
and characters in $z$ of frequency $u(x)+v(y)$, with a common unit-modulus
pair-product multiplier. Divide it out. After merging repeated frequencies
at each cell, orthogonal projection bounds captured energy by the sum of
squared target Fourier coefficients at proposed frequencies, each of mean
square at most $C/n$ by the estimate (distinct cell characters are orthogonal).
Exactly $n$ suffice by Fourier expansion. Even require all slices
orthogonal up to scaling by enlarging inputs to $(x,a),(y,b),(z,c)$
and multiplying by the sign of
$x\cdot b+y\cdot a+z\cdot(a+b)+c\cdot(x+y)$.
In each fixed slice different main indices cancel over the opposite
spare, different spares at equal main index over the opposite main.
Freeze spares by averaging to recover the lower bound (characters
restrict and may merge). The bound is linear in the original $n$.

## 5 · One Fourier test across scales

On $h$ blocks of $w+1$ independent fair bits let the target sign be
parity of full products. Take any residue test modulo three or six of
an integer weighted sum with offset of XORs of width at most $w$ ANDs
of literals. Count all incoming XOR wires $W$ with multiplicity,
allowing shared bottoms. For fixed $w\ge1$ and absolute sign correlation
$\rho>0$,
$$
 W=\Omega_{w,\rho}(h\log^2 h).
$$
Orient the test positively. Work first on $m$ blocks with all ANDs
local to individual blocks. Write $H=\log m$, $b_i$ for the number of
blocks touched by gate $i$, $Q=2^w$, $\alpha=1/(8Q)$. Suppose
$\sum b_i\le m H^2$, absorbing constant gates. Freeze the last $w$
bits per block randomly. Gate bits are affine on remaining bits.
For a designated subset form the matrix of their binary linear rows,
then the linear row for parity of the score (zero for modulus three),
then the target row. Each column's $Q$ options XOR to the last unit
vector $e$ (the target coefficient is one only on all ones), since each gate coefficient has degree below $w$ on frozen
bits and every such monomial occurs evenly often.

Let $f(v)=v\log(\exp(1)/v)$ for $0<v<1/2$, extended by zero at zero
and two above or at $1/2$. If $1\le t\le m^{1/3}$ is integral and
$$
 2+\sum_{i\ \mathrm{designated}} f(tb_i/(\alpha m))<tH/2, \tag{1}
$$
then except with probability $2^{-\Omega_w(m)}$ there are at least
$c m/t$ disjoint subsets of at most $2Qt$ columns summing to $e$,
for some $c=c(w)>0$.

In any fixed subset missing at most $\epsilon m$ columns,
expose in order. Mark columns not sums of at most $2t$ earlier ones.
Among the marked columns no nonempty sum of length at most $2t$ vanishes
by its last index. If $r\ge\alpha m$ were marked, the $t$-subsets would
have distinct sums, giving uniform sum entropy
$\log\binom rt\ge t\log(r/t)>tH/2$ for large $m$ by the product
formula. But each designated bit is one with probability at most
$tb_i/r$ by expected touches, hence costs at most its term in (1)
by $-(1-p)\ln(1-p)\le p$. Entropies sum to an upper bound by Jensen
applied to the ratio of product law to joint law. This contradicts (1).

Until $e$ has a representation of length at most $2Qt$, conditional
mark probability is at least $1/Q$, since otherwise all options could
be represented using earlier columns. Count marks or automatic successes
after representation. Expected two to minus their count is at most
$(1-1/(2Q))^{(1-\epsilon)m}$ by conditioning. Failure thus costs at
most this times $2^{\alpha m}$. Choose $\epsilon<1/4$ with
$f(\epsilon)<1/(8Q)$. Union over at most $2^{mf(\epsilon)}$ subsets
by expanding $(1+\epsilon)^m$ and keeping small sizes. Repeatedly
represent and delete until over $\epsilon m$ deletions, giving
$c=\epsilon/(2Q)$.

Now put $T_j=m2^{-j}$ for integers $H/8\le j\le H/4$, designate
$b_i>T_j$ and use $t_j=\lfloor\lambda 2^j\rfloor$ for a sufficiently
small **constant** $\lambda>0$. Call scales satisfying (1) good.
If at least $H/20$ are good, retain every fourth good scale, $k\ge H/80$
starting with the first. With exponentially high probability all
disjoint families exist together. Process retained scales in decreasing
$j$, choosing
$$
 n_j=\lfloor c T_j/(2\lambda)\rfloor
$$
directions from each family independent of all those previously chosen.
Indeed previous dimension is at most $cT_j/(30\lambda)$ by geometric
summation and the new family is internally independent by disjointness
with size at least $cT_j/\lambda$.

Partition the free cube into cosets of the combined span. In direction
coordinates the target is full parity up to sign; for modulus six score
parity is constant, while for modulus three no parity branch is needed. Give each coordinate at scale $j$ weight $1/\sqrt{k n_j}$.
Total squared weight is one. Each gate frequency vanishes at scales
$T_j<b_i$, and on each other scale hits at most $b_i$ coordinates
by within-scale disjointness. Its support therefore has squared weight
$$
 \sum_{j:T_j\ge b_i}\frac{|\mathrm{hits}_j|}{k n_j}
 \le \frac{6\lambda}{ck}
$$
by geometric summation for $b_i>0$. No cross-scale disjointness is needed.

Over the ternary field a bit equals its sign minus one. On the fixed
parity branch the computed sign is a degree at most two polynomial
in the ternary score by residue indicators $1-(s-a)^2$. Its Fourier
support thus uses at most $(1+mH^2)^2$ shifts, each of squared weight
at most $12\lambda/(ck)$, by multiplying characters. For a uniform
frequency assign height equal to the weighted sum of independent signs
(one for absent, minus one for present). A shift changes height by twice
a signed sum on its support. For $a=\rho/100$, probability any change
has size at least $a$ is at most
$$
 2(1+mH^2)^2\exp(-a^2 ck/(96\lambda))=o(1)
$$
by the same exponential estimate, choosing $\lambda$ small enough.

To bound mass at heights $|X|\le a$ take $R=1/a$. The function
$(\sin(RX/2)/(RX/2))^2$ (one at zero) dominates $1/2$ there and equals
$R^{-1}\int_{-R}^R(1-|t|/R)\cos(tX)dt$ by integration. Since the largest
weight tends to zero, independence bounds the mean cosine by
$\exp(-t^2/2)$ on this interval by $\tan u\ge u$ for small positive
$u$. Its integral is below four (bound the tails beyond one by
$|t|\exp(-t^2/2)$). The fraction is at most $8a$.

Multiply all characters of height above $a$ avoiding bad shifts by the
computed sign and project to negative heights. All vanish. Multiplying
instead by the target complements frequencies, giving independent
images by character orthogonality (cube size invertible modulo three).
Thus multiplication by the difference has rank at least the count of
these characters, while in point coordinates it counts disagreements.
By symmetry the error is at least $1/2-4a-o(1)$, contradicting
correlation after averaging.

So $\Omega(H)$ scales fail (1). Divide each reverse inequality by $t_j$
and sum. The overhead $\sum 2/t_j=o(1)$. Each positive footprint costs
at most
$$
 \frac{b_i}{\alpha m}\sum_{j:T_j<b_i} f(v_j)/v_j,
 \qquad v_j=t_j b_i/(\alpha m).
$$
The arguments start above $\lambda/(2\alpha)$ and at least double,
giving bounded sum. Hence $\sum b_i=\Omega(mH^2)$.

Finally assume $W\le h\log^2 h$ and sample $m=\lfloor h^{1/3}\rfloor$
blocks. The chance a term meets two sampled blocks is at most
$W\binom w2(m/h)^2=o(1)$. Expected footprint sum on the sample is
at most $wWm/h$. Choose a clean sample costing at most twice this by
Markov and freeze outside by signed averaging. The local result proves
the theorem.

## 6 · Active gates via sampled mixed matrices

Take width two, target bit $\sum_{i=1}^h x_i y_i z_i$, uniform error
at most one percent. Count only active gates (weight nonzero mod three).
Allow arbitrary pure terms on either side after freezing $z$, with
fixed binary $xy$ matrices and a separate such parity matrix.
For each active matrix write it as a sum of

* a member of a common $k$-dimensional binary space,
* an arbitrary rank $b_i$ matrix,
* a matrix with $D_i$ diagonal and $E_i$ other nonzeros.

Parity can also be included in the common space, costing at most
one extra dimension. For $p=m/h$, $1\le m\le h$, $m/(k+2)\to\infty$,
$$
 1+\sum_i 2^{b_i}\exp(7pD_i+7p^2 E_i)
 =\Omega((m/(k+2))^2).
$$
Take $k\le h^{1/10}, m=\lfloor h^{4/5}\rfloor$,
$b_i=0,D_i\le h^{1/5},E_i\le h^{2/5}$. This forces
$\Omega(h^{7/5})$ gates, allowing full-rank backgrounds, even
$\lfloor h^{1/10}\rfloor$ arbitrary exceptions in that space,
and unrelated sparse residuals of possibly polynomial rank under the stated diagonal and off-diagonal budgets.

Restrict both indices to a uniform $m$-subset. If the last summand
retains rank $r$, a nonzero minor supplies $r$ nonzeros disjoint in
rows and columns. As edges on a single index set they contain a
vertex-disjoint matching of size $a\ge r/3$ by greedy deletion.
Thus $2^r\le8^a$ is bounded by the sum of $7^{|J|}$ over retained
matchings $J$, including empty. Each survives with probability at most
$p$ per loop and $p^2$ per other edge multiplied together by sampling
without replacement. Expanding the product gives the exponential above.
Fix a subset with summed rank costs no larger than this expectation
bound, using rank subadditivity for the second and third parts.

Put $d=\lfloor m/(32(k+2))\rfloor$. Choose $d$ row directions whose
nonempty sums have weight at least $m/4$. Independent uniform choices
work by the fair-sign tail $2^d\exp(-m/8)<1$. Their row images under
the common space and parity span dimension at most
$(k+1)d$. Under target matrix $\mathrm{diag}(z)$ each nonzero sum
has uniform image on at least $m/4$ positions. Except with probability
$\le2^{(k+2)d-m/4}$ the target images are independent modulo that span.
Take dual column directions annihilating the span by basis extension.

Partition into cosets of these two direction spaces, then split each
side by its separate parity bit since mixed parity vanished. Discard
classes of side density below $2^{-10}$. Lost mass $\le4/1024+o(1)$
leaves a rectangle of error $\le0.0105$. Here target is Walsh
$(-1)^{x\cdot y}$ on $d$ bits times separate signs. Each gate sign
has ternary rank at most two to its remaining mixed rank by counting
mixed rows after stripping pure signs. Thus even the shifted score
has rank bounded by the left side.

**Walsh proof.** Keep rows of error $\le0.011$, at least $1/32$
of these rows by Markov. Constant tests fail by orthogonality as below.
Orient target $\tau$ so positive predicts a singleton residue. Shift
that residue to zero and factor score as $a_x\cdot b_y$ in ternary
dimension $s$ bounded as above by taking a column basis.
For uniform ternary $\eta$, put $\phi=\omega^{\eta\cdot a_x}$ with
$\omega=\exp(2\pi i/3)$, $F=\mathbb E_x\phi$,
$G_y=\mathbb E_x\tau\phi$, $T_j=\mathbb E_\eta|F|^{2j}$.
Then $T_j\ge3^{-s}$ and $\mathbb E_y|G_y|^2\le2^{25-d}$ by extending
to all Walsh columns and cancelling unequal row pairs (also take
$\eta=0$ for constant tests).

For $j\ge1$ weight $\eta$ by $|F|^{2j}/T_j$, independently of $y$.
Write $[g]=\mathbb E_x g\phi/F$, $U=[\tau]$, $R=T_j/T_{j-1}$.
Then $\mathbb E|U|^2\le2^{25-d}/R$ and
$\mathbb E\|[g]\|^2\le\max_x\mathbb E_y\|g(x,y)\|^2$.
Here $g=g(x,y)$. Cancel denominators, including zeros for an upper bound.
Expand $|F|^{2j-2}\|\mathbb E_x g\phi\|^2$. Averaging characters keeps
equal sums of two $j$-tuples of labels, mass $T_j$. Bound averaged
inner products by Cauchy.

Set $h_\pm=\omega^{\pm a_x\cdot b_y}$, $A_\pm=[h_\pm]$,
$B_\pm=[\tau h_\pm]$. For brackets $u,v$ of mistake indicators
on positive and negative targets, and $w$ of the former signed by
residue, substitution gives
$$
 A_++A_--(1+3U)/2=3(v-u),\quad
 A_\pm+B_\pm-1-U=-3u\pm i\sqrt3 w.
$$
Subtract any subset of the latter identities from the first.
All resulting right sides have squared magnitude bounded by
$21(3|u|^2/4+|v|^2+|w|^2/4)$ by weighted Cauchy, expectation
$\le0.231$ by the vector estimate. If $R>2^{60-d}$, with probability
at least $1/32$ this bound is below $0.49^2$ and $|U|\le1/1024$
by Markov. Some orientation then has both $|A|,|B|\ge1/1024$.
Otherwise subtract wherever $B$ is small, leaving two small terms
against a constant of magnitude at least $1/2$ plus at most $4|U|$
perturbation, impossible.

Translating $\eta$ by that signed $b_y$ therefore gives new $|F|,|G_y|$
both at least old $|F|/1024$. Integrate old $|F|^{2j}$ on this event,
bounding by $2^{20j}|F_{new}|^{2j-2}|G_{y,new}|^2$ and summing both
translations under uniform measure. This gives
$T_j/32\le2^{20j+26-d}T_{j-1}$. Hence always $R\le2^{60+20j-d}$.
Multiply through $\lfloor d/40\rfloor$ to get $s=\Omega(d^2)$.

Superlinear active gates for arbitrary dense matrices remain open. The probe checks
finite witnesses only.
