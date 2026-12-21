# Seam 84X · Short relations, common spectra and induced matchings

Logs are binary, exp uses base e, all finite averages are uniform unless qualified.
A sign predictor has absolute correlation $|1-2\delta|$ at error $\delta$.
Flip it if needed. The main results are
$$
 W=\Omega_\rho(h\log h\log\log h),\qquad
 D=\Omega(\sqrt n)
$$
for incoming wires at fixed correlation and for complex spectral slots
at fixed small mean square error, respectively. The latter exponent is
sharp on square field orders with suitable common gauges. The wire count includes wires used only for the parity branch.
There is also a joint rank obstruction, an upper moment constraint
using triangle exclusion, and a quadratic compression port.

## Loop 1 · A restriction using local quadratic truth tables

On $h$ independent uniform triples of bits let the target be
$\tau=(-1)^{\sum x_i y_i z_i}$. Test any residue set modulo three or six
of an integer weighted sum of binary quadratics, with an offset.
Each quadratic is the XOR of incoming literals, constants and pair ANDs,
including complemented inputs. Sharing the bottom layer is unrestricted.
$W$ counts wires **into** the middle layer, with multiplicity across gates.
Reduction over $\mathbb F_2$ only decreases the set of variables touched.

First suppose on $m$ triples that no quadratic has monomials joining
distinct triples. Fix everything outside those triples arbitrarily.
Write $H=\log m$. After fixing $y,z$, the frequencies on the $x$ cube
of the signs of any designated $k$ quadratics are the rows of a
$k\times m$ binary matrix $B$. Column $i$ is affine in $(y_i,z_i)$ alone.
The target frequency is $u=(y_i z_i)_i$. We need short vectors in
$\ker B$ **detected** by $u$. Distance of $u$ from the row span by
itself would not give the sparsity below.

**Packing lemma.** For $0\le k\le m^{1/3}$ and large $m$, set
$t=\lceil4(k+1)/H\rceil$. Except with probability $2^{-\Omega(m)}$
over $y,z$ there are disjointly supported vectors $v_1,\ldots,v_n$ with
$$
 Bv_i=0,\quad u\cdot v_i=1,\quad |v_i|\le8t,\quad n\ge m/(8192t). \tag{1}
$$
Here and below vector weights count ones. The constants are uniform
in all coefficients and frozen bits.

**Proof.** Append $u$ as a last row. For each column the four possible
vectors sum to the last unit vector $e$, by cancellation of affine
terms on the square. Expose columns on any fixed subset of size at least
$m-\lfloor m/1024\rfloor$, in order. Call an exposure new if the outcome
is not a sum of at most $2t$ earlier columns, including the empty sum.
Fewer than $m/32$ exposures are new. Indeed among the new columns alone
no nonempty sum of at most $2t$ vanishes, by its last index. Thus the
$t$-subset sums are distinct, since two colliding sums give a vanishing
symmetric difference. For $r\ge m/32$ new columns this gives
$$
 2^{k+1}\ge {r\choose t}\ge(r/t)^t>2^{k+1}
$$
since $t\le m^{1/3}$ for large $m$ and $\log(r/t)>H/2$.

Until $e$ is a sum of at most $8t$ exposed columns, the next column is
new with conditional probability at least $1/4$. Otherwise all four
options could be expressed and their sum gives $e$ already. Count a
success on new exposures and automatically on all steps starting after
such a representation exists. For the success count $J$ on $M$ steps,
$\mathbb E 2^{-J}\le(7/8)^M$ by successive conditioning. Failure to
represent $e$ costs at most $2^{m/32}(7/8)^M$. The number of subsets
to test is at most $2^{10m/1024}(1+2^{-10})^m$ by binomial expansion.
The union bound is exponentially small. Repeatedly take one representation
and delete its support until more than $m/1024$ columns have been removed.
This proves (1). Adaptively deleting supports without the simultaneous
estimate would invalidate independence.

The proof allows column $i$ to depend also on earlier pairs, provided
its four options still sum to $e$ for every history. For a fixed deleted
set, freeze its random pairs first and expose the rest in the original
order. In particular the argument tolerates triangular mixed terms in
the designated gates. We use just the local version.

**Why the representation matters.** On every coset
$x=x_0+\sum_i s_i v_i$ the designated bits are constants, and $\tau$
is full parity on the $n$ bits $s$, up to sign. A remaining gate touching
$w$ triples gives a sign character of weight at most $w$, since the
directions are disjoint. Nothing requires a small rank for its polar on
the original cube. A tree counting only the touched triples misses the
affine cancellation of the four columns and the availability of short
relations even after deletion.

## Loop 2 · A logarithmic saving per large footprint

Write $w_i$ for the number of touched triples of each gate in this local
problem. A touch means any dependence in the reduced binary polynomial.
We may take upper bounds from the unfrozen circuit intersected
with these $m$ triples. Suppose $\sum w_i\le mH^2$. Fix $0<\rho\le1$,
$c=2^{-40}\rho^2$. For every integer
$$
 \lceil10\log H\rceil\le j\le\lfloor H/4\rfloor,\qquad T=m2^{-j},
$$
correlation at least $\rho$ forces
$$
 k_j=\#\{i:w_i>T\}\ \ge\ c\,2^j H/j. \tag{2}
$$
All sufficiently-large qualifications may depend on $\rho$.

Suppose otherwise. Designate those $k=k_j$ gates. Then $k\le m^{1/3}$
and $t\le 5c2^j/j$ for large $m$. On a good restriction from (1),
$$
 n/T\ge j/(40960c).
$$
We bound error on **each** of its cosets. Use ternary arithmetic for
the output sign $P$. A bit is its sign minus one in $\mathbb F_3$.
On either parity branch the residue test is a polynomial of degree
at most two in the ternary score, by the indicators $1-(s-a)^2$.
The parity branch itself is selected by half of one plus or minus a
single sign character $\chi_b$, the product of the signs with odd
weights. At modulus three take $b=0$. Thus every frequency of $P$
is a sum of at most two remaining gate frequencies and optionally $b$.

The frequency $b$ can have large weight even when
each remaining gate is short. In (1) **append the parity quadratic to
the designated list**, whether or not already present. This adds just
one row, still local. Use $t=\lceil4(k+2)/H\rceil$ throughout this
application. The displayed bounds on $t,n/T$ still hold, and $b=0$.
This is the reason for charging the parity wires when arranging locality.

For a uniform subset $R$ of $[n]$ and any fixed frequency $v$ of weight
$w>0$, let $D_R(v)=|R\triangle v|-|R|$. This is a sum of $w$ fair signs,
so $\Pr(|D_R(v)|\ge a\sqrt n)\le2\exp(-a^2 n/(2w))$, by exponential
Markov and $\cosh s\le\exp(s^2/2)$ from the series. To control **sums**
of frequencies one must account for overlap. Group all nonzero gate
frequencies by actual weight $T2^{-l-1}<w\le T2^{-l}$, $l\ge0$.
There are at most $2^{j+l+1}H^2$ frequencies of weight above the
lower endpoint. Use
$D_R(v+w)=D_R(v)+D_R(w)-2D_R(v\cap w)$, identifying vectors with
their supports. For intersections whose **smaller** operand lies in bin
$l$, the intersection has weight at most $T2^{-l}$ and both operands
are above the lower endpoint. Include self-intersections. With
$a=\rho/100$, the probability of a shift of magnitude $\ge a\sqrt n$
by **any** output frequency is bounded by testing all these intersections
at threshold $a\sqrt n/4$, hence at most
$$
 \sum_{l\ge0}2(1+2^{j+l+1}H^2)^2
 \exp(-a^2 n2^l/(32T))=o(1). \tag{3}
$$
Indeed the negative exponent in magnitude exceeds $64j2^l$ by the
choice of $c$, and $H^2\le2^j$. Zero gives no shift.

Binary sign characters are a basis over $\mathbb F_3$, by orthogonality
and invertibility of two. Use as input columns the characters indexed
by $R$ avoiding (3) and with $|R|<n/2-a\sqrt n$. Their number divided
by $2^n$ is at least $1/2-2a-o(1)$. The largest binomial atom is at
most $2/\sqrt n$, since for $n=2r$ it is
$\prod_{i=1}^r(1-1/(2i))\le1/\sqrt{r+1}$ by the harmonic sum, and
one more bit cannot increase it. By symmetry only half the central
band of width $2a\sqrt n+O(1)$ is lost from half the mass. Multiplication by $P$ takes all these
columns below weight $n/2$. Multiplication by the true sign takes them
to distinct columns above $n/2$ up to signs. Projecting onto the high
weights proves the difference operator has rank at least the number of
input columns. In point coordinates that rank equals the number of errors.
The bad restrictions have negligible probability and the cosets partition
the cube, so even after a global flip correlation $\rho$ is impossible.
This proves (2).

Sum (2) after multiplying by $T$. Each gate contributes at most $2w_i$
by geometric summation. Since $\sum_j 1/j=\Omega(\log H)$ on this
range, $\sum w_i=\Omega_\rho(m H\log H)$. Larger initial budgets
than $mH^2$ satisfy the same conclusion trivially.

**Return to unrestricted wires.** It suffices to consider
$W\le h(\log h)^2$. Take a uniform $m=\lfloor h^{1/3}\rfloor$ subset
of triples. At most $W$ cross-triple pairs occur, so the probability
any survives is at most $W(m/h)^2=o(1)$. The expected sum of intersected
footprints is at most $2Wm/h$. Hence some subset with no surviving pair
has sum at most $4Wm/h$. Fix outside bits so that signed correlation
does not decrease, by averaging. The local result proves
$$
 \boxed{ W=\Omega_\rho(h\log h\log\log h). }
$$
Unrestricted here permits arbitrary pairs and fan-out in the model of
lines 18–24, at any fixed correlation. Call a gate active if its integer
weight is nonzero modulo three, and charge all its incoming wires. At six
also count the distinct surviving cross-triple monomials in the reduced
XOR of all odd-weight gates for the sampling step (and its single
footprint $\le m$ locally). Reusing one pair many
times can still cost many wires. No nearly quadratic bound on distinct
pairs at constant error, or polynomial-size construction beating it,
follows here. Without any size requirement even zero pairs suffice
by expanding the target bit in the full ternary character basis.

## Loop 3 · Joint ternary rank survives replacement of gates

Use the split $x$ versus $v=(y,z)$. There are $h$ bilinear bits
$x^t B_i v$ such that simultaneously for
$1024\log h\le m\le h$, arbitrary affine $m$-spaces on each side,
and every sublist of size at least $h/2$ with arbitrary nonzero
ternary coefficients, the following holds for large $h$.

* Add any $k\le m/(8t)$ arbitrary binary quadratics with ternary
weights to the sublist score, $t=\lceil10\log h\rceil$. Also add any
sum of ternary functions each local to one original triple.
* The resulting **sum** has ternary matrix rank at least $h^7$.
This holds on every row subset of relative size at least $1/32$.

In particular merging ordinary gates by their true matrix rank, or even
peeling a new short list of quadratics unrelated to the original list,
can still fail to reduce the cost in a quadratic rank budget. This obstruction
requires no correlation with the target and does not imply one.

**Simultaneous separation.** Draw independent uniform $h\times2h$
binary matrices. On fixed direction bases their restrictions $M_i$ are
independent uniform $m\times m$ matrices by extension to bases. Include
$M_0=0$. Join distinct indices for rank of their difference $\le m/2$.
With positive probability fewer than $h/4$ original indices are incident
to any edge, for all choices at once. Indeed otherwise extract a forest
of at least $\lceil h/8\rceil$ edges by spanning each nontrivial component.
Differences on a fixed forest are independent uniform by rooting its
trees, at zero in the component containing zero. For a uniform matrix
rank $\le m/2$ costs at most $2^{-m^2/8}$. A kernel subspace of dimension
$d=\lceil m/2\rceil$ has at most $2^{md-d(d-1)}$ possible choices
since each has at least $2^{d(d-1)}$ ordered bases, and costs $2^{-md}$ for a fixed choice.
Union bound over $2^{3hm}$ direction lists, at most $(h+1)^{2h}$
forests of the required size by listing edges, and all $m$ gives $o(1)$.

Fix the spaces, added gates and sublist. Each added mixed block is
within rank $m/4$ of at most one isolated original by rank subadditivity.
Thus some retained original $i$ has difference rank $>m/4$ from every
other retained or added block and zero. Choose $t$ column directions
in the $m$-space on which **all** these differences from $i$ are
injective and all added pure column polars vanish in pairs. After $s$
choices the latter constraint costs codimension at most $ks\le m/8$
on the next vector, by bilinearity. For each difference avoid the
preimage of the span of its previous images, a fraction at most
$2^{s-m/4}$ of the original space. Their union has fraction less than
$2^{-m/8}$ for large $h$. This proves the choice, including independence.

The polar of $Q$ here means $Q(v+w)+Q(v)+Q(w)+Q(0)$, bilinear
and zero on equal arguments by expansion. Restrict columns to any
translate of the chosen span in the given space.
All signs now give a single column frequency in each row, with label
affine in the row variable. This uses the vanishing polars, since zero
polar makes a binary quadratic affine. The label of $i$ and its differences
from each other label are individually uniform on the full row space
by injectivity on the chosen directions and transposition. In a random
kept row the chance another label equals its $i$ label is at most
$64h2^{-t}$. For two independent kept rows the probability that either
$i$ label occurs anywhere in the other row is at most $128h2^{-t}$,
conditioning on the other row. Thus among $2h^7$ independently sampled
rows, the expected total of internal collisions counted by
faulty rows and cross collisions counted by faulty pairs is $O(h^5)$.
Delete one row per fault. Each remaining row has a private Fourier
coordinate with nonzero coefficient in the sum of signs. Passing from
signs to bits costs at most one in rank, and all local functions together
cost at most $2h$ since each triple has two possible row-bit values. This proves the
claim, including arbitrary shifts.

This obstruction concerns all product embeddings respecting the indicated
split. It does not cover arbitrary mixing of the two sides, restricting
to a dense nonlinear **column** set, or $\Theta(m)$ new exceptions.
The superlinear active-gate question is open here.

## Loop 4 · Upper tails inside a false-triangle-free selection

A Latin graph on three sides of size $N$ completes each pair uniquely.
Write $\eta\ge1/N$ for an upper bound on the absolute difference of
graph and independent probability on every vertex box. Select some graph
points. Assume every triple with all three pairs projected by the
selection is a graph point. Each such triangle is then itself selected.

**A one-sided overlap bound.** Fix vertex sets $A,B$ of densities
$a,b>0$ on the first two sides. Let $f$ be the selected projection on
$A\times B$, $d$ its relative mean, $r,s$ its row and column means.
Then
$$
 \mathbb E r^2+\mathbb E s^2\le d+4\eta/(ab)^2. \tag{4}
$$
In particular fix *any* row set of density $a$. Columns hitting more
than fraction $1/2+\epsilon$ of that set have ambient measure at most
$2\sqrt{\eta/\epsilon}/a$. This uses $2d^2-d>\epsilon$ on the
corresponding rectangle. It works on subboxes chosen after seeing all
marks, without assumptions on selection density.

To prove (4), average on $A\times B\times Z$ with $Z$ the whole last
side. Let $P(x,z),Q(y,z)$ indicate that completion lies in $B,A$
respectively. Use $U\le P,V\le Q$ to indicate additionally that this
completion is selected. Then
$$
 f(UQ+PV)\le fPQ+fUV,\qquad \mathbb E fUV=d/N.
$$
The second statement uses exactly false-triangle exclusion. In $fUQ$
replace $Q$ by $a$ at cost $\eta/b$ by fixing $x$ and using the box
bound, leaving $ab\mathbb E r^2$ by Latin uniqueness. Similarly $fPV$
gives $ab\mathbb E s^2$ up to $\eta/a$. In $fPQ$ replace $Q$ by $a$
as before, leaving $abd$. Divide by $ab$ to conclude.

There is an independent, genuinely two-projection constraint on high
moments. Suppose every middle vertex $y$ has selected degree $pN>0$.
Let $A_{yy'},B_{yy'}$ now denote the sizes of the intersections of
their selected neighborhoods on the first and last sides, respectively,
divided by $pN$. Both matrices are positive semidefinite with diagonal
one. Off the diagonal
$$
 A+B\le1 \quad\text{entrywise}.
$$
Indeed the matching at $y$ cannot send a shared first neighbor to a
shared last neighbor, as this would give a triangle with $y'$ on the
same first-last pair. Also $B-p{\bf1}{\bf1}^t$ is positive semidefinite
by centering the neighborhood indicators. Therefore for any entrywise
nonnegative positive semidefinite kernel $K$,
$$
 \mathbb E K A\le (1-p)\mathbb E K+\mathbb E_y K_{yy}/N.
$$
Here products under averages are entrywise. The inner product of
positive semidefinite matrices is nonnegative by factoring into Gram
vectors and summing squares. Taking $K=A^j$ entrywise (tensor the Gram
vectors, including constants for $j=0$) gives
$\mathbb E A^s\le(1-p)^s+1/(Np)$ for positive integral $s$.

In particular writing $H=A/p$ for the mean-one-column normalization's
Gram, for $0<\epsilon<1/2$ we have
$$
 \mathbb E H^s\le p^{-s}\min\left\{(1-p)^s+1/(Np),
 (1/2+\epsilon)^s+2\sqrt{\eta/\epsilon}/p\right\}. \tag{5}
$$
For the second bound use (4) with the neighborhood of each $y$.
These estimates involve the forbidden configuration in the upper
moment itself. Even exact repeated nonempty columns have multiplicity
at most $1/p$ by disjoint last neighborhoods. Thus replicating a marked
coarse column into arbitrarily many identical fine columns is problematic
even before a spectral cutoff.

**Gap.** At $p=2^{-L},s\asymp L$ the factor $p^{-s}$ still overwhelms
the clipping in (5), including for off-diagonal averages. The argument
does not handle the intermediate overlaps, or prove their persistence
after spectral truncation. It neither improves the square-root logarithm
for unrestricted group rank nor supplies a matching free construction.
For context take a tensor nonzero exactly on the whole Latin graph.
Color each graph point using a rank-$r$ decomposition
$\sum_i a_i(x,y)b_i(x,z)c_i(y,z)$ by its $a,b$ vectors. Three points
of one color supplying all pairs would give the nonzero value at the
point supplying $c$. Hence a free-density upper bound $2^{-L}$ would
give $q^{2r}\ge2^L$ over a field of size $q$.

## Loop 5 · Spectral energy of a missing-input slot

Let $k$ be a field of size $n$, with nontrivial additive character $\psi$.
Use $r+1$ parties, $r\ge2$. The first $r$ have inputs $x_i=(a_i,b_i)$
in $k^2$, the last $z=(e,f)$ in $k^2$. A number-on-forehead (NOF) term
is a product of factors each omitting its own input. Take
$$
 T=\psi(e\prod_i a_i)\cdot G
$$
where $G$ is any product of nowhere-zero missing-input factors, of
modulus one over the complex numbers. For three parties we include
$G=\psi(a_1 b_2+b_1 a_2+(a_1+a_2)f+(b_1+b_2)e)$.
Fixing any party then gives a character table up to permutations and
row and column factors, since the mixed matrix has rows $(u,1),(1,0)$
with $u$ the fixed first coordinate. For this displayed $G$, dropping the cubic leaves one NOF product,
and each fixed-party matrix still has full rank $n^2$.

Allow division by arbitrary common missing-input factors of the same
type as $G$ and call the resulting target $F$. A slot is the character
of $z$ with frequency
$\gamma(x)=\sum_i\gamma_i(x_{-i})\in k^2$, omitting one of the first
$r$ arguments in each summand. Its coefficient can depend arbitrarily
on all of $x$. Characters use the usual coordinate dot product and
form an orthonormal basis over the complex numbers by translation.
Define
$$
 \kappa=1/n+((r-1)/n)^{1/2^{r-1}}.
$$

**Complex theorem.** Every slot satisfies
$$
 \mathbb E_x|\widehat F_x(\gamma(x))|^2\le\kappa. \tag{6}
$$
Consequently any approximation by $D$ slots of squared $L^2$ error
$\delta$ needs $D\kappa\ge1-\delta$, by projection on the distinct
frequencies cell by cell and the union bound on energy. At one percent
disagreement with computed modulus at most one take $\delta=.04$.
Neither slot coefficients nor the conditioning of a factor basis enter
this projection estimate.

Expand the square using $z,z'$. For $e\ne e'$ the inner average over
$x$ is the correlation of $\psi((e-e')\prod a_i)$ with a product of
modulus-one factors each missing an $x_i$. The $x$-only gauge cancels.
Its magnitude is at most $((r-1)/n)^{1/2^{r-1}}$. Indeed successively
for $i=1,\ldots,r-1$ average first in $x_i$, drop the factor missing
$x_i$ by Cauchy on the other variables, and expand the squared inner
average with an independent copy $x_i'$. After each step the remaining
factors still miss their respective inputs, and the processed $a_i$
is replaced by $a_i-a_i'$. Finally the last remaining factor misses
$x_r$ and summation in $a_r$ gives zero unless some difference vanishes.
Each Cauchy squares the previous bound's left side. The case $e=e'$
costs $1/n$, proving (6).

**Relaxations.** With $z$-Fourier support bounds $b_{ji}$ on the divided
factors of term $j$ missing $x_i$, we may use
$D=\sum_j\prod_i b_{ji}$ by expanding products and padding lists.
For three parties this gives $\Omega(\sqrt n)$ terms at bounded widths.
More generally only closeness to slot spans is needed. If the divided
output has root mean square error $u$ against $F$, and changing its
factors to sparse ones changes the sum by root mean square at most $v$,
use $\delta=(u+v)^2$. For example with old and new factors bounded by
one, including the unchanged $x$-only coefficient, take $v$ the sum
of the individual root mean square changes, by telescoping. One can
also take the square root of the **mean residual energy of the output**
outside the proposed lists as $v$, with no factor bounds.

For genuinely full spectra let $A_j$ bound the modulus of term $j$'s
$x$-only coefficient, and let $L_{ji}$ bound the Fourier $\ell_1$ norm
in $z$ of each other divided factor, uniformly in $x_{-i}$. Then the
output $P$ satisfies
$$
 |\mathbb E P\bar F|\le\sqrt\kappa\sum_j A_j\prod_i L_{ji}.
$$
For each argument of each factor sample a frequency with probability
equal to its absolute coefficient divided by $L_{ji}$, giving leftover
mass to a zero contribution. Use independent tables, carrying the
coefficient phase as a scalar. Each realization per term is one slot
times a coefficient bounded by the indicated product. Apply (6) and
Cauchy, then average. Zero bounds allow dropping the term.
Some amplitude convention is necessary for the separate norm budget
because arbitrary rescaling can move size into the $x$-only coefficient.
For $k$ binary of dimension $l$ over its prime field, Fourier degree
$\le d$ in the $2l$ binary coordinates also gives width
$\sum_{j\le d}\binom{2l}j$, by choosing dual coordinates. The estimate
for $r>2$ is for field multiplication and this structured width model,
not an unrestricted discrepancy improvement for bitwise GIP.

**Exact matching order for three parties.** Suppose $k$ is quadratic
over a subfield $k_0$ of size $s$, so $n=s^2$. Choose a basis $1,\alpha$
and let $L$ read the $\alpha$ coordinate. We cover $ac$ by $2s-1$
guesses $g(a)+h(c)$, using frequency zero in the second coordinate.
Include zero and $ta^2$ for all nonzero $t\in k_0$. These handle a
zero input or $c/a\in k_0$. For the other pairs put $U=1/a,V=1/c$.
Then
$$
 L(U)V-L(V)U\in k_0^*
$$
since the $\alpha$ terms cancel and the constant coordinate is a
signed basis determinant, nonzero by independence. Thus one of the
remaining $s-1$ guesses
$$
 t\left(aL(1/a)-cL(1/c)\right),\qquad t\in k_0^*,
$$
equals $ac$, as seen by dividing by $ac$. Define the separate functions
arbitrarily at zero. The free $x$-only coefficients pick the first
correct guess per cell. Restore the common pair factors to obtain $T$.
This construction works also over compatible finite coefficient fields.
It shows that optimizing complex slot lower bounds cannot give a
larger order on these squares.

**Other coefficient fields.** For three parties allow arbitrary common
nonzero gauges, and coefficients containing the needed character values
in characteristic different from that of $k$. With $D\ge1$ slots and
disagreement $\epsilon$,
$$
 1-8D^2\epsilon\le D^4(1/n+1/\sqrt n). \tag{7}
$$
Indeed on four cells $x,x',y,y'$ the product on one diagonal must equal
the other times a scalar and $\psi((a-a')(c-c')e)$, by cancellation
(where $a,c$ are first coordinates). Lists for these products meet only
if $(a-a')(c-c')=A(x,x')+B(y,y')$ for some four slots. For fixed slots
the probability is at most $1/n+1/\sqrt n$ by expanding equality in
**complex** characters of $k$, fixing the primed inputs and applying
the two-factor Cauchy estimate above to each nontrivial character.
If lists are disjoint, the difference either vanishes identically,
forcing both products zero by character independence, or is nonzero on
at least fraction $1/(2D^2)$ of $z$. Indeed a basis of translates of
a nonzero function covers the domain in support, and spans dimension
at most its frequency count. Character independence follows by the
same summation as over the complex numbers using inverse characters.
Union bound over cells and slots proves (7). Approximation in disagreement
of each factor by a sparse one simply adds the sum of the individual disagreement
rates to $\epsilon$. This does not give the complex constant-error
conclusion over finite coefficient fields.

## Loop 6 · TRY 83F.quadcomp to 84X.ac06nof · PORT

Here is a structural converse for slots. Let $P(x,y)$ be any binary
quadratic vector map on two binary vector spaces, with values in $Z$.
Remove pure terms by common pair factors in
$(-1)^{\langle P(x,y),z\rangle}$, $z\in Z^*$. The mixed part $T(x,y)$
is bilinear. Let $R$ be the least sum of codimensions on the two
inputs plus the dimension of an output space containing all mixed
values on those input subspaces. Equivalently this is the slice rank
of the trilinear form. Indeed slicing terms isolate a linear form on
one side, so intersect their kernels on each side. Conversely extend
bases of the three annihilating subspaces to bases of the full spaces
and group each surviving coefficient by one outside coordinate.
Thus $2^R$ slots suffice for exact computation with suitable gauges.
Expand the product of slice signs via $(-1)^{bQ}=(1-b)+b(-1)^Q$
for isolated bit $b$ and bilinear bit $Q$. For a slice isolating $z$,
use instead the two cases of its bilinear bit on $x,y$, selecting
frequency zero or that linear form. For a slice isolating $x$ or $y$
the other sign already has a frequency depending on just one input.

Put $q=\Pr[T(x,y)=0]$. The energy estimate (6) holds with
$\kappa=\sqrt q$. Indeed for a fixed difference of last inputs the Cauchy
bound is the square root of the probability that contraction with a
uniform first difference vanishes as a functional of $y$. Average by
Cauchy and orthogonality in the last difference. Also if any additive
guess $A(x)+B(y)$ hits $P$ with probability $p$, then $q\ge p^4$.
Indeed four hits on a random grid have probability at least $p^4$
by squaring common-neighbor densities and then one-side densities.
Their sum cancels both guesses and pure terms, leaving $T$ on the
independent uniform differences. This is the grid step of 83F.
It applies also to the slot equation in (7), replacing its incidence
bound by $q^{1/4}$ after fixing the primed inputs.

**Compression.** With $L=\lceil\log(2/q)\rceil$ we claim
$$
 R\le8L+4L(2L+2).
$$
In particular a complex approximation with squared error $\le1/2$
forces $R=O((1+\log D)^2)$, and the same conclusion follows from
(7)'s grid argument whenever $8D^2\epsilon\le1/2$.

Since $q=\mathbb E_x 2^{-\operatorname{rank}T_x}$, the set $A$ of
directions of rank at most $L$ has density $a\ge q/2$. The frequencies
where the indicator of $A$ has normalized Fourier magnitude at least
$a/2$ span dimension at most $8L$. Indeed for $d$ independent such
characters, orient them to have mean at least $1/2$ on $A$. The
exponential of half their sum has mean at least $a\exp(d/4)$ by
Jensen, at most $\exp(d/8)$ by independence on the full space.
On the annihilator of this span every point is a sum of $b=2L+2$
members of $A$. The normalized $b$-fold convolution there is at
least $a^b-a(a/2)^{b-2}>0$ by Fourier inversion and Parseval.
Thus every matrix in the resulting linear space of contractions
has rank at most $bL$. This controls the whole span where merely
choosing a long basis of good directions could lose too much.

Pick a matrix of maximum rank $r$ there. Restrict the second input
to its kernel and quotient the output by its image. Every remaining
matrix has rank at most $r/2$ in these coordinates. Indeed if its
surviving block has rank $s$, pivot on $s$ independent rows and
columns there, simultaneously in that matrix and its sum with the
chosen one. Use bases adapted to the kernel and image.
Identical row and column operations clear those pivots
in both, leaving their difference of rank $r$ since the chosen matrix
has zeros on all pivot rows and columns. The two original ranks sum
to at least $2s+r$ and at most $2r$. Iterate down to zero. The total
second-input and output cost is at most $4bL$ by geometric summation.
This ports low polar rank and grid cancellation to compression modulo
input and output spaces. It needs no injection hypothesis. Large
image alone would fail, as $T(x,y)=x_1 y$ has full image and $R\le1$.

The probe checks finite witnesses and arithmetic. These include all
4,096 histories of a small exposure process, 32,768 shift identities,
a five-slot cover over the field of order nine and all 256 ordered
pairs of two-by-two binary matrices in the pivot inequality. The
asymptotic statements rely on the proofs above.
