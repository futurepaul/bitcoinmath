# Seam 83X · Coupling slices, counting wires and testing products

Logs are binary. Averages use uniform measures unless qualified. A NOF term
is $a(x,y)b(x,z)c(y,z)$. Rank counts terms in a sum.

## Loop 1 · A quadratic cost even off the diagonal

A Latin graph on three sides of size $N$ completes every pair uniquely.
Box discrepancy is the maximum absolute difference between graph probability
and independent probability on a vertex box. A false triangle of a selection
is a nongraph triple with all three pairs projected by the selection.

Here is a limitation on the **upper moment** step of 82X. Already for an
indicator of density $p$ on two sides, divided by $p$, its column Gram
kernel $H$ has $\mathbb E H^s\ge p^{-s}/N$ for integral $s>0$, by Jensen
on the diagonal. Thus an upper bound $C^s$ when $p=2^{-L}$ and $s\asymp L$
needs $\log N=\Omega(L^2)$. Deleting the diagonal and adapting the box
leave the following obstruction.

**Proposition.** There are group tables of polynomially small discrepancy
and selections of density $\ge2^{-L}$, with $L=\lceil\sqrt{\log n}\rceil$,
$N=n^2$, having these properties simultaneously.

* On every box of ambient volume $\ge n^{-1/50}$ the number selected
divided by $N^2$ times the reciprocal volume is $(1+o(1))p$ uniformly,
$p=2^{1-L}$.
* In any such box normalize the selected projection on any two sides to
mean one, obtaining $f$. For **any** real $F$ with
$\|F-f\|_{op}\le n^{-10}$, write $H(v,w)=\langle F_v,F_w\rangle$ on
columns. Use relative probability spaces and averaging operators throughout.
For any retained column set $R$ of relative measure at least $1/10$,
$$
 \mathbb E_{v,w}1_{R^2}1_{v\ne w}(H(v,w)_+)^s
 \ \ge\ {1\over 2000 n}(1/(200p))^s. \tag{1}
$$
Thus even at $s=16L+1$ the positive tail alone beats every fixed $C^s$.
This includes spectral cutoffs of the indicated accuracy.

**Construction.** Take $G_0={\rm SL}_2(\mathbb F_u)$ for arbitrarily large
odd primes, $n=u(u^2-1)$ by choosing columns successively, and $G=G_0^2$,
with graph $xyz=1$. Nontrivial unitary representations have dimension
$\ge (u-1)/2$. Indeed one factor acts nontrivially, and its upper unipotent
generator must have some nonzero cyclic frequency. Otherwise both upper
and conjugate lower additions act trivially, and they generate by elimination
(the upper, lower, upper additions with parameters $a,-1/a,a$ multiply
to the antidiagonal with entries $a,-1/a$, giving diagonals by multiplication
with the case $a=-1$). Conjugacy by determinant-one diagonals multiplies
frequencies by all nonzero squares. For any third set $Z$, the kernel
$1_Z(y^{-1}v)-|Z|/N$, $v=x^{-1}$, commutes with left translations and
kills constants. Its Gram operator has trace at most one by the mean
square bound. Each positive eigenspace carries a nontrivial action being
orthogonal to constants, so the original operator norm is at most
$\sqrt{2/(u-1)}$. Testing on indicators gives discrepancy $O(n^{-1/6})$.

Mark graph points of the first factor independently with probability $p$
and pull back their marks. With positive probability on every coarse box
the centered mark sum divided by $n^2$ is at most $n^{-1/10}$ in modulus.
Indeed the exponential moment at $|t|\le1$ of a centered summand is at most
$\exp(t^2)$ by the series and boundedness by one. Take $t=n^{-1/10}/2$
and both signs, then union bound over $2^{3n}$ boxes. For any fine box,
fix the second-factor graph point and apply this bound to its three
fibers, then average. Adding $p$ times the discrepancy proves the first
claim, since $p=n^{-o(1)}$.

For the second claim, on the relative row side let $D_i$ be all rows
compatible with a marked first-factor point at coarse column $i$.
Every original column above $i$ is supported there. The average of
$|D_i|$ in relative units over the column distribution is $\le2p$ by
the first claim with the third side full. Also the columns of $f$ of
mean below $4/5$ have mass below $1/100$, by applying that claim to
their subbox (the proof works down to $n^{-1/50}/100$). Thus within $R$
mass at least $1/20$ has mean $\ge4/5$ and $|D_i|\le100p$.
Group these columns by $i$. The mean Gram entry within each group for
$f$ is the squared norm of its mean column, at least $16/(2500p)$ by
Cauchy. Each column changes in norm distance by at most $n^{-9}$ by
testing on a normalized point mass. Since $f\le2n^{1/50}/p$, entries
change by $o(1)$ and have magnitude $\le n^{1/5}$ for large $n$.
The sum of squared group masses is at least $1/(400n)$. Diagonal pairs
cost at most $n^{1/5}/(N n^{-1/50})$ in the first moment. The mean on
remaining within-group pairs is therefore at least $1/(200p)$. Jensen
gives (1).

A full marked fiber contains false triangles since all second-factor
pairs occur. This obstructs just the raw moment upper bound from mixing
and spread, even after box costs $o(L^2)$. Using triangle avoidance there
may help. The square-root exponent for unrestricted group rank stands.

## Loop 2 · A four-cell spectral test with arbitrary common pair factors

Let $k$ be a finite field of size $n$, and $\psi$ a nontrivial additive
character into a coefficient field $K$ of characteristic different from
that of $k$, adjoining roots as needed. For concreteness compose a
nonzero prime-field linear functional with a primitive root of that prime
order. Write $x=(a,b),y=(c,d),z=(e,f)$ in $k^2$. Consider
$$
 T=\psi(ad+bc+af+be+cf+de+ace).
$$
All slices in every direction are character tables up to row and column
scalings and permutations. For instance with $z$ fixed the mixed form
has matrix with rows $(e,1),(1,0)$, and the formula is symmetric in
the parties. Dropping $ace$ gives identical slice profiles and rank one.
The binary family uses just signs over every field of odd characteristic.
For characteristic two use e.g. powers of three and coefficients in an
extension containing a primitive cube root of unity. The formula uses a constant
number of field operations given the field presentation.

**Model.** Divide a putative sum by arbitrary common nowhere-zero factors
$B(x,z)C(y,z)$. After division require the second and third pair factors
of term $i$, as functions of $z$ for each separate $x$ or $y$, to have
Fourier support sizes $\le b_i,c_i$ respectively. Frequencies and
coefficients can vary arbitrarily with that input. The first pair is
completely free. Even at width one the factors involving $z$ may be
arbitrary nowhere-zero tables for a single term.

Put $D=\sum_i b_i c_i\ge1$. If the sum agrees with $T$ except on fraction
$\epsilon$, then
$$
  1-8D^2\epsilon \ \le\ D^4(n^{-1/2}+n^{-1}). \tag{2}
$$
Over the complex numbers, if the common factors have modulus one and
the computed entries have modulus at most one, replace the left side by
$1-8\epsilon$. Thus exact rank with bounded widths is
$\Omega(n^{1/8})$, exponential in the input length, and the same holds
at one percent error under the modulus conditions. Even without them,
$\epsilon=O(n^{-1/4})$ suffices for that order. This is a bound on a
restricted decomposition, with no dependence on the size of $K$.

**Proof.** Denote the divided result at each cell by $P_{xy}(z)$. Its
spectrum is listed in $D$ slots of the form $\alpha_i(x)+\beta_i(y)$
by expanding products, repeating indices as needed and padding lists
with arbitrary frequencies. The characters
$\psi(u e+v f)$ are a basis by summation of nontrivial characters
(translate by an element with value different from one). On a rectangle
$x,x',y,y'$ the exact identity required is
$$
 P_{xy}P_{x'y'}=\lambda\psi((a-a')(c-c')e)P_{xy'}P_{x'y},
$$
where $\lambda=\psi((a-a')(d-d')+(b-b')(c-c'))$. All gauges cancel.
The two spectral lists intersect only if for some four slots
$$
 (a-a')(c-c')=A(x,x')+B'(y,y')
$$
by comparing first frequency coordinates. For fixed slots,
fixing $b,b',a',d,d',c'$ leaves $n$ rows, $n$ columns, and distinct rows
sharing at most one column by subtraction. If the row-column incidence density is $p$,
Cauchy on column degrees gives $n^3p^2\le n^2p+n(n-1)$, which yields
$p\le n^{-1/2}+n^{-1}$. Union bound over $D^4$.

On disjoint lists the difference has Fourier support at most $2D^2$.
A nonzero function of Fourier support $m$ occupies fraction at least
$1/m$. Indeed all its translates span dimension $\le m$ and a basis of
translates must cover the domain. If the difference vanishes identically,
disjointness forces both products zero, so every $z$ has an error in the
rectangle. Otherwise at least fraction $1/(2D^2)$ do. Averaging proves
(2). In the bounded complex case the inner product of the two sides on
disjoint lists is zero. Its integrand is one on correct positions and
has real part $\ge-1$ elsewhere, forcing at least half faulty. This
proves the strengthened version. The test also survives Laurent limits with fixed
lists and fixed gauges, by linearity of the cell support constraints.

## Loop 3 · Robust unrestricted wires, with and without sharing

On $h$ triples of independent bits the target sign is
$\tau=(-1)^{\bigoplus x_i y_i z_i}$. Test any residue set of
$W=c_0+\sum c_j Q_j$ modulo three or six, with integer weights and
arbitrary binary quadratics $Q_j$ (XORs of literals and pair ANDs).
Active gates have $3\nmid c_j$, and $S$ counts them. Write $w_j$ for
the number of triples touched by gate $j$ in its reduced binary polynomial.
One wire into the middle layer accounts for at most two touches.
All sums of touches below are over active gates.
The parity $P=W\bmod2$ at modulus six is a single arbitrary quadratic.
At modulus three take $P=0$.

**Multiscale theorem.** For any fixed absolute correlation $\rho>0$,
even with arbitrary sharing, the active middle gates need
$\sum w_j=\Omega_\rho(h\log h)$ and hence that order of incoming wires.
In fact for every subset $I$ of $m$ triples let $t(I)$ count active
gates touching at least two of them. Then
$$
 \rho\le \sqrt6\,\lambda^{t(I)}\theta^m,\qquad
 \lambda=(1+\sqrt3)/2,\qquad\theta=\sqrt{57}/8. \tag{3}
$$

Expand the test in complex characters of the cyclic group. Their coefficient
mass is at most $\sqrt6$ by orthogonality and Cauchy. Fix all external
variables. In each harmonic expand just the $t(I)$ factors by
$\xi^Q=(1+\xi)/2+((1-\xi)/2)(-1)^Q$ for sixth roots $\xi$, costing at
most $\lambda$ each. Inactive factors are signs or constants. Each
remaining summand times the target is therefore a quadratic sign times
a product of local sixth-root functions. The local factor in each triple
has odd total exponent modulo two in sixth-root notation. The target contributes three
once, and a quadratic truth table has even weight by summing monomials.

Square the absolute mean by averaging a translate times the conjugate
original over uniform shifts. For fixed shift the quadratic sign ratio
is affine, so this average over inputs factors across triples up to sign.
At nonzero local shift the eight entries form four opposite pairs. The
ratios within a pair are conjugate. If the local affine sign flips within
pairs the absolute mean is at most $\sqrt3/2$ by imaginary parts. Otherwise
the mean uses real parts with signs, and the four exponent differences
have odd sum modulo two. Hence for either orientation at least one pair
has real part after signing at most $1/2$ (the affine signs constant on
pairs flip an even number of pairs). The absolute bound is therefore $(3+1/2)/4=7/8$. Zero shift
costs one, giving squared bound $((1+7\cdot7/8)/8)^m$ as claimed.

Choose triples independently with probability $p=2^{-k}$,
$0\le k\le\lfloor\log h\rfloor$. Taking logs and expectations in (3),
$$
 cph-O_\rho(1)\le \sum_j\min(1,p^2 w_j^2),
 \qquad c=\log(1/\theta)/\log\lambda.
$$
Divide by $p$ and sum. Each gate costs at most $4w_j$ by splitting
the geometric sums at $pw_j=1$. The subtracted errors sum to $O_\rho(h)$.
These footprint constraints alone allow linear gates. For $h$ a power
of two put one footprint at each internal node of a complete binary tree
on the triples, touching exactly its descendants. Every nonempty $I$
has $m-1$ branching ancestors by suppressing unary vertices in the
spanning rooted subtree. Thus (3) is satisfied even at $\rho=1$ since
$\lambda\theta>1$ and $\sqrt6\theta>1$. The total is $h\log h$.

**Distinct ANDs.** Put $s=1+S$ and let $e$ count distinct $x_ix_j$
bottom pairs, $i\ne j$. At uniform error $\delta$ one has
$$
 1\le 4s\delta+4s^2(3/4)^{h^2/(h+2e)}. \tag{4}
$$
The same holds separately on each party, in particular
$\Omega(h^2/\log h)$ per party for polynomial size and
$\delta\le1/(8s)$. Affine corrections for negated literals do not affect
the statement.

Choose an independent set $I$ of size $l\ge h^2/(h+2e)$ by taking earliest
vertices in their closed neighborhoods in a random order, then Cauchy.
Freeze outside $x$ bits and vary $y,z$. On the remaining $x$ cube the
target is a signed character of frequency $u=(y_i z_i)_{i\in I}$.
The ternary score has at most $s$ possible frequencies affine in $y,z$,
since a bit over $\mathbb F_3$ is its sign minus one. Each parity branch
indicator has at most two, also affine. Include zero in the score list.
Except with probability at most $4s^2(3/4)^l$, $u$ is outside all pair
sums of the enlarged list obtained by adding either parity frequency
(zero included). Indeed any affine guess succeeds with probability at
most $(3/4)^l$. Expand equality in real binary characters. Each weight
$j$ character has absolute expectation at most $2^{-j}$ since a two-bit
product plus any affine function has bias of magnitude $1/2$.

On a largest parity branch the target is balanced under this exclusion
by orthogonality. A constant test there costs error at least $1/4$ on
the whole cube. Otherwise subtract the singleton residue from the score
and multiply by the branch indicator, giving $V$ of support in the
enlarged frequency list. If $V=0$ the same error bound holds. Else
$V(1\pm\tau)$ with sign choosing the singleton prediction is nonzero
by disjoint Fourier supports, has at most $4s$ frequencies, and is
supported on errors. Apply the translate argument of Loop 2 and average.
Using the score before squaring saves one factor of $s$.

**Restriction limit.** On $l$ isolated triples even a circuit with no
pair gates can reach one percent error using $2^{O(\sqrt l\log(l+1))}$
active gates. The integer sum of triple products lies within
$5\sqrt l$ of its mean except on probability at most $1/100$ by variance
$\le l/4$. On this interval of $d+1$ consecutive feasible integers any
ternary function of the sum interpolates in its binomial coefficients of
orders $0,\ldots,d$. The evaluation matrix has determinant one over the
integers by adjacent row differences and Pascal's rule inductively.
Each coefficient counts subsets of successful triples, so use the
corresponding sums of products over $\mathbb F_3$. Each product of
$j$ triples expands into at most $2^{3j}$ parity signs. Signs are bits
plus one, so interpolate the desired bit directly. Thus an exponential
gate requirement on the isolated restriction cannot extend to fixed
error by this route. Equation (3) counts wires including repeated uses
and literals. Near-quadratic distinct pairs at one percent remain open.

## Loop 4 · A ternary moment bound with unrestricted exceptions

Take an $m$-space $U$ of binary $x$ directions with minimum weight
$w\ge32m$. For example $m=\lfloor h/128\rfloor$ works for large $h$.
A random binary linear map from dimension $m$ sends each fixed nonzero
input to weight below $h/4$ with probability at most
$(2^{1/4}3/4)^h$ by Markov on two to minus weight. Union bound suffices.
Write $v=(y,z)$, and let $D$ be a space of at most $m$ dimensions of
$v$-functionals containing the mixed $x,v$ images of $U$ under $P$.
Such a choice always exists. Mixed images use bilinear cross
coefficients, mapping rows to column functionals.

Split the ternary score into three parts. Allow **free** arbitrary sums
of local functions of individual triples, **exceptional** $k$ arbitrary
quadratic bits, and the remaining **ordinary** gates. For each ordinary
gate take $b_i$ the dimension modulo $D$ of its mixed image of $U$.
At one percent error, with $r=1+\sum_{\rm ordinary}2^{b_i}$,
$$
 r\log 3\ \ge\
 \max_{j\ge0\ {\rm integral}}
 \{j(m-54)-(9+k)j(j+1)\}. \tag{5}
$$
For $k\le m/4$ and large $m$ this gives $r(1+k)=\Omega(m^2)$.
Take $j=\lfloor(m-54)/(4(9+k))\rfloor$ when $k\le m/100$ and
$j=1$ otherwise. In particular bounded ordinary mixed ranks force
quadratically many ordinary gates even with constantly many arbitrary
exceptions and unbounded local ternary contributions.

Partition into products of cosets of $U,D^\perp$. Parity splits into
row and column bits there by expansion. Split by them and discard classes
of relative size below $2^{-10}$ on either side. Remaining mass is at
least $1-4\cdot2^{-10}$, giving a rectangle of error $\le .0105$.
Keep rows with error $\le .011$, at least fraction $1/32$. Call the
result $X\times Y$, so $|X|\ge2^{m-15}$, and $Y$ has relative measure
at least $2^{-10}$ in its coset. Orient $\tau$ by a global sign to
make the singleton residue predict $+1$, and shift that residue to zero.
A constant test can be represented by testing the constant zero score
and orienting accordingly. The ordinary part, including offset, is
$a_x\cdot b_v$ in $\mathbb F_3^r$. Indeed removing row and column signs
from each quadratic sign leaves at most $2^{b_i}$ distinct rows, and
bits equal signs minus one.

For uniform $\eta\in\mathbb F_3^r$ set
$\phi=\omega^{\eta\cdot a_x}$, $\omega=\exp(2\pi i/3)$,
$F=\mathbb E_X\phi$, $T_j=\mathbb E_\eta|F|^{2j}$. Then
$T_0=1$, $T_j\ge3^{-r}$. Write $G(x,v)$ for the phase $\omega$ raised
to the local plus exceptional score, and $L=\lambda^k$ for the
exceptional mass bound by the two-term formula of Loop 3.
For either orientation $G'=G,\bar G$ put $A=\mathbb E_X\phi G'$,
$B=\mathbb E_X\phi G'\tau$. For $j\ge1$,
$$
 \mathbb E_{\eta,Y}|A|^{2j-2}|B|^2
 \le 2^k L^{2j} 2^{26-m} T_{j-1}. \tag{6}
$$
Also valid with $G'=1,k=0,L=1$.

Guess the $k$ pure $v$ bits of the exceptional quadratics and replace
them by their guessed constants inside each bit. Bound the nonnegative
expression on each matching set by integrating the modified expression
over the entire coset, costing $2^{10}$ for normalization and summing
$2^k$ guesses. Each modified phase still has the stated elementary
mass bound.

Expand powers in independent rows. Frequency averaging enforces equal
sums of the two halves of the $2j$ labels, of probability $T_j$ by
orthogonality. On equality of the two rows in the $B$ pair this costs
$T_{j-1}/|X|$ including label equality, by modulus one. Otherwise expand
exceptional phases. Each term on the $v$ side is a product of local
cube roots times an affine sign times the sign of $\sum d_i y_i z_i$
where $d$ is the difference of the two rows. Expand the coset measure
as a sum of at most $2^m$ signed linear characters by orthogonality.
On each of $\ge32m$ changed coordinates the four sixth roots have odd
total exponent. Some pair has different parity, so the squared magnitude
of their four-term sum is at most 13 (at least three unordered pairs
differ in parity, each losing at least one in the squared sum).
This costs at most $2^m(\sqrt{13}/4)^{32m}\le2^{-m}$. Use
$T_j\le T_{j-1}$ to obtain (6).

Sample $\eta$ with density
$|F|^{2j}/T_j$ and $v$ uniformly on $Y$. Put
$[e]=\mathbb E_X e\phi/F$, $U_0=[\tau]$, $R=T_j/T_{j-1}$.
Zero denominators have zero sampled mass. Then
$$
 \mathbb E|U_0|^2\le2^{26-m}/R,\qquad
 \mathbb E\|[e]\|^2\le\sup_x\mathbb E_Y\|e\|^2 .
$$
Use (6) with no phases for the first. For the second, after cancelling
denominators include zeros of $F$ and expand in rows as above. For
every surviving tuple the averaged error inner product is bounded by
the supremum by Cauchy, cancelling the normalization $T_j$.

Let $h_\pm$ be $\omega$ raised to plus or minus the full shifted score.
Write $A_\pm=[h_\pm],B_\pm=[\tau h_\pm]$, and $u,v'$ for brackets of
mistakes at positive and negative signs. Let $w'$ be the positive mistake
bracket weighted by $1,-1$ at scores $1,2$. Entrywise,
$$
 E_0=A_++A_--(1+3U_0)/2=3v'-3u,\quad
 E_\pm=A_\pm+B_\pm-1-U_0=-3u\pm i\sqrt3\,w'.
$$
Subtract either, both or neither of $E_\pm$ from $E_0$. Each resulting
squared modulus is bounded by
$Z=21(3|u|^2/4+|v'|^2+|w'|^2/4)$ by weighted Cauchy, and
$\mathbb E Z\le21\cdot.011$ by the vector bound.

If $R>2^{54-m}$ then with probability at least $1/32$,
$|U_0|\le1/512$ and $Z<.49^2$ by Markov
($2^{-10}+.231/.49^2<31/32$). In one orientation both brackets
$A_\pm,B_\pm$ have modulus at least $1/512$. Else select a small one
in each and subtract $E_\pm$ exactly where $B_\pm$ was selected,
leaving modulus at least $1/2-(2+3/2)/512>.49$.
Translate $\eta$ by $\pm b_v$ accordingly. The unnormalized $A,B$ at
the translated frequency both have modulus at least $|F|/512$.
Integrate $|F|^{2j}$ on this event with uniform measures, majorize by
$512^{2j}|A|^{2j-2}|B|^2$ after translation, and sum both orientations.
By (6) and $2\lambda^2<4$, in all cases
$R\le2^{54-m}(512\cdot2^k)^{2j}$.
Multiplication through $j$ proves (5).

## Loop 5 · A simultaneous obstruction to optimizing gate ranks

There are lists of $h$ active quadratics on $3h$ bits for which **every**
pair of independent $m$-dimensional direction spaces (meaning their sum
is direct), $256\le m\le 3h/2$, gives mixed rank $>m/2$ for all but
$\lceil64h/m\rceil$ gates. This allows arbitrary adaptive affine
embeddings and choices of origins, including mixing the three parties.

Indeed take independent uniform alternating polars, realized by choosing
the upper triangle of coefficients. After any invertible basis change
they remain uniform since congruence is a bijection. For fixed spaces
the mixed matrix is uniform on all $m$ by $m$ binary matrices.
Rank $\le t=\lfloor m/2\rfloor$ has probability at most
$2^{(m-t)(t+1)-m(m-t)}\le2^{-m^2/8}$. Count possible kernel
$(m-t)$-spaces by dividing ordered lists by at least
$2^{(m-t)(m-t-1)}$ bases per space, then demand zero on that space.
Union bound over $\le2^{6hm}$ ordered direction lists and $\le2^h$
subsets of $\lceil64h/m\rceil$ exceptions, then sum over $m$.
Failure probability tends to zero.

In particular (5) with the original gate list can be powerless for
**all** choices at once. Apply the obstruction to $U$ and any $m$-space
of $D^\perp$. A gate confined to one triple has mixed rank at
most one. Leaving a high-rank gate ordinary
already overwhelms the quadratic right side, and putting all such gates
in the exceptional set makes the displayed maximum zero. Here
$m\le h/32$ and we consider $m\ge256$. This is a limitation of charging gates separately. It does
not rule out a smaller rank of the **sum**, regrouping local functions
or a sharper joint estimate for the exceptional gates.

There is also a numerical ceiling to just charging Fourier mass against
quadratic correlation. The target itself has a linear-character expansion
of mass $(5/2)^h$ by multiplying the local expansions (constant $3/4$,
seven coefficients of modulus $1/4$). Thus any lower bound on required
mass valid even for exact answers, compared only with an exponential
allowance $\sqrt6\lambda^S$, can force at most $O(h)$ gates.
Superlinear unrestricted middle size remains open here.

## Loop 6 · TRY 82S.koszulprod to 83X.nofideal · SPLIT PORT

Here is an all-field border test on actual coefficient arrays. In
$E_X=K[X]/(X_i^2)$ let $d\ge2$ direct-sum spaces $U_i$ of linear forms
have dimension $s\ge3$ each, in $ds$ variables. With bases $u_{ij}$
form columns $M_J=\prod_i u_{i,J_i}$ indexed by $J\in[s]^d$. Use two
further square-zero rings with $s^d$ variables each and arbitrary linear
bases $V_J,W_J$. Take the tensor of coefficients of
$$
 H=\sum_J M_J V_J W_J
$$
on squarefree monomials of degrees $(d,1,1)$ on the three sides.
The x side has $\binom{ds}d$ letters. In a decomposition require each
term, viewed in these same coefficient coordinates, to be killed by
**some nonzero linear form on one party**, varying with the term.
This joint condition on a whole family of columns allows large flattening
ranks, e.g. all x columns divisible by a common coordinate, of available
dimension $\binom{ds-1}{d-1}$.

**Result.** At least $s$ terms are needed, even allowing arbitrary
arrays satisfying the annihilation condition in place of NOF terms.
It holds also for border in the sense of limits of sums over Laurent
series regular in total at zero, over any extension. For fixed $d$
this is polynomial in side size. The direct-sum hypothesis concerns
the target only.

**Intersection fact.** In a square-zero ring the ideals of $r$ nonzero
linear forms have a common nonzero homogeneous element of degree $\le r$.
To prove it match forms to distinct coordinates in their supports.
If this succeeds, perturb each form toward its matched variable by
adding $t$ times that variable. Their product is nonzero over $K(t)$
by the top coefficient. Take its lowest nonzero coefficient. This lies
in every original ideal. Indeed for each form separately undo its
perturbation by a diagonal variable scaling regular and identity at
zero. The whole transformed product belongs to that fixed ideal over
$K(t)$, so all expansion coefficients do by projecting to the quotient,
and the lowest is unchanged.
If matching fails, a family of forms uses fewer variables than its
size. To see this, start at an unmatched form of a maximum matching,
follow edges to coordinates and matching edges back. Every reached
coordinate is matched or there is an augmenting path. Take the product
of all coordinates in this deficient union. It belongs to every ideal
of a form supported there by multiplying that form by all but one
suitable coordinate and scaling. Remove all such forms, project the rest
off those coordinates and recurse. Multiply the result by the coordinate
product. This kills projection errors, stays nonzero by disjointness and
meets the degree budget. The empty family uses one.

**Product fact (82S).** In $E_X$ for independent spaces in direct sum
of dimensions $s_i\ge2$, nonzero homogeneous $p$ of degree
$e<\min s_i$ satisfies $p\prod U_i\ne0$ as a space of products.
Over $D=K[X]$
take for each basis its Koszul chain on exterior powers $1$ through
$s_i$, with exterior power one in position zero, basis generators of
internal degree their exterior degree. Tensor these truncated chains
over $D$ to give $C$ with product augmentation $a:C_0\to D$. The
differential deletes one basis entry multiplying by its linear form
with alternating signs and the tensor sign of preceding positions.
Opposite orders cancel and $a\partial=0$.

In the graded $D$-dual of one factor over its own variables, cohomology
is free generated by augmentation in position zero and a residue field
in position $s_i-1$ of internal degree $-s_i$. Indeed the full dual
tensors the one-variable multiplication maps, each with only cokernel,
and truncation restores the image of the first map. Extend all bases to
coordinates before taking this computation. Cohomology tensors over $K$
since graded vector-space complexes split by complements into cohomology
and identity pairs, with contracting homotopy extending over a tensor
factor by the sign rule. Hence at positive position $l$ the contributions
are indexed by nonempty $I$ with $l=\sum_I(s_i-1)$ and start in degree
$-\sum_I s_i>e-2(l+1)$ since $\sum_I(s_i-2)\ge e-1$.

The full Koszul chain $F$ on the original coordinate squares resolves
$E_X$ by the same one-variable argument, with generators of degree $2l$
at position $l$. If $pa$ vanished modulo squares lift the polynomial
representative times $a$ to $f_0:C_0\to F_1$, then lift
$f_{l-1}\partial$ to $f_l:C_l\to F_{l+1}$ by freeness and exactness,
all maps of degree $e$. Descend from the top. With higher maps cleared,
$f_l$ has dual cocycle components of degree $e-2(l+1)$, so for $l>0$
write $f_l=b\partial$, clear it and subtract $d_F b$ from $f_{l-1}$,
preserving the equations. Now $f_0$ is augmentation times a vector in
$F_1$. Cancelling a nonzero augmentation value in the polynomial domain
puts $p$ in the squares, a contradiction.

**Finish.** With $\le s-1$ terms the intersection fact on each side gives
nonzero $p_X,p_Y,p_Z$ with degrees $e_X+e_Y+e_Z\le s-1$ whose product
kills the sum. For Laurent limits scale each multiplier separately to
valuation zero and specialize. But more than $e_Y+e_Z$ of the $p_X M_J$
survive. Otherwise delete one basis vector per survivor from its indexed
factors, using the first block when $e_X>0$, leaving dimension
$\ge e_X+1$. When $e_X=0$ distribute the deletions over two blocks,
at most $s-2$ in either since $2(s-2)\ge s-1$. The remaining span would be killed by $p_X$, contradicting the
product fact. Over an infinite extension choose one functional nonzero on
all surviving columns (a finite product of nonzero linear polynomials
cannot vanish everywhere, by univariate root counting inductively).
After applying it the matrix on the other sides has rank above $e_Y+e_Z$
in the indicated bases. Multiplication by $p_Y$ on linear forms has
kernel dimension at most $e_Y$, since variables outside any one nonzero
monomial give independent products by inspecting its one-variable
extensions. Likewise for $p_Z$. Thus rank survives both multiplications.

With coordinate $V,W$ this same nonzero target has unrestricted NOF
rank **one**, via the diagonal test on the last two indices and the
coefficient on the first pair. This rules out importing the annihilator
condition automatically. All multiplications here test coefficient
arrays, without identifying Boolean multiplication with square-zero
multiplication. The probe checks finite instances only.
