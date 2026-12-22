# Seam 90X — Noiseless tests for dense quadratic residue gates

**Status.** The report gives an algebraic lower bound for the prime mismatch,
a nonlinear lower bound for real comparisons that handles carries, and
an exponential obstruction even to nonlinear witnesses on the actual
input cube. The desired superlinear **gate count with all restrictions
removed remains OPEN**. In particular the obstruction is itself a
linear-size circuit. No matrix hypothesis, search oracle, noise or
unproved complexity assumption is used.

## 1. Upper-bound audit and a common target — PROVED

A gate tests an arbitrary residue set of an integer quadratic on bits
modulo 6, or modulo 3 when specified. Literal products expand in this
model. Count occurrences, allowing arbitrary coefficients and offsets.
Write signs as $(-1)^b$, logs in base two, $e(t)=\exp(2\pi i t)$.

* A product of $d\ge1$ bits is a product of $m=\lceil d/2\rceil$ bits $y_j$
  each given by one pair or singleton. Over the ternary field, take
  one vector per nonzero line in $m$ dimensions, normalizing the first
  nonzero entry to one. For $v=y-\mathbf1$,
  $$
       [v=0]=1\ \oplus\ \bigoplus_a [a\cdot v\ne0].
  $$
  For $v\ne0$, varying the entry of $a$ at one nonzero position of $v$ shows exactly
  $2\cdot3^{m-1}$ unrestricted vectors give nonzero dot product.
  Halve for lines. Thus $1+(3^m-1)/2$ ternary gates suffice.
  Every fixed-degree sum of linearly many monomials is easy under
  parity, even at degree five and above.
* One ternary gate suffices up to degree four by testing the sum of
  two pair bits for 2, padding with ones. One gate cannot handle five because
  every ternary table interpolates in degree two using
  $1-(t-a)^2$ for a point. Substitution has degree at most four,
  whereas a product of five bits has nonzero full alternating sum.
  Over **six**, even eight bits take one gate. With $w$ the number
  of zero bits, test $4w+3\binom w2=0\bmod6$. Among $0,3,6$ only
  zero has even binomial coefficient. In the symmetric score class
  $a+bw+c\binom w2$ the gate cannot isolate zero on nine bits.
  At $3,6,9$ both nonconstant terms vanish modulo three, and the
  two term parities run through all nonzero pairs, one annihilated
  by any binary linear functional.
* An arbitrary four-block binary multilinear form of side $h$ takes
  at most $h^2$ gates under parity modulo-six middle tests. Slice as
  $\bigoplus_{ij} x_i y_j P_{ij}(z,w)$ for binary bilinears. Test
  $4x_i y_j+3P_{ij}=1\bmod6$ using integer lifts. In particular
  a linear number of such slices costs only linear size regardless
  of density. And ordinary MOD$_5$ of weight has a trivial $n$-gate
  SYM circuit using literals. None of these upper bounds yields
  hardness from degree or density.

Here is a single uniform target used below. On five independent $h$-bit
blocks $x,y,z,v,u$ let $J(a)_i=a_i\oplus\prod_{j<i}a_j$ for
$i=1,\ldots,h$ (empty product one), and set
$$
 T=(-1)^{[u=0]+\sum_i J(x)_i J(y)_i J(z)_i J(v)_i}.
$$
$J$ is addition of one modulo $2^h$ in little-endian order by
the carry rule, hence a permutation. Evaluation is linear time.
Fixing $x$ to all ones leaves an isolated exception on $u$.
The factor on the other blocks supplies a separate uniform test.
For any **real** polynomial $Q$ of degree at most three,
$$
                  |\mathbb E T e(Q)|\le B=(7/8)^{h/8}.       \tag{1}
$$
Apply Cauchy three times, duplicating $x,y,z$ in order. At each step
hold everything else outside the inner average, including earlier
copies, and multiply by the conjugate copy after squaring.
The eight-corner alternating phase sum cannot involve $v$ since
each surviving monomial meets all three duplicated blocks.
The sign exponent involving $J(v)$ now has coefficients the products
of the three coordinatewise binary differences of the $J$ outputs.
Averaging $v$ gives zero unless all products vanish. The three
differences are independent uniform strings, giving $(7/8)^h$.

Call the sum of absolute coefficients in a linear combination of
such phases its cost. Costs add and multiply as upper bounds since
exponents add. A test or its complement costs at most $\sqrt6$. To see this,
expand on the cycle in the characters $e(jt/6)$, orthonormal by the
geometric sum, then use Cauchy and squared coefficient sum at most
one. A real expression $A$ of cost $C$ satisfies
$|\mathbb E TA|\le BC$. Expanding an arbitrary sign table on the
$s$ scores gives $C\le6^{s/2}$ the same way. Thus $s=\Omega(h)$
for **all** tops. The encoding
of $T$ is a test candidate. Its optimum could still be linear.

## 2. A two-sided degree test for parity over ternary gates

**PROVED.** On $m$ bits, to isolate one point by parity of ternary
quadratic tests, delete constant gates and let $s$ remain. Translate
each score so the test (up to complementation) detects zero. Then
$$
             m\le 2s+2[s\text{ odd and all translated
                          scores zero at the point}].         \tag{2}
$$
More generally for positive degree budgets $d_i$ on the scores the
bound is $m\le\sum d_i+\max d_i$. In particular $T$ needs at least
$2\lfloor(h-1)/4\rfloor+1$ gates when $h\ge1$ by restricting as
above (equivalently use $h\le4\lceil s/2\rceil$).
Degree here is over $\mathbb F_3$. A function supported on one
Boolean point has degree at least $m$ by alternating summation
over the cube, which kills every monomial missing any variable.

Here is the **exact obstruction** to pushing this test. Write
$g(t)=1-2[t=0]$, $H(t)=\prod_i g(t_i)$ on the full ternary grid.
Among polynomials supported on $H=H(a)$ and nonzero at the given
$a$, the minimum weighted degree (cost $d_i$ per power of $t_i$)
is precisely
$$
 M(a)=\min_{J\subseteq\{i:a_i\ne0\},\ A\subseteq [s]\setminus J}
   \bigg(\sum_{i\in J}d_i+2\max\bigg\{\sum_{i\in A}d_i,
                                           \sum_{i\in I\setminus A}d_i\bigg\}\bigg).
                                                               \tag{3}
$$
Here $I=[s]\setminus J$. Indeed a basis on each coordinate is $1,t,g(t)$ of degrees $0,1,2$.
Reduce $t^3=t$ and change basis triangularly, which preserves the
maximum weighted degree of a reduced polynomial since the leading
monomials are distinct. The tensor products are independent by
successive one-variable evaluation. Multiplication by $H$ fixes the
$t$ factors ($tg=t$) and exchanges $1,g$ elsewhere. The required
support is exactly the eigenvalue condition $HP=H(a)P$.
Basis coefficients therefore come in complementary pairs with that
relative sign, or in fixed positions when $I$ is empty and the
sign is positive. At least one orbit contributes at $a$, forcing
its $J$ to be as stated. Conversely add the two indicated basis
vectors with relative sign $H(a)$. At $a$ they add to twice a
nonzero value, even in the fixed case. This proves (3).

Substitute the actual scores and take $a$ at the exception. The
result isolates that point, proving $m\le M(a)$. Taking $J$ empty
and assigning successive indices to the lighter side gives imbalance
at most $\max d_i$. With all $d_i=2$ the optimum is $2s$ when
$s$ is even or when $s$ is odd and one may put a single index into $J$.
Otherwise it is $2s+2$. This proves (2). Even arbitrary cancellations
among formal polynomials cannot improve this method to superlinear
size. Equations valid only on the actual score image are outside (3).

**On-image strengthening, also PROVED.** Translate input bits so the
exception is zero and write $q$ for the vector of scores. The signed ternary masses
$$
 \nu(b)=\sum_{x:q(x)=b}(-1)^{|x|}\quad\bmod3
$$
have $\nu(a)=1$, and vanish after summing on any fiber of a
projection to fewer than $m/4$ coordinates, by the same polynomial
argument. They annihilate **every** polynomial of degree $<m/2$.
Consequently, writing $k=\lceil m/2\rceil$, at least
$$
             3^{\lfloor k/2\rfloor}2^{k\bmod2}
$$
distinct score vectors have nonzero mass. To prove this for any
nonzero table annihilating degrees below $k$, take $k\le0$ as
the trivial bound one. Otherwise its sum vanishes so some coordinate
has $r=2$ or 3 nonempty slices. A polynomial of degree $r-1$ selects
one of those slices on the support by multiplying linear factors.
Each slice thus annihilates degrees below $k-r+1$. Induct and use
$2^2\ge3$. This support bound for annihilation alone is attained
by tensoring full ternary lines with constant mass (kill degrees
below two), one binary difference if $k$ is odd, and point masses
on unused coordinates. This is an exponential image requirement,
still only linear in gates.

## 3. Rank under partitions, XOR shifts and sign tests

These are **EXACT OBSTRUCTIONS** to particular rank arguments.
Use matrix rank over the indicated field, with the smaller dimension
as its ceiling. A rank bound obtained by summing the ranks of
individual terms needs a small per-term ceiling.

* On a fixed coordinate cut with smaller side $r$, for either $\mathbb F_2$
  or the reals, some ternary test achieves rank at least $2^r/3$. Pair $r$ coordinates across the cut and take their dot
  product $Q$. With $\omega$ a primitive cube root (in characteristic
  two adjoin a root of the irreducible $X^2+X+1$), the phase matrix
  $\omega^Q$ contains the tensor power of
  $\left(\begin{smallmatrix}1&1\\1&\omega\end{smallmatrix}\right)$.
  It has full rank by tensoring inverses. The phase is a sum of the
  three weighted residue indicators. Use subadditivity and invariance
  of rank under field extension by minors. Thus the rank ratio
  on any one cut is at most three. For a real threshold one includes
  the constant term and bounds sign-rank (least real rank with the
  prescribed strict signs) by the rank of its affine score.
  Ties can be removed by shifting the cut on the finite input set.
* Even for an arbitrary fixed nonnegative **weighted sum** of real
  ranks over coordinate cuts, one ternary test attains at least
  $1/6$ of the sum of ceilings. Choose all off-diagonal coefficients
  of $Q$ independently uniformly modulo three. On a fixed cut of
  dimensions $N\le M$, let $A$ be its complex phase matrix. The sum
  of squared absolute row inner products has expectation
  $NM^2+N(N-1)M$. Indeed for two distinct rows and two distinct
  columns at least one mixed coefficient has a nonzero multiplier
  in the four-corner difference, so the off-diagonal expectation
  cancels. For each realization this sum is at least
  $(NM)^2/\operatorname{rank} A$. Indeed, in an orthonormal basis of the
  column space the positive operator $AA^*$ has trace $NM$, so use
  Cauchy on its diagonal and include all squared entries (the sum is
  basis invariant by orthonormal expansion). Cauchy again gives mean
  rank at least $N/2$. A uniform choice among the three indicators
  gives mean real rank at least $N/6$. Sum first and choose a
  realization. This concerns ordinary rank as an upper bound in
  the sign argument, not the sign-rank of each indicator.
* For binary rank an alternative to splitting variables is to use
  **all XOR shifts**. For a bit function $f$ on a $d$-cube form
  $A_f(x,y)=f(x\oplus y)$. Then $A_f^2$ is the identity for odd
  support and zero otherwise over $\mathbb F_2$ because off-diagonal terms
  pair under translation by the nonzero shift. For all restrictions
  made by fixing arbitrary coordinates, the same three tests of
  total input weight modulo three include a full-rank one on each
  restricted cube. Indeed the parities of counts by residue are the
  coefficients of $X^a(1+X)^d$ modulo $X^3-1$ over the binary field,
  with $a$ the weight fixed. Evaluation at $\omega$ is nonzero.
  This works after any invertible reindexing of the free cube
  before forming the XOR matrix, since support size is unchanged.
  Thus even a weighted sum of these ranks has ceiling ratio at
  most three.

The simultaneous assertions concern fixed weights. They do not
analyze the rank of a sum after cancellations or an adaptive
choice made from a proposed representation.

## 4. A nonlinear threshold bound with unrestricted carries — PROVED

Let the top be a threshold with real weights. Its sign on the
attained vectors $b$ can always be written as nonnegative versus
negative of an integer affine form. To achieve this, shift ties away, approximate
coefficients by rationals within the positive finite margin divided
by twice the number of coefficients, and clear denominators.

Take **any** representation of the integer score, even one valid
only on attained vectors, by digits ordered most significant first according to
$$
       P_0=0,\quad P_j=B_j P_{j-1}+D_j(b),\quad 1\le j\le p .
$$
Here $B_j>2c$ are integer radices, $c\ge1$ integer,
$|D_j|\le c(B_j-1)$ and each integer digit depends on at most $k$
of the middle bits. Assume $p,k\ge1$. Digits can be signed, can
overlap arbitrarily and need not be linear. For exact computation
of $T$ one necessarily has
$$
                     h=O(k\sqrt p).                          \tag{4}
$$
More generally add $u$ to the right if any $u$ middle bits may
select a different representation, with uniform parameter bounds.

**Local carry rule.** While $|P_j|\le c$, it is uniquely determined
by $D_j\bmod B_j$, since the interval has length $2c<B_j$.
Once it leaves the interval the final sign is fixed. For example,
$P_{j-1}\ge c+1$ implies $P_j\ge B_j+c$. Define a tentative value
$\widehat P_j$ to be this representative in the interval or zero
if absent, and $\widehat P_0=0$. Output a symbol $a_j\in\{0,\pm1\}$
by testing $B_j\widehat P_{j-1}+D_j$ against the interval, zero
inside and its sign outside. Append $a_{p+1}$ equal to the sign
of $\widehat P_p$ with ties positive. The first nonzero symbol is
the decision by induction up to the first escape. Each symbol
uses at most $2k$ bits. No rule about how far a carry may propagate
has been assumed.

**A small witness for the first nonzero symbol.** Put $l=p+1$,
$z_j=l^{-1}\sum_{i<j}a_i^2$. Choose the least odd $m\ge2\sqrt l$
and use the polynomial
$$
 R(z)=m^{-1}\sum_{r=0}^{(m-1)/2}(-1)^r\binom m{2r+1}
                  z^r(1-z)^{(m-1)/2-r},\qquad
 A=\sum_{j=1}^l a_j R(z_j)^4.
$$
At zero $R=1$, elsewhere on $(0,1]$ it equals
$\sin(m\arcsin\sqrt z)/(m\sqrt z)$ by binomial expansion.
At the first nonzero the contribution is exact. At each subsequent
nonzero with $t$ previous nonzeros it has magnitude at most
$1/(16t^2)$. Their sum is at most $1/8$ by integral comparison.
This lower bounds the signed margin by $7/8$, independently of the
number of ties.

The absolute coefficient sum of $R$ is at most $4^m$ by expanding
each factor. Any table bounded by one on $2k$ bits costs at most
$6^k$ by expanding on their scores. This applies to $a_i$ and
$a_i^2$, hence also $z_j$ by averaging. Thus $A$ costs at most
$l\,6^k 4^{4m}6^{2km}$. Branching multiplies this by at most
$(2\sqrt6)^u$ by summing witnesses times their branch indicators,
exactly one active. Now (1) and logarithms give (4).

**Consequences with no conditions on middle matrices.** Suppose
an integer representative has $L$ binary columns, at most $d$
nonconstant signed unit digits per column (including multiplicities,
each a signed occurrence of a single middle bit or its complement)
and one constant signed cut digit per column. Take $c=d+1$ and group
$b_0=\lceil\log(2c+1)\rceil$ successive columns from the bottom,
padding at the top. Use $B=2^{b_0}$, $k=\max(1,db_0)$ and
$p=\lceil L/b_0\rceil$. Summing the geometric series gives the
required digit range. For $d\ge1$,
$$
              h^2=O\big(d^2 b_0(L+b_0)\big).                 \tag{5}
$$
Thus $L=O(s)$ and bounded overlap give $\Omega(h^2)$ occurrences.
This covers comparison of two binary integers formed from arbitrary
middle bits, counting each displayed bit occurrence. It allows exponentially large
weights even if all positions have distinct weights. In fact empty
columns need not count towards $L$ up to a logarithmic loss. If there
are $q$ occupied columns including cut digits, each empty run can be
shortened to $b_0$ positions if longer. A nonzero prefix then has
magnitude at least $2^{b_0}>c$ at the end of either run, fixing
the final sign. A zero prefix stays zero. Hence $p=O(q+1)$ after
compression and $h=O(db_0\sqrt{q+1})$, with no bound on the
original exponents. For $L=O(s)$
and $d\le s^{1/4}$ one gets
$\Omega((h^2/\log(2h))^{2/3})$ by considering $s<h^2$.
In comparison, unit-margin affine witnesses for comparing two
$t$-bit numbers require first-number coefficients $w_i\ge2^i$,
least significant first starting at one. Compare $2^{i-1}-1$ and
$2^{i-1}$ to the fixed second number $2^{i-1}$ to obtain
$w_i-\sum_{j<i}w_j\ge2$. Twice the difference plus one attains it.
The polynomial witness bypasses this specific obstruction.
For unrestricted real weights (4)–(5) are necessary tradeoffs whose digit
parameters need not be small.

## 5. Exponential obstruction on actual inputs, even for nonlinear witnesses

**PROVED.** There are polynomial-time explicit thresholds of $s$
disjoint four-bit ANDs ($s$ ternary quadratic gates) on $4s$ bits
for which **any** unit-margin sign witness, expanded in arbitrary
real polynomial phases of degree at most three, costs $2^{\Omega(s)}$.
More precisely there is a distribution on the actual inputs with
signed correlation $2^{-\Omega(s)}$ or smaller against every such
phase. This includes witnesses that depend on the attained image,
with no limit on degree as a function of gate bits. It obstructs
a universal subexponential-cost conversion. It says nothing against
a proof using uniform-input features of a particular hard target.

**Constructing the integers.** We give details to avoid random advice.
Take a large parameter $m$, all primes $p\le m$, and put
$$
 V=\prod p,\quad L_p=16\lceil\log p\rceil,\quad R=\sum L_p,\quad
 W=2^{\lfloor\log V/2^{20}\rfloor}.
$$
Thus $16\log V\le R\le32\log V$. To see that enumeration is
polynomial in $R$, the largest binomial coefficient of order $m$
is at least $2^m/(m+1)$. For each prime its exponent in a binomial
coefficient is at most $\lfloor\log_p m\rfloor$ by counting multiples of
successive prime powers in factorials, each subtraction leaving
zero or one. Hence $m-\log(m+1)\le(\log m)\log V$, enough for
trial division. For arbitrary large size budgets use the longest
initial prime list fitting the budget. The next prime is at most
$V+1$ by taking a prime factor there, so this changes size by at
most a constant factor. Equivalently scan successive integers
until the first overflow. Applying the binomial bound just before
that prime proves polynomial running time. Pad by unused gates.

For each $p$ construct $L_p$ residues $r$ with repetitions so every
$k\not\equiv0\bmod p$ has at least $L_p/8$ hits
$\|kr/p\|\ge1/4$, where $\|\cdot\|$ is distance to integers.
Multiplication by $k$ permutes residues. At least a third hit by
counting integers in $[p/4,3p/4]$ (at least $p/2-1$ for $p\ge6$,
and check $2,3,5$ directly). Starting at zero hits choose each next residue
minimizing $\sum_{k=1}^{p-1}2^{-\mathrm{hits}(k)}$, breaking ties
downward. The mean over choices is at most $5/6$ times the previous
sum. The final potential is below $2^{-L_p/8}$ since
$p\le2^{L_p/16}$ and $(5/6)^{16}<1/8$. This deterministic algorithm
uses only polynomially many operations on polynomial-length integers.

Make a list of $3R$ weights $w_i$ consisting of $R$ copies each
of $1,W$ and the $R$ integers $\lfloor Wr/p+1/2\rfloor$.
For all real $t$ with $1/W\le |t|\le1/2$,
$$
             \#\{i:\|tw_i\|\ge1/16\}\ \ge R/16.              \tag{6}
$$
Indeed if $|t|$ or $\|Wt\|$ reaches $1/16$ this is immediate.
Otherwise let $k$ be nearest to $Wt$. Then $1\le |k|\le W$.
Primes dividing $k$ cost at most $32\log W\le R/2$ entries.
At every hit of another prime the error relative to $kr/p$ is
at most $1/16+1/32$ by rounding, proving (6).

**The circuit and its dual.** Append one weight one. For each list
position take two disjoint four-bit products $b_i,b'_i$, all blocks
independent uniform before conditioning. Set
$$
      S=\sum_i w_i(b_i-b'_i),\qquad F=+1\ \text{iff }S\ge0.
$$
Thus $s=6R+2$. Both levels $S=\pm1$ have the same probability
$\rho\ge15/[256(3RW+1)]$. It suffices to force equality of the two sums before
the append (sum of squared probabilities, by Cauchy) and use the
last pair. Let the dual put equal mass on the uniform laws on
these levels respectively.

For any real degree-three $Q$, set $G(t)=\mathbb E e(Q+tS)$.
On the region in (6),
$$
                     |G(t)|\le2^{-R/2^{18}}.                 \tag{7}
$$
Use the same three duplications as in (1), on the first three bits
of all unprimed products grouped into three blocks, and average the
fourth bits. Each unprimed index has three differences all nonzero
with probability $1/8$, independently. If so it contributes factor
$|\cos(\pi tw_i)|$, else one, in the bound for the eighth power.
All other phases are independent of the fourth bits after
differencing. For a good index the factor in the first case is
at most $1-1/128$ since $|\sin(\pi u)|\ge2\|u\|$ by concavity
and $\sqrt{1-a}\le1-a/2$. Thus the eighth power is bounded by
$(1-1/1024)^{R/16}$, giving even the stated weaker bound by
$1-a\le2^{-a}$.

Integrate $G(t)(e(-t)-e(t))$ from $-1/2$ to $1/2$ and divide by
$2\rho$. Orthogonality of integer frequencies gives exactly the
signed pairing of $e(Q)$ with the dual. On $|t|<1/W$ the difference
has magnitude at most $4\pi |t|$. The pairing is therefore at most
$$
 \frac{4\pi/W^2+2\cdot2^{-R/2^{18}}}{2\rho}=2^{-\Omega(R)},
$$
since $R/2^{25}-1\le\log W\le R/2^{24}$. Pairing a unit-margin
witness gives at least one, proving the claim. Conversely the
affine form $2S+1$ costs $O(RW)=2^{O(s)}$, so the exponent is
sharp in order. This explains why the low cost for comparison
in Section 4 cannot extend to arbitrary real weights by the same
route. It also gives a linear lower bound for this family against
arbitrary tops by score expansion, despite its nonuniform dual.

## 6. A uniform-input test for unrestricted real THR

Section 5 used two thin levels. Here is a different necessary
condition on **every** exact real threshold for the Section 1 target.
It uses uniform mean magnitude instead of minimum margin. In particular
it tests cancellations in a whole group of terms at once.

**PROVED.** Put $n=5h$. Expand the real affine score of the threshold
in at most $6s+1$ phases $e(Q_i/6)$ including the constant,
using integer quadratics, and use a strict cut. For a difference
$D$ define $r(D)$ as the largest rank, over either prime field,
of a rectangular array of mixed coefficients on any two disjoint
coordinate sets. Take squarefree representatives. For every fixed
$C_0$ and $s\le n^{C_0}$ there exist constants $c,C>0$ depending
only on $C_0$ such that, for all sufficiently large $n$, **each**
integer $0\le r\le cn/\log n$ has some pair with
$$
          r<r(Q_i-Q_j)\le C(r+\log n)\log n .                \tag{8}
$$
No assumption on any of those ranks is needed. This forces many
scales of differences in a putative small exact circuit, but
does not force superlinear gate count. We give the proof
including the two estimates feeding it.

**Peeling linear phases.** A complex sum $f$ of at most $K\ge1$
affine phases modulo 12 on at most $n$ independent bits can be
rewritten in such phases with cost at most
$$
 A(K)\mathbb E|f|,\qquad
 A(K)=(2n+1)^{\lceil\log_{12/11}K\rceil}.
$$
For one term this is exact. Divide by one affine phase whose
coefficient on each bit separately is a most frequent coefficient
there. This preserves magnitude. For the result $g$, the difference
$g_j=g|_{x_j=1}-g|_{x_j=0}$ has at most $11K/12$ terms and mean
absolute value at most $2\mathbb E|f|$. For independent uniform $z$ telescoping gives
$$
 g(x)=\mathbb E_z g(z)+
 \sum_j\mathbb E_z (x_j-z_j)g_j(x_{<j},z_{>j}).
$$
By induction expand each $g_j$. Fixing coordinates and averaging
does not increase cost, and $x_j-z_j$ costs at most one for fixed
$z_j$ by the binary character. The recurrence gives the displayed
bound after restoring the phase. Zero sums require no terms.
In particular this avoids any condition-number or coefficient
assumption, even in the presence of exact dependencies.

**Two facts about quadratic phases.** For $r(D)\le r$, the function
$e(D/6)$ is a sum of at most $2^{16r}$ affine phases modulo 12
with scalar coefficients. To see this, split $D/6=D/2-D/3$.
For each prime separately take a largest invertible mixed minor
with disjoint row and column sets $I,J$ of size $t$. Off the
union, the symmetric mixed-coefficient array has a rank $\le t$
completion with entries
$$
       M_{ab}=D_{aJ}(D_{IJ})^{-1}D_{Ib}.
$$
Here $D_{ij}$ is the mixed coefficient. For $a\ne b$ the formula
follows by bordering the minor and eliminating the border, since
the enlarged determinant is zero. It is symmetric off the diagonal,
and for an empty minor take the zero matrix. Fix the union of the
exceptional coordinates for both primes, at most $4r$ bits,
restricting the completions further. Over either field any symmetric
matrix of rank $t'$ is a sum of at most $3t'$ scalar multiples of
$vv^T$. Indeed split off nonzero diagonal pivots by simultaneous
row and column elimination. When the diagonal vanishes use an
invertible two-coordinate off-diagonal block as pivot. The symmetric
cross term is obtained by subtracting two squares from the square
of a sum in outer-product notation. Undo basis changes.

Over three each such summand's off-diagonal contribution to the
polynomial is a scalar times $(v\cdot x)^2/2$ plus linear corrections.
Over two it is the corresponding $\binom{v\cdot x}2$ using ordinary
zero-one lifts, hence a table modulo four. Expanding each table
takes at most three or four linear phases respectively. For each
fixing, reinstating its indicator takes at most $2^{4r}$ binary
phases. Thus $2^{8r}3^{3r}4^{3r}$ is a valid count if both primes
use the crude three-per-rank estimate. To obtain $2^{16r}$ use
one per rank over three. If all diagonal entries vanish but the
matrix is nonzero, the sum of a suitable pair of basis vectors has nonzero
self-pairing, so change basis and use a diagonal pivot. Now
$2^{8r}3^r4^{3r}\le2^{16r}$.

Conversely, for **any real affine** $L$,
$$
             |\mathbb E e(D/6+L)|\le(15/16)^{r(D)/2}.        \tag{9}
$$
Fix outside a witnessing minor and duplicate its row bits by
Cauchy, leaving independent linear averages on the column bits.
Each has magnitude at most $7/8$ unless its mixed difference
coefficient vanishes modulo six, by the six cosines. For any $j$
specified columns simultaneous vanishing has probability at most
$2^{-j}$. Reduce at the witnessing prime, condition on the copied
row and all but $j$ pivot bits of the original. There is at most
one solution. Multiply the bounds $7/8+[{\rm vanishes}]/8$,
expand, and average to get $(15/16)^{r(D)}$ before the square root.

**Combining the estimates.** Greedily retain centers among the
score phases, assigning each term within difference rank $r$ of
an earlier center to one such center, otherwise opening a new one.
The score is $U=\sum_{j=1}^b e(Q_j/6) f_j$, now indexed by centers,
where each $f_j$ has at most $K=(6s+1)2^{16r}$ affine terms.
Write $A=A(K)$, $M_j=\mathbb E|f_j|$, $M=\sum M_j>0$.
By peeling, $U$ has cost at most $AM$ and supremum at most $AM$.
If all center differences have rank greater than
$D_0=64\log(2b A^2)$, (9) and the new expansions bound each
absolute cross inner product by $M_i M_j/(2b)$, since
$(15/16)^{32}<1/2$. Therefore
$$
 \mathbb E |U|^2\ge\sum M_j^2-M^2/(2b)\ge M^2/(2b),\qquad
 M/(2bA)\le\mathbb E |U|=\mathbb E TU\le BAM.
$$
The same implication holds with just one center. But
$\log(2bA^2)=O_{C_0}((r+\log n)\log n)$, so $2bA^2 B<1$
in the stated range for small enough $c$. This contradiction
gives (8) since centers have mutual difference rank above $r$.
Taking the next radius just above the previous upper endpoint
starting at $\lceil\log n\rceil$ forces
$\Omega(\log n/\log\log n)$ distinct pairs since each step increases
the radius by at most a constant times $\log n$ as a factor.

**OPEN.** The prime-mismatch test loses information upon passing
to formal scores. The rank tests in Section 3 do not control
cancellations. Section 4 gives superlinear size with the stated
digit bounds only, Section 5 rules out one blanket conversion, and
(8) still allows linearly many gates. I have no proof of noiseless
$\omega(h)$ middle gates on a polynomial-time target for unrestricted
$\mathrm{PARITY}\circ\mathrm{MOD}_3\circ\mathrm{AND}_2$,
$\mathrm{PARITY}\circ\mathrm{MOD}_6\circ\mathrm{AND}_2$,
$\mathrm{SYM}\circ\mathrm{MOD}_6\circ\mathrm{AND}_2$, or
$\mathrm{THR}\circ\mathrm{MOD}_6\circ\mathrm{AND}_2$. No novelty claim relative
to outside literature is made.

**Finite checks.** The probe tests the grid optimum by independent linear
systems on up to three ternary scores, all two-by-two ternary mixed
arrays in the fourth-moment test and 84,545 signed digit triples.
It checks the kernel up to length 32, greedy prime lists through 31,
and (6) throughout intervals for test scales 8, 16 and 32 enlarged
from the asymptotic prescription to exercise rounding. It also
tests level projection, phase peeling, completion and bias on
small arrays, including all two-by-two mixed arrays modulo six.
Asymptotic statements follow from the proofs, not finite tests.
