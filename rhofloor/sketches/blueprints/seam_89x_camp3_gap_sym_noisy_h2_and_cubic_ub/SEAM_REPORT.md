# Seam 89X — Explicit tests for quadratic residue gates

**Result and limit.** The new size bound here is sharp up to constants
for a family of symmetric tops with linearly many changes. On $3h$
bits a gap $L$ with $\log L=o(h)$ between changes costs $\Omega(hL)$
middle gates, even with arbitrary dense quadratic scores modulo six.
The proof allows clusters, exceptions, extra control bits and some
error. It gives a local necessary condition on **every** symmetric top.
With independent flips at rate $0<p\le1/4$ just before an unrestricted
symmetric top, the size at fixed positive advantage is
$\Theta(h+p h^2)$.
We also give a degree versus size inequality for periodic and real
threshold tops and two exact barriers to using phase expansions.
The requested superlinear result for completely free SYM or the fixed
prime mismatch at bottom width two remains **OPEN**.

Use independent uniform bits, sign $(-1)^b$, base-two logs. A middle
bit can test any subset of residues of an integer polynomial of degree
at most two modulo six. This includes either prime by lifting the set.
Expanding literals and using $x^2=x$ covers arbitrary weighted
width-two ANDs with offsets. Count occurrences, with no charge for
coefficients or wires. There is no matrix hypothesis. Any additional
restriction on a top or on bottom degree is stated explicitly.
All targets below have uniform polynomial-time algorithms.

## 1. What an optimal single-phase argument costs

**PROVED.** Put $T=(-1)^{\sum_i x_i y_i z_i}$ on three $h$-bit blocks.
Write $e(t)=\exp(2\pi i t)$. For every real quadratic $Q$,
$$
 |\mathbb E T e(Q)|\le B=(3/4)^{h/4}.
$$
Cauchy first duplicates $x$ holding $y,z$ fixed, multiplying by
the conjugate copy. A second Cauchy duplicates $y$ holding $x,x',z$
fixed. In the fourth-power bound the alternating sum of $Q$ is
independent of $z$. Averaging $z$ cancels unless each pair of binary
differences in $x,y$ has zero product. This costs $(3/4)^h$.

For a sum of phases call the sum of absolute coefficients its cost.
Costs add under addition as an upper bound and multiply under products
because exponents add. A gate bit or its complement costs at most
$\sqrt6$, by expanding its table in the six characters $e(jt/6)$.
Their orthogonality follows by summing a geometric progression.
Squared coefficient mass is the mean square, at most one, so use
Cauchy. Thus any real expression $P$ of cost $C$ satisfies
$|\mathbb E TP|\le BC$. In particular a single modular test on
width-two ANDs (the literal two-layer MOD$_6$ after AND$_2$)
cannot compute $T$ once $\sqrt6 B<1$, regardless of bottom size.
This does not collapse two modular layers.

**EXACT OBSTRUCTION, including sign witnesses.** On $s$ formal
ternary scores let $H=\prod_i g(t_i)$ with $g(0)=-1$, $g(1)=g(2)=1$.
Even allowing any real table $P$ with $HP\ge1$ everywhere, the
least character cost is exactly $(5/3)^s$. The coefficients of $g$
are $(1,-2,-2)/3$, giving the upper bound. The dual table
$D(t)=1-e(t/3)-e(-t/3)$ takes values $(-1,2,2)$ and has all
coefficients of modulus one. The uniform pairing of $P$ with
$\prod_i D(t_i)$ is at least $(5/3)^s$ and at most its cost.
Translations, complements and lifting to six give the same conclusion
for the corresponding tests (use the lifted dual). Independently,
on $n$ bits **every** target sign has correlation at least $2^{-n/2}$
in absolute value with some linear character $e(a\cdot x/3)$.
Indeed the average squared correlation over independent uniform ternary
$a$ is $2^{-n}$ by canceling unequal inputs. So paying for a unit-margin
witness on all formal residues and using one uniform phase maximum
cannot exclude superlinear $s$. This does not cover witnesses adapted
to the attainable image or cancellation among phases.

For $T$ there is an even more direct obstruction. One ternary test
$x_i y_i+z_i\equiv2$ computes each triple product. Parity uses $h$
gates. Even a product of four bits is one test by replacing $z_i$
by a second pair product. Thus the diagonal cubic itself has
$\Theta(h)$ exact complexity for the unrestricted parity model
(the lower bound follows from the expansion). A different target
is indispensable there.

## 2. Optimal rounding to higher prime powers

**PROVED.** A ternary bit $b=\delta(Q)$ for a periodic zero-one
table of period three has a real polynomial lift $P$ of degree at
most $2k\deg Q$ taking integer values with $P\equiv b\pmod{3^k}$
on bits. First reduce coefficients of $Q$ to nonnegative residues.
With $E$ translation by one and $\Delta=E-1$, on periodic tables
$\Delta^3=-3E\Delta$, so $\Delta^{2k+1}=(-3E)^k\Delta$.
Expand $E^t=(1+\Delta)^t$ at zero for integer $t\ge0$, retaining
$\sum_{j=0}^{2k}\binom tj\Delta^j\delta(0)$, then substitute $Q$.
All omitted terms are multiples of $3^k$.

**Exact degree witness.** For $\delta=1_{0\bmod3}$ and $Q$ the
sum of $2k$ disjoint pair products, the full $4k$-variable alternating
difference is $\Delta^{2k}\delta(0)$. Indeed inclusion-exclusion on
each pair acts by $E-1$. This value is nonzero modulo $3^k$ since
$\Delta^{2k}=(-3E)^{k-1}\Delta^2$ and $\Delta^2\delta$ only takes
$1,-2$. Any lower-degree polynomial misses a variable in each
monomial and has zero full difference. This proves sharpness even
for real polynomials congruent pointwise. With single bits in place
of pairs the same argument gives degree $2k$.

**Exact cost on bit outputs.** Allow phases $e(jb/M)$ with $M=3^k$.
For a desired $e(\theta b)$ bracket $\theta$ between consecutive
multiples of $1/M$ with midpoint $c$. Write $u=\pi/M$ and
$v=2\pi(\theta-c)$. After centering $b$ at $1/2$ and extracting
the common midpoint phase, the two endpoint vectors have entries
$e^{\pm iu/2}$ in opposite orders. To produce entries $e^{\pm iv/2}$
use nonnegative coefficients with sum $\cos(v/2)/\cos(u/2)$ and
difference $\sin(v/2)/\sin(u/2)$, allowed since $|v|\le u$.
Undo centering by scalar phases. Thus cost is at most
$\sec(\pi/(2M))$. For parity this worst case is exact even for
joint unit-margin sign representation on the whole bit cube with
different odd moduli $M_i\ge3$. The uniform pairing of parity with any
allowed product character has modulus
$$
 2^{-s}\prod_i |1-e(j_i/M_i)|.
$$
Equivalently it is the product of $|\sin(\pi j_i/M_i)|$, at most
$\prod_i\cos(\pi/(2M_i))$. Pairing with a unit-margin witness
gives at least one. The product of the two-endpoint constructions
attains the reciprocal cost. In natural logs the per-bit worst cost
lies between $1/M^2$ and $3/M^2$, by integrating
$x\le\tan x\le2x$ for $0\le x\le\pi/6$ (differentiate).

This converts a top Fourier character to a sum of **real polynomial
phases**, no approximation error and no factor per choice of lift
other than the stated cost. We next test higher degrees on a target
without the diagonal cubic's immediate upper bound from triples.

## 3. A deterministic tensor and the loss in differencing

**PROVED.** Let $m$ be a power of two, $d=4k$, $k\ge1$,
$n=(d+1)m$. Use $d+1$ independent $m$-bit field elements and
$$
 F=(-1)^{\lambda(x_1\cdots x_{d+1})},
$$
where $\lambda$ takes the low basis bit. Here is an explicit field
algorithm. Start with the binary field and $a=1$. At size $2^r$ keep
$\operatorname{Tr}(a)=\sum_{j=0}^{r-1}a^{2^j}=1$.
Adjoin $z$ with $z^2=z+a$, using coordinates $b+cz$ with $b$
in the low half. Every $t$ has $t^{2^r}=t$ by multiplying all nonzero
elements after permuting them by a nonzero scalar. Thus
$\operatorname{Tr}(t^2+t)=0$, and the quadratic has no root.
Polynomial division and Bezout give a field in the quotient.
Repeated squaring gives $z^{2^r}=z+1$, so the new trace of $az$
is the old trace of $a$ by pairing terms $r$ apart. Keep $az$.
Multiplication takes a constant number of half-size operations per
level plus linear bit work, hence polynomial time. Unit vector
substitution gives any tensor coefficient in polynomial time.

For every real polynomial of degree at most $d$,
$$
 |\mathbb E F e(Q)|^{2^d}\le 1-(1-2^{-m})^d\le d2^{-m}.
 \tag{1}
$$
Duplicate the first $d$ blocks successively as in Section 1,
holding all other variables including previous copies outside at
each Cauchy step. Every surviving monomial of the alternating
difference must meet all duplicated blocks, leaving no final-block
variable. By distributivity the sign becomes
$(-1)^{\lambda(x_{d+1}\prod_{j=1}^d(x_j+x'_j))}$. A nonzero product permutes the field
and the bit balances. The probability of a zero product gives (1).

For $s_1$ affine and $s_2$ genuinely quadratic ternary tests, use
$M=3^{2k}$ and $3^k$ respectively. Allow an additional $u$ arbitrary
quadratic residue bits modulo six as controls selecting the top.
For **any SYM, any real THR, or any weighted modular top of fixed
modulus** on the ternary bits, absolute correlation is at most
$$
 (2\sqrt6)^u A\exp\!\left(3s_1/81^k+3s_2/9^k\right)
 (d2^{-m})^{1/16^k}.                                      \tag{2}
$$
Here $s=s_1+s_2$, $A=\sqrt{s+1}$ for SYM, $\sqrt p$ for
modulus $p$, one for parity, and $O(1+s\log(s+2))$ for THR.
Indeed sum over control patterns, multiplying by their indicators.
Expand SYM on counts modulo $s+1$ or the modular table modulo $p$.
Cauchy gives the indicated costs. Each resulting frequency factors
across bits, so Sections 1–2 and (1) apply.

For clarity we give the real-weight details. A nonconstant threshold
on integer rows $v$ with $D$ entries bounded by $H\ge1$ in
absolute value (include a constant coordinate) can use integer
coefficients of magnitude at most $D!H^D$. Move the cut slightly to
remove ties, orient rows by their labels and scale for margins at
least one. Keep independent columns spanning the column space,
of count $r$. Starting with a feasible vector, if tight rows fail
to span, move in a direction perpendicular to them, with sign
chosen to decrease some other constraint. Stop at the first new
tight row. Its independence increases the tight rank. At rank $r$
multiply the solution by the absolute nonzero integer determinant.
Cramer's rule and the permutation expansion give $r!H^r$ as claimed.
For $s$ bits take $D=s+1,H=1$. On integers of magnitude $\le R=
(s+1)(s+1)!$ the sign cut is a cyclic interval table modulo $2R+1$
up to orientation. Each nonzero frequency $j$ with representative
$|j|\le R$ costs at most $1/|j|$ by the geometric sum and
$\sin t\ge 2t/\pi$ on $[0,\pi/2]$ by concavity. Summing by
dyadic groups proves the THR estimate. Constant tables cost one.

**Tradeoff and EXACT OBSTRUCTION for this calculation.** At constant
absolute correlation, when $s$ is polynomial and $m/16^k\gg\log n$
(here $\gg$ means ratio tending to infinity),
$$
             u+s_1/81^k+s_2/9^k=\Omega(m/16^k).
$$
For $u=0$ and $k=\lfloor(\log m)/8\rfloor$, writing $A_m=m(81/16)^k$ and
$C_m=m(9/16)^k$, we have $\max\{s_1/A_m,s_2/C_m\}=\Omega(1)$.
The affine scale $A_m$ is superlinear in $n$ and the quadratic scale $C_m$ is sublinear.
This is a fan-in tradeoff only. Even using the exact survival
probability and optimal whole-bit parity cost, the threshold for
$s_2$ furnished by that product bound at correlation one is
$$
 \frac{-\ln(1-(1-2^{-m})^{4k})}
 {16^k\ln\sec(\pi/(2\cdot3^k))}\le m\ln(2)(9/16)^k .
$$
Thus increasing precision cannot repair this proof. The two exact
witnesses in Section 2 concern separate worst cases. They do not
exclude exploiting dependencies between gates. No counting oracle
or enumeration of candidate tensors occurs here.

## 4. A polynomial with prescribed, separated sign changes — PROVED

We return to the explicit cubic and the **full** modulo-six middle
layer. A product with one linear factor per change can lose a
logarithm per change. We instead build a bounded polynomial whose
value recovers away from a change. Exact locations matter, especially
when two adjacent integer counts get opposite labels.

Let $1\le L\le s$ be integers. Suppose the prescribed changes
$0<r_1<\cdots<r_b<s$ have consecutive gaps at least $L$.
There is a polynomial $P$ in $w/s$, of degree $O(s/L)$, with the
desired sign between roots, vanishing at the roots, and for $0\le w\le s$
$$
 \frac1{64}\min(1,\operatorname{dist}(w,\{r_j\})/L)
          \le |P(w/s)|\le1.                                 \tag{3}
$$
For no changes take a constant sign. Otherwise write $x=w/(2s)$,
$y_j=r_j/(2s)$, $m$ the least odd integer at least $8192s/L$,
and $M=mL/(2s)\ge4096$. Use the even polynomial
$$
 R(t)=\frac{\sin(m\arcsin t)}{mt},\quad K=R^4,\quad
 I=\int_0^{1/2}K(t)\,dt,\quad J(t)=I^{-1}\int_0^t K(v)\,dv .
$$
The binomial expansion of $(\cos\theta+i\sin\theta)^m$
shows $R$ has degree at most $m-1$ and $R(0)=1$. We only use
$|t|\le1/2$. With $z=m|t|$,
$$
 |R|\le\min(1,z^{-1}),\quad |K'|\le8m\min(1,z^{-3}),\quad
 1/(8m)\le I\le2/m.                                         \tag{4}
$$
Indeed $R$ is the average of $e^{ij\arcsin t}$ for
$j=1-m,3-m,\ldots,m-1$ by a geometric sum. Differentiate to get
$|R'|\le2m$. For $z\le1/2$ one has $m|\arcsin t|\le1$,
so $R\ge5/6$ by $\sin u\ge u-u^3/6$ on $[0,1]$ (integrate
$\cos u\ge1-u^2/2$). Thus $K\ge1/4$ there. This gives the lower
integral bound, and integrating $\min(1,z^{-4})$ gives the upper.
Consequently $|J|\le1$, $J'\ge m/8$ for $z\le1/2$,
$|J'|\le 8m\min(1,z^{-4})$, and
$|J(t)-\operatorname{sgn}t|\le 3z^{-3}$ for $z>0$
by integrating the tail.

Let $\sigma_j$ be the sign immediately to the right of $r_j$.
Write the desired step as $c+\sum_j\sigma_j\operatorname{sgn}(x-y_j)$
by matching the initial value and jumps. Replace the signs in this
sum by $J$ to get $G$. For a nearest $y_i$, the other sign terms
with the constant cancel exactly since the two neighboring step
values are opposite. The other centers $j$ have
$m|x-y_j|\ge |j-i|M/2$ by the triangle inequality. The sum of
inverse cubes of these scaled distances is at most $32/M^3$
by $\sum_{l\ge1}l^{-3}\le2$. It follows that
$$
 |G-\sigma_i J(x-y_i)|\le96/M^3,\qquad
 |G'-\sigma_i J'(x-y_i)|\le256m/M^3 .
$$

Enforce exact zeros by solving
$\sum_j K(y_i-y_j)a_j=G(y_i)$.
The coefficient matrix differs from identity by maximum absolute
row sum at most $32/M^3<1/2$. Inverting by the convergent geometric
series (row sums multiply as upper bounds) gives
$\max|a_j|\le192/M^3$. For
$H=G-\sum_j a_j K(x-y_j)$ the two errors above are therefore
at most $480/M^3$ and $4000m/M^3$, using (4) and including the
nearest center. If $m|x-y_i|\le1/2$ integrate from the exact zero,
using $\sigma_i H'\ge m/16$ throughout this interval. Otherwise
$|J(x-y_i)|\ge1/16$ and the first error is less than $1/32$.
Thus $H/2$ has the required signs and bounds (3), since
$m|x-y_i|\ge |w-r_i|/L$ and $|H|\le2$. Its degree is at most
$4m$, proving the lemma.

**Substitution cost.** If a degree-$D$ polynomial has absolute value
at most one on $[0,1]$, its monomial coefficient sum in absolute
value is at most $12^D$. For $D>0$ interpolate at $j/D$,
$0\le j\le D$. The $j$th basis polynomial has numerator coefficient
sum at most $2^D$ and denominator magnitude $j!(D-j)!/D^D$.
Summing gives $4^D D^D/D!\le(4e)^D$ by integrating $\ln t$
to bound $D!\ge(D/e)^D$. Here $e$ without argument is Euler's
number, less than three by the factorial series. The constant
case is immediate. For a count $W$ of $s$ gate bits, $W/s$
has cost at most $\sqrt6$. Thus substitution costs at most
$(12\sqrt6)^D$.

## 5. Local density, arbitrary defects and a tight size bound

**PROVED.** Allow $u$ extra unrestricted quadratic residue bits
to select the symmetric table. Even the $s$ counted bits may
depend on that selection, with fresh dense scores on each branch.
On each branch label the integer counts $0,\ldots,s$ by signs,
extending unattained values freely. Place roots at half-integers
between adjacent opposite signs. Suppose at most $r$ roots can
be removed so every half-open interval of length $L$ contains at
most $q$ remaining roots, $1\le q\le L\le s$, $0\le r\le s$.
The removed roots may depend on the branch. Exact computation of
$T$ forces
$$
 h=O\!\left(u+q s/L+q\log(2L/q)+r\log(2s/r)\right).          \tag{5}
$$
Omit a zero term. This also holds with overall error at most
$$
 \tfrac14 (q/(256eL))^q (r/(4es))^r,                         \tag{6}
$$
taking an empty product as one. For an exact circuit one may
choose extensions after seeing all attained weights. For an
inexact circuit use extensions agreeing with its predictions there.

Color the remaining roots cyclically in increasing order with $q$
colors. The $(i+q)$th root is at least $L$ past the $i$th. Use
Section 4 for each color. At an integer $w$ pick the nearest root
of each nonempty color. The $j$th smallest distance is at least
$j/4$, since at most two distinct half-integers occur at each
distance $1/2,3/2,\ldots$. Empty colors may be placed at infinite
distance. As $q\le L$, the product has magnitude at least
$q!/(256L)^q$. Insert each removed root $b$ as a factor
$(w-b)/s$ and adjust the global sign. With $r'$ actual removals
this costs at most $(1+\sqrt6)^{r'}$ in phases and gives an
additional margin $r'!/(4s)^{r'}\ge r!/(4s)^r$. The resulting
expression is bounded by one on all integer counts. Its magnitude
there is at least $\mu=(q/(256eL))^q(r/(4es))^r$.

Sum the branch expressions times their control pattern indicators.
On any input exactly one survives. The total cost is at most
$(2\sqrt6)^u (12\sqrt6)^{O(q s/L)}(1+\sqrt6)^r$.
The correlation with $T$ is at least
$\mu(1-\mathrm{err})-\mathrm{err}\ge\mu/2$ under (6).
Section 1 and logarithms give (5). With no regular roots one
can omit the $q$ terms and their factor in the margin altogether.

**New regime.** With one branch and gaps at least $L$,
$h=O(s/L+\log(2L))$. Thus for $\log L=o(h)$ the lower
bound is $\Omega(hL)$, even at error $1/(1024eL)$.
An explicit matching top is $(-1)^{\lfloor W/L\rfloor}$ of
period $2L$. Repeat each Section 1 triple test $L$ times.
This uses $hL$ occurrences and attains every count $jL$,
$0\le j\le h$, hence **$h$ attained changes**.
The lower bound applies even to a competing circuit with other
scores and another table subject only to the stated full-table
spacing. Choosing $L=\lceil h^\epsilon\rceil$ for any fixed
positive rational $\epsilon$ gives $\Theta(h^{1+\epsilon})$.
Using the gaps in the product of linear factors already gives the exact size bound.
The bounded polynomial also gives the stated error tolerance of order $1/L$. The spacing is on an extension of the actual
labels in count coordinates. If $L>s$ use the same inequality
with $L$ replaced by $s$. This case cannot persist when
$\log L=o(h)$.

For another example a top testing $W\equiv0\pmod L$ has two
changes per period for $L\ge2$, so $q=2$ works despite adjacent
changes. It too costs $\Omega(hL)$ under the same growth condition
for exact computation. For even $L$, repeating the triple tests
$L/2$ times gives the positive sign exactly at even parity.
These periods grow in the superlinear examples. At fixed period
the displayed argument does not give a superlinear conclusion.

More generally if $s$ is polynomial in $h$, $u=o(h)$,
$r=o(h/\log h)$ and $q=o(h/\log h)$, (5) forces
$s=\Omega(hL/q)$. For instance $L=\lfloor\sqrt s\rfloor$,
$q=1$, $u=r=0$ force $s=\Omega(h^2)$, with equality in order
at $s=h^2$ by the example above. This quadratic lower bound also
allows $r=\lfloor h/(\log h)^2\rfloor$ completely irregular
changes and $u=\lfloor\sqrt h\rfloor$ arbitrary control bits.
Indeed one need only consider $s<h^2$ and then $r\log(2s/r)=o(h)$.

Separately, even the choice
$L=\lceil s/\log(2s)\rceil$, $q=1$, $u=r=0$ forces
$s=2^{\Omega(h)}$, since (5) then gives $h=O(\log(2s))$.
Size $h2^h$ suffices by repeating each bit $2^h$ times, which
meets that spacing. For this exponential lower bound, extensions
with $r\log(2s/r)=o(h)$ and $u=o(h)$ still work by (5).

**PROVED, unrestricted table with adversarial flips.** Suppose
every input stays correct under up to $t$ arbitrary middle-bit
flips. Two different target signs require actual counts at least
$2t+1$ apart, since the integer radius-$t$ intervals clipped to
$[0,s]$ would otherwise intersect and every count there is attainable
by flips. Extend the table by putting a change just after each earlier
count of a consecutive opposite pair. Successive changes are at least
$2t+1$ apart. Hence $s=\Omega(h(2t+1))$ if $\log(2t+1)=o(h)$.
Repeating each triple test $2t+1$ times and rounding to the nearest
multiple attains this order. This assumption is stronger than exactness.

**PROVED, unrestricted table with independent flips.** Independently
complement each middle occurrence with probability $0<p\le1/4$.
For $s\ge1$ and any symmetric sign table, with $Y$ its noisy output,
$$
 |\mathbb E TY|\le C\frac{s}{h}\min(1,(ps)^{-1/2})+2^{-c h}       \tag{7}
$$
for absolute positive constants $C,c$. In particular fixed positive
advantage requires $\Omega(h+ph^2)$ occurrences, since both
$s/h$ and $\sqrt{s/p}/h$ must be bounded below. There is no
smoothness or alternation assumption on the table.

To see this, let $f(w)$ be its conditional mean on a clean string
of weight $w$. Compare two strings differing in one position.
A flip channel can be implemented by refreshing to a fresh fair bit
with probability $2p$, otherwise keeping the input. Given refresh
positions among the other $s-1$ bits, their count is a constant
plus a sum of $k$ fair bits, $k$ the number refreshed. Changing
the last input changes the expectation by at most twice the peak
mass of that sum. Indeed the sum of absolute differences of its
mass sequence and the unit translate is twice the peak by
unimodality, clear from consecutive binomial ratios. The peak
is at most $\sqrt{2/(k+1)}$. For $k=2j$ it is
$\prod_{i=1}^j(2i-1)/(2i)\le1/\sqrt{j+1}$ by squaring each
factor and comparing with $i/(i+1)$. Adding a bit cannot increase
it. By integrating $(1-2p+2pt)^{s-1}$ from zero to one,
$\mathbb E[1/(k+1)]\le1/(2ps)$. Cauchy gives
$|f(w+1)-f(w)|\le 2\min(1,(ps)^{-1/2})=D$.

Here are details of the polynomial approximation. Linearly interpolate
$f$ at $x=w/(4s)-1/8$ and extend constantly to the rest of the
line, obtaining $g$ of Lipschitz constant $4sD$ bounded by one.
Use $K,I$ of Section 4 with any odd $m$. On $|x|\le1/8$ the polynomial
$$
 P(x)=\frac1{2I}\int_{-3/8}^{3/8} g(y)K(x-y)\,dy
$$
is bounded by one, as the differences are in $[-1/2,1/2]$.
Relative to the unit integral of the normalized kernel there,
the missing mass is at most $3\cdot4^3/m^3$ by the tail estimate
since the difference interval contains $[-1/4,1/4]$.
Its first absolute moment is at most $8/m$, by (4) and
$\int_0^\infty z\min(1,z^{-4})\,dz=1$.
Thus the uniform error is at most $32sD/m+192/m^3$.
After the affine substitution the degree in $w/s$ is at most $4m$.
Section 4 gives $|\mathbb E TP|\le B(12\sqrt6)^{4m}$.
Take $m$ an odd integer of order $h$ with sufficiently small
constant so this is exponentially small. Absorb the cubic inverse
error into $O(sD/h)$ since $sD\ge1$, enlarging constants for
bounded $h$. Conditioning the noise proves (7).

Conversely repeat each triple test $L$ times. For $j$ true triples
the noisy count has mean $ps+(1-2p)Lj$, $s=hL$, and variance
$sp(1-p)$. Decode parity of the nearest mean's index, breaking ties
arbitrarily. Error requires deviation at least $L/4$, so is at most
$16ph/L$ by the second moment. Taking $L=\max(1,\lceil16ph/\eta\rceil)$
gives error at most any fixed $0<\eta<1/2$ with the stated order.
These two noise theorems concern extra correctness requirements.
In particular $p=0$ offers no quadratic conclusion in (7).

## 6. Real weights and the unresolved case

**PROVED.** Here is a second top restriction which does not limit
the number of distinct weights or their real precision. On each
branch selected by $u$ control bits allow the product of $a$ threshold
signs on the $s$ unrestricted middle bits $b_i$. For comparison $j$
let its nonconstant weights be $w_{ji}=v_{ji}\cdot\theta_j$ for
arbitrary real $d_j$-vectors $\theta_j$ and integer vectors $v_{ji}$.
Put $H_j=\max(1,\max_l\sum_i|v_{ji,l}|)$ and $D_j=d_j+1$.
Bounds may be taken uniformly over branches. Exact computation
requires
$$
             h=O\left(u+\sum_{j=1}^a D_j\log(2D_jH_j)\right). \tag{8}
$$
Indeed use the integer row $(1,\sum_i b_i v_{ji})$ and Section 3's
determinant argument with a free cut. The resulting affine form
has correct sign, margin at least one, and cost at most
$\sqrt6 D_j H_j D_j!H_j^{D_j}$. A constant comparison needs
only a constant sign. Multiply, sum with the branch indicators,
and apply Section 1. This proof requires exactness. It also works
multiplying the comparisons into the symmetric sign on each
branch of (5), adding the comparison terms to that bound.

As an example, a real threshold with all
but $u$ weights signed subset sums of $d$ arbitrary reals satisfies
$h=O(u+(d+1)\log(2(d+1)s))$. Branch on the exceptional bits and
absorb their values into the cut. For $d\le\sqrt s$, $u\le\sqrt s$
this forces $\Omega(h^2/\log^2 h)$ gates (if $s\ge h^2$ it
already holds). This permits $s$ distinct weights. For unweighted
majority it gives exponential size. It is a weight restriction for
the stronger conclusions. With completely arbitrary real weights
taking $d=s$ gives just $h=O(s\log(2s))$.

**Unrestricted THR, necessary sensitivity.** For an exact threshold
on $s$ bits normalize the largest absolute nonconstant weight to
one and complement bits with negative weights. Write the affine
score $A$ with positive sign predicting $T=1$. Both target signs
occur, so the cut lies in $[0,s]$. Since $TA=|A|$ even at ties,
$\mathbb E|A|\le (1+\sqrt6)sB$. For a largest-weight bit $b$ the
probability its sign $2b-1$ agrees with $T$ is at least
$(1-\sqrt6 B)/2$ by expanding that sign. Whenever it agrees and
$|A|<1$, flipping just that bit forces the wrong answer. Thus this
one location causes error at least
$1/2-\sqrt6 B/2-(1+\sqrt6)sB$. Exponential size follows if even
this fault must have error at most $1/3$. Without faults the same
statement is a necessary property of any small exact solution.

**EXACT OBSTRUCTION to relying on the linear witness alone.**
On $2t$ Boolean bits consider comparison of two $t$-bit integers,
positive for first at least second. Any affine form of signed
margin one on all inputs has first-number coefficients
$A_i\ge2^i$ for $i=1,\ldots,t$ in order of increasing significance.
Indeed keep the second number $2^{i-1}$ fixed and change the first
from $2^{i-1}-1$ to $2^{i-1}$. This gives
$A_i-\sum_{j<i}A_j\ge2$, proving the assertion by induction.
Twice the difference plus one attains equality. Thus an exponential
loss in a coefficient-by-coefficient linear margin argument can
actually occur on a full cube, even for literal middle bits.
It is not an obstruction to every nonlinear witness.

**OPEN.** Equations (5) and (8) give polynomial-time explicit
superlinear results with unrestricted middle matrices and the stated
top conditions. Parity has a change at every step and allows no gap
gain. A completely free table can also use this case. The high-degree
field tensor has no proved superlinear bound here against unrestricted
quadratic prime-mismatch gates. None of the arguments proves the
requested result for unrestricted real THR, fixed mismatch, or free
SYM after the full middle layer. Nor do the upper bounds on the cubic
give an upper bound on all explicit targets.

**Finite checks.** The probe uses exact integer and rational arithmetic.
It checks all ternary quadratic phases without offsets on a single
triple, the dual on three coordinates, full alternating differences on
up to eight disjoint pairs, and endpoint interpolation by Laurent polynomial
identities. It also checks the field tower through eight bits, all
inputs of a five-block two-bit tensor and a family of quartic phases.
For the polynomial construction it uses odd orders through 25 to
test the kernel identities and a 24-count example with two clusters
of changes and two defects. This is a finite direct margin test at
smaller degree than the sufficient general choice, whose numerical
error constants are checked separately. All nonempty change patterns
on eight steps, small threshold tables, noisy counts and matching
constructions are tested. These are checks of instances, not proofs
by extrapolation.
