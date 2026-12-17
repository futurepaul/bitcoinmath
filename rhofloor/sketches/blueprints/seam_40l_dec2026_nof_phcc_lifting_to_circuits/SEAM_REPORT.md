# Seam 40L · One row statistic, two circuit lower bounds

Stage 1, 17 December 2026. Unsubscripted $\log$ is binary. The two parameters are
$m$ rows and $L$ bits per row. Put $N=mL$ and
\[
 P_j=\bigoplus_{i=1}^L x_{ji},\qquad W=\sum_{j=1}^m P_j\bmod 5,\qquad
 F_A=[W\in A],\qquad A=\{0,1,2\}\subset\mathbb Z_5.
\]
Thus $F_A$ has a linear-wire circuit with parity, three residue tests and OR.
Other nonempty proper $A$ work with the corresponding changes of density.

**Results derived here.**

* When $L=m$, the minimum size $S$ of an **exact**
  $\mathrm{MAJ}\circ\mathrm{SYM}\circ\mathrm{AND}$ for $F_A$ satisfies
  \[
    \log S=(1/2+o(1))\log^2 m=(1/8+o(1))\log^2 N.
  \]
  The same asymptotic holds for a **single** $\mathrm{SYM}\circ\mathrm{AND}$
  at any fixed uniform error strictly between 0 and $2/5$, and for pointwise
  randomized error in this interval. Bottom width is unrestricted. For exact
  single SYM the lower bound holds and the upper exponent we prove is twice as
  large. The matching majority result has an elementary proof independent of
  tensor geometry. For a real threshold directly over conjunctions,
  the same square array requires exponentially many conjunctions.
* For every $L\ge2$, even **one MOD6 output testing zero over arbitrary real
  thresholds** requires $2^{\Omega_\delta(\sqrt m)}$ size at uniform error
  $\le3/10-\delta$. For $d$ intervening AND/OR layers the exponent becomes
  $m^{1/(2d+2)}$. This also allows a conjunction of arbitrarily many such
  zero tests with different inputs and offsets, charged to size. For the
  complement output convention the error cutoff proved here is $1/5$.
  At $L=2$ this is stretched exponential in the total input length.
  The proof uses [Cao–Qi–Wang v1, Theorem 3.1](https://arxiv.org/pdf/2612.21418v1#page=10),
  including in characteristic **two** for a group of order a power of **five**.
  The geometry theorem behind that preprint is an external mathematical input.
* The same method for **binary inner product modulo any fixed prime $q$**
  gives the $\sqrt m$ exponent for one MOD$\,M$ gate over real thresholds
  whenever $\gcd(M,q)=1$. For the zero-test target and zero-test output,
  uniform error below $1/(q\,\omega(M))$ by a constant suffices, where
  $\omega(M)$ counts the different prime divisors. This includes
  $\mathrm{IP}_5$ against $\mathrm{MOD}_6\circ\mathrm{THR}$.
* The direct coded construction gives an explicit width-versus-size tradeoff,
  but also a majority of linearly many parities at fixed player count. Its
  cylinder calculation cannot reach superlogarithmically many players.
  Neither result separates NP from ACC, or gives a lower bound for unrestricted
  $\mathrm{AC}^0[6]$.

The first comparison concerns a leading constant and a specific function.
Quasipolynomial lower bounds for these circuit classes were already known.
The second concerns simultaneous prime characteristics on the **same** input
distribution. I do not claim priority or independent verification of the
underlying spectral existence theorem. All circuit reductions below are proved
here. The two external infrastructure inputs are isolated in loops 1 and 4.
The literature starting points were HISTORY.md, Part 1B, lines 412, 438 and 444.

## 1. Can the December NOF separation directly defeat a majority?

### Audit of the function and the sign of the separation

[Haoyu Wang, Yimeng Wang and Pei Wu, v2 of 14 December](https://arxiv.org/abs/2612.17397v2)
(WWW), Theorem 1.1, Corollaries 1.2–1.3, Definition 3.3 and Theorems 4.1
and 5.1, give **for every fixed integer $k\ge3$** an explicit total family
on $k$ foreheads of $n$ bits **each**. Player $i$ sees every block except $i$.
Local computation is free, messages use a blackboard. The nondeterministic
cost counts a common certificate plus the worst deterministic verification
cost, with existential acceptance on 1 and no accepting certificate on 0.
The randomized cost counts worst communication with free public coins.
The family has $R_k=O_k(1)$, $N_k=\Omega_k(n)$ and hence
$D_k=\Omega_k(n)$. It witnesses $\mathrm{coRP}^{cc}_k\not\subseteq
\mathrm{NP}^{cc}_k$. The easy side accepts every yes instance. It is
important which side is easy.

Here are the parameters from [§§3–5 and Appendix A](https://arxiv.org/pdf/2612.17397v2#page=7).
For a power of four $q$ with $(32k)^2\le q\le(64k)^2$, level $j\ge0$
has $r=(q-\sqrt q)q^{j/2}$ coordinates. Use subspaces $V,W_c\subseteq
\mathbb F_q^r$ of dimensions $u,v$, with $V^{\odot k}\subseteq W_c$,
$u\ge6r/\sqrt q$, $v\le r/4+1$, and minimum distance of $W_c$ at least
$3r/4$. The supplied Garcia–Stichtenoth tower and basis algorithm are the
external coding input. To check the parameters, their genus satisfies
$g\le r/(\sqrt q-1)$, and the pole bounds are $8r/\sqrt q-1,r/4-1$.
The first times $k$ is at most the second, both lie between $2g-1$ and
$r-1$, and Riemann–Roch gives $u=8r/\sqrt q-g$, $v=r/4-g$.
A nonzero evaluation has at most the pole bound many zeros. Successive
lengths have bounded ratio for fixed $k$, so unused bits can be ignored.

Set $\ell=k2^{k+2}$ and $n=(\ell u+v)\log q$. Each player hides basis
coefficients of $\ell$ words $a_h^{(i)}\in V$ and one $c^{(i)}\in W_c$.
Accept precisely when the residual
\[
 b=\sum_{h=1}^{\ell}\bigodot_{i=1}^k a_h^{(i)}-\sum_i c^{(i)}
\]
vanishes. It belongs to $W_c$. On a public uniform coordinate, player 2
sends player 1's $\ell+1$ symbols, and player 1 announces whether the
residual is zero there. Cost $(\ell+1)\log q+1$, false acceptance at most
$1/4$, perfect completeness. The definition of $R_k$ only requires error
$1/3$.

### The product calculation with all losses visible

A cylinder in direction $i$ ignores block $i$. A fixed certificate and
transcript impose one such condition per speaker, so cost $d$ yields a
cover by at most $2^d$ accepting cylinder intersections. Include any
announced output bit in the transcript. For uniform inputs the accepting
mass is $q^{-v}$ by solving uniquely for the last $c$. Fix all $c$'s and
choose $u$ independent columns of a generator of $V$. Restriction to these
columns is a bijection on each word, separately per forehead. Summing the
residual equations over them fixes
$\sum_{j=1}^{\ell u}\prod_i y_{ij}$ to a scalar on each accepting
intersection of cylinders, with the unrestricted $y$ independent uniform
field symbols before imposing membership.

We will use the following Cauchy–Schwarz calculation twice. For a phase
$f$ on independent blocks and complex functions $|h_i(x_{-i})|\le1$,
\[
 |\mathbb E f\prod_i h_i|^{2^{k-1}}\le
 \mathbb E_{x_i^0,x_i^1,\ i<k}
 \left|\mathbb E_{x_k}\prod_{\epsilon\in\{0,1\}^{k-1}}
 \mathcal C^{|\epsilon|} f(x_1^{\epsilon_1},\ldots,x_{k-1}^{\epsilon_{k-1}},x_k)\right|.
 \tag{1}
\]
Here $\mathcal C$ conjugates. At step $i$ average first in $x_i$, pull
out all copies of $h_i$ since none depend on it, and square by
Cauchy–Schwarz in the remaining variables. Expansion duplicates $x_i$
and conjugates the second copy. Repeat for $i<k$. All copies of the last
factor can then be pulled outside the innermost expectation and dropped
by the triangle inequality. This proves (1), including for indicators.

Take a nontrivial additive character of the fixed scalar expression.
Such a character exists by taking a nonzero binary linear coordinate.
The last average vanishes unless at every column one of the first
$k-1$ differences vanishes, by summing a nontrivial character over a field.
The phase is constant on the intersection. Thus its mass is at most
$\lambda^{\ell u/2^{k-1}}$, $\lambda=1-(1-1/q)^{k-1}$.
Averaging the slices and dividing into the total accepting mass gives
\[
 d\ \ge\ \frac{\ell u}{2^{k-1}}\log(1/\lambda)-v\log q
 \ \ge\ (4ku-v)\log q\ \ge\ (r/8-1)\log q .             \tag{2}
\]
Indeed $\lambda\le(k-1)/q\le1/\sqrt q$ and $4ku\ge3r/8$.
This recovers the stated fixed-$k$ lower bound.

**Countertest.** Use a binary field basis. One coordinate check is a
Boolean function of at most $b_0=k(\ell+1)\log q$ linear bits. For its
sign (positive for pass), the Walsh expansion multiplied by $2^{b_0}$
has integer coefficients of magnitude at most $2^{b_0}$, by orthogonality
of the parity characters. Substitute the linear bits, repeat each signed
parity by its coefficient magnitude, and add these lists over coordinates.
Use complemented parities for negative signs and constants for the empty
parity. The total signed score is positive on yes and negative on no by
distance. This is an exact $\mathrm{MAJ}\circ\mathrm{PARITY}$ of at most
$r4^{b_0}$ votes, linear for fixed $k$, and at most $O_k(n^2)$
wires. In particular there is no
superpolynomial majority-of-symmetric lower bound here. The uniform
constant-zero approximation also errs only $q^{-v}$ of the time.
Even more directly the residual bits have binary degree at most $k$
by multilinearity of field product, giving polynomial-size
$\mathrm{AND}\circ\mathrm{MOD}_2\circ\mathrm{AND}_{\le k}$ at fixed $k$.

## 2. Can the number of players grow far enough?

### A uniform repair and an exact obstruction

To remove any uniformity assumption on the tower, use polynomials of
degree $<u$ and $\le k(u-1)$ respectively evaluated at all $q$ points,
where $u\ge2$ and $q$ is the least power of two at least
$\max(4ku,k^2)$. The root bound gives injectivity and the same distance.
Here $v=k(u-1)+1\le ku$. The proof of (2) applies verbatim, giving
\[
 N_k\ge 3ku\log q\ge \frac{3n}{2^{k+2}+1}.
 \tag{3}
\]
These codes are elementary and uniform. For example one may find the
defining irreducible by enumerating binary monic polynomials and testing
trial division in time polynomial in $q$. The price is a growing alphabet
even for fixed $k$. The randomized cost is still only
$(k2^{k+2}+1)\log q+1$.

For a SYM of $s$ Boolean gates each missing at least one forehead, assign
each to a player who can evaluate it. The players simultaneously send
their counts, costing at most $k\lceil\log(s+1)\rceil$ bits. The total
determines the output. If $e$ further gates are arbitrary conjunctions,
each splits into a part on the first block and a part on all other blocks.
Two players can send these $2e$ bits. Hence even with these exceptions
\[
 k\lceil\log(s+1)\rceil+2e\ \ge\ 3n/(2^{k+2}+1)
\]
for the uniform example. In particular every bottom width $<k$ is covered.
For $k\le(1-\epsilon)\log n$ this gives a stretched exponential when
$e=0$ along those lengths. For the original fixed-$k$ family the same
simulation against (2) gives exponential size.

There is an exact obstruction to improving (2) just by changing the
code or tuning $\ell$. Product containment implies $v\ge u$, since on
an information set the $k$-fold powers of the unit restrictions remain
unit restrictions. Also $\lambda\ge1/q$. Positivity of the **first**
right side of (2) therefore requires $\ell>2^{k-1}v/u\ge2^{k-1}$.
Already $n>2^{k-1}$. Other arguments about this tensor could behave
differently.

### Controls on the transfer

The history and models in [Beame–Huynh, pp. 484–486](https://homes.cs.washington.edu/~beame/papers/multiac0j.pdf)
distinguish Yao's quasipolynomial majority simulation from the Beigel–Tarui
single SYM simulation and the Håstad–Goldmann NOF connection.
For size polynomial in total length $N$ at fixed depth and modulus, the
latter normal form has both $\log s$ and bottom width bounded by
$(\log N)^{O(1)}$. To rule it out by the counting protocol one needs a
superpolylogarithmic lower bound with **more players than the width**.
Even $k=\omega(\log N)$ alone does not dominate every such power.
A hard function in NP must also be supplied. For a majority of $T$ such
voters sampling one public uniform voter gives advantage at least
$1/(2T)$ for odd $T$, which can be much smaller than constant.
A bounded-error lower bound alone need not refute that simulation.

[Yang–Zhang v1, Definitions 1.1, 2.3 and §3](https://arxiv.org/pdf/2506.12420)
state that deterministic one-way cost for
$f(z,\sum_{j\le r}\prod_{i\le k}x_{ij})$ is within constant factors
of the cost for Alice holding $z$ and Bob the field argument,
over prime $q$, with $k$ vector foreheads and a **last** forehead $z$.
Players speak once in order and the last outputs. The $r\ge2^{k+1}$
regime in §3 and Theorem 1.4 gives $\Omega(\log q)$ for equality versus
$O(1)$ randomized one-way. Theorem 1.3's printed joint inequality for
$k,r$ is malformed. The proof and applications use the bound on $r$.
Their separate Corollary 3.4 gives the randomized bound
$\Omega(n/2^{k+1})$ for parity of the prime-field representative on
**$k$** foreheads with $k\le\log n-5\log\log n$, $r=2^{k+1}$,
$\log q$ about $n/r$. Neither statement supplies the required regime.
A simultaneous count protocol can be serialized, so the one-way model
itself is compatible with the single-SYM test.

Classical calibrations include the Babai–Nisan–Szegedy
$\Omega(m/4^k)$ bound for binary GIP, [Chattopadhyay–Ada](https://arxiv.org/abs/0801.3624)
on disjointness for few players and [Sherstov, Theorem 1.1](https://web.cs.ucla.edu/~sherstov/pdf/directional.pdf#page=3)
with $\Omega(\sqrt m/(2^k k))$ for unique disjointness. Binary GIP
itself has a parity of $m$ width-$k$ ANDs. For $k\ge\log m$,
[Podolskii–Sherstov, Theorem 1.1](https://arxiv.org/pdf/1711.10661#page=3)
give randomized simultaneous $O(\log m)$ for both GIP and disjointness.
[Ada–Chattopadhyay–Fawzi–Nguyen](https://eccc.weizmann.ac.il/report/2011/155/)
give cheap simultaneous protocols for symmetric functions of identical
column gadgets past $1+\log m$ players. The next loop uses fewer players
and pays explicitly for eliminating large conjunctions.

## 3. Can a different phase buy the optimal size for a natural ACC function?

Use the same product-of-columns calculation as in (1), but keep the
**phase** of a statistic with five dense residue classes. This avoids
the sparse accepting-set loss and lets a signed voter contribute on
both colors. This is a replacement of the hard function. No reduction
from the WWW communication lower bound to $F_A$ is asserted.

Size here counts AND occurrences and voter inputs with multiplicity.
Equivalently the lower bounds work with $S$ bounding the number of
distinct bottom gates, the maximum SYM fan-in and the MAJ fan-in
simultaneously. Thus they allow sharing. They apply to simple DAG gate
count without parallel wires and to wire or formula size. Arbitrary
literal signs and constants are free. Uncharged parallel copies into
SYM would encode a whole input by powers of two.

### Phase estimate after restriction

Leave exactly $k$ distinct inputs live per row and label them bijectively
by $k$ players, one live bit per player in every row. All other bits are
fixed arbitrarily. The residual row parity is an XOR with an arbitrary
fixed offset. Write $\omega=\exp(2\pi i/5)$. For $1\le a\le4$, (1)
on $\omega^{a W}$ gives, for any product of bounded cylinder functions,
\[
 \left|\mathbb E\omega^{aW}\prod_i h_i\right|
 \le \rho_{m,k}:=(1-2^{-k-2})^{m/2^{k-1}}
 \le 2^{-m/(2\cdot4^k)}.                              \tag{4}
\]
Indeed a row contributes 1 if some duplicated bit agrees. Otherwise
the alternating sum of the $2^{k-1}$ parities is $\pm 2^{k-2}$,
with opposite signs for the two final bits. Its character average has
absolute value at most $(1+\sqrt5)/4<7/8$ since $5\nmid a2^{k-2}$.
The exceptional event has probability $2^{1-k}$. The row factors are
independent, including after taking the absolute value. This proves
(4) for $k\ge2$ using $1-x\le2^{-x}$.

For any SYM voter $g$ with at most $S$ remaining gates each missing a
player, write it as a sign function of the sum of player counts.
Extend its table by signs to a cyclic group of size $S+1$. Each Fourier
character of the sum factors over players. Orthogonality gives sum of
squared normalized Fourier coefficients 1, hence absolute sum at most
$\sqrt{S+1}$. Thus (4) bounds $|\mathbb E\omega^{aW}g|$ by
$\sqrt{S+1}\rho_{m,k}$. This argument charges for one table regardless
of how many players are used.

Let $f=2F_A-1$, $\beta=(2|A|-5)/5=1/5$, $h=f-\beta$.
The four nonconstant Fourier coefficients on $\mathbb Z_5$ have absolute
sum at most 2 by the same calculation. For an exact odd majority of $T$
sign voters on such a restriction, $h\sum_i g_i\ge1-|\beta|$ pointwise.
An even tie convention costs at most one constant vote. Consequently
\[
  4/5\le 2T\sqrt{S+1}\rho_{m,k}.                        \tag{5}
\]
For a single voter of uniform error $\eta$ on the restriction,
$\mathbb E hg\ge 1-2\eta-|\beta|$, since $fg$ is a sign of correctness.
This gives $4/5-2\eta\le 2\sqrt{S+1}\rho_{m,k}$. In particular the
uniform error threshold for this argument is $2/5$.

### Eliminating unrestricted ANDs

Choose uniform live $k$-subsets independently by row and assign the
remaining bits independently and fairly. In a conjunction remove repeated
literals and discard contradictions. For a conjunction on $w$ distinct
bits the probability of surviving with at least $k$ live literals is at most
\[
 \binom wk (k/L)^k ((1+k/L)/2)^{w-k}\le 4(4k/L)^k
 \quad (k\le L/2).                                    \tag{6}
\]
For a specified $k$-set required live, its inclusion probability is at most
$(k/L)^k$ by sampling without replacement. Conditioned on inclusion, every
other specified subset of size $b$ has inclusion probability at most
$(k/L)^b$. For the $w-k$ other literals the chance of avoiding a fixed
false literal is the expectation of the product of
$(1+\mathbf1_{\rm live})/2$. Expand with positive coefficients to obtain
the stated bound. Finally bound the displayed binomial times
$(3/4)^{w-k}$ by the sum over $w\ge k$, equal to $4^{k+1}$.
A union bound loses at most $4S(4k/L)^k$ over the whole circuit.

If this quantity is below one we can apply (5) on a good restriction.
For approximate single SYM the expected restricted error equals the
original error, because filling the live bits fairly restores independent
uniform bits. If the failure probability is $o(1)$ some good restriction
has error at most the original error divided by $1-o(1)$. A randomized
circuit of bounded size and pointwise error first fixes its coins by
averaging. These steps do not pass average error through a top majority.

### Matching exponents and the reverse construction

More generally assume $H=\log(L/\log m)\to\infty$ and
$\log H=o(\log m)$. Then in all three matching models in the opening,
\[
                 \log S=(1/2+o(1))(\log m)H.           \tag{7}
\]
For the lower bound fix $\epsilon>0$ and suppose
$\log S\le(1/2-\epsilon)(\log m)H$. Take
$k=\lfloor(\log m)/2-\log((H+1)\log m)\rfloor$.
Then $k=(1/2-o(1))\log m$, $\log(L/(4k))=H+O(1)$ and
$m/4^k\ge((H+1)\log m)^2$. Thus the failure probability in (6)
summed over the circuit tends to zero, and (5) or its single-voter
version is impossible. For instance when $L=m$, $k$ is about
$(\log N)/4$, still $\Theta(\log N)$.

For the upper bound, the key is to preserve the residue while keeping the
integer sum centered **on every fixed input**. Choose pairwise independent
$B_j$ uniform in $\mathbb F_5$ and put $c_j=1-5[B_j=0]$.
Then $c_j\equiv1\bmod 5$, $\mathbb E c_j=0$ and
$\mathbb E c_j^2=4$. For any fixed input $Z=\sum c_j P_j$ has
variance at most $4m$. For desired constant error $0<\eta<2/5$ take
$M=2^b$ the least power of two at least $4\sqrt{m/\eta}$.
The centered representative modulo $M$ recovers $Z$ except with
probability at most $16m/M^2\le\eta$ by Chebyshev. So its residue
modulo five gives the correct decision with this probability of error.

There is a single symmetric gate realizing this estimator. Over the
integers,
\[
 P_j=\frac{1-\prod_i(1-2x_{ji})}{2}
     =\sum_{\varnothing\ne I\subseteq[L]}(-2)^{|I|-1}
                     \prod_{i\in I} x_{ji}.
\]
Modulo $M$ discard degrees above $b$. Multiply coefficients by $c_j$
and replace by nonnegative residues, using that many copies of each AND.
The symmetric lookup takes the centered count and tests $A$. Width is
at most $b$ and there are at most $mM\sum_{i\le b}\binom Li$ inputs.
Averaging gives the deterministic uniform-error upper bound.

For exact majority, take $s=\lceil\log_5 m\rceil$, assign distinct
$v_j\in\mathbb F_5^s$, and use $B_j=a\cdot v_j+b'$ for every seed
$(a,b')\in\mathbb F_5^{s+1}$. Two distinct augmented vectors
$(v_j,1)$ are independent, so the required pairwise law holds. There
are at most $25m$ voters and a strict majority is correct on every input.
Since $\sum_{i\le b}\binom Li\le(eL/b)^b$ (weight the terms by
$(b/L)^i$ and use $(1+b/L)^L\le e^b$), the total log size, even
counting wires, is at most
$b\log(eL/b)+O_\eta(\log m)=(1/2+o(1))\log m\,H$.
This proves (7). For exact single SYM use every $c_j=1$ and $M>m$
with unsigned representatives, giving the factor-two upper bound.
For $L=m$ the exponent in input length follows by $\log N=2\log m$.

**Scope.** This sharpens the description for a specific read-once row
statistic and fixes the leading constant within these models. The general
$n^{\Omega(\log n)}$ scale for majority of symmetric gates on ANDs
is classical (Razborov–Wigderson and Beame–Huynh above). Our upper
bound is also a concrete obstruction to lifting this proof to ACC.
The small margin argument (5) makes no claim about real top weights
over SYM gates.

### Control with a real threshold directly over conjunctions

For the same $F_A$ one can also prove a separate elementary exponential
lower bound with unrestricted literal signs, conjunction widths and
real weights in $\mathrm{THR}\circ\mathrm{AND}$. It uses a standard
sign-degree argument, independent of communication. Let $d$ be the
number of sign changes of $2[j\bmod5\in A]-1$ for $j=0,\ldots,m$,
so $d=2m/5+O(1)$. For $m\ge3$ and $s$ conjunctions,
\[
  1-m(2/3)^L \ \le\ s\binom md (2/3)^{dL}.
\]
In particular for $L=m$, $\log s\ge
((2/5)\log(3/2)-o(1))N$.

Perturb the bias to avoid ties on the finite cube. Leave each variable
live with probability $1/3$ and otherwise fix it to a fair bit, all
independently. Except with probability at most $m(2/3)^L$ every row has
a live bit. On such a restriction average the real score conditional on
the $m$ row parities, using uniform live inputs. Its strict sign is
preserved for every parity vector. A surviving conjunction has constant
conditional expectation in any row where it omits a live bit, because
that bit masks the parity. In a fully covered row the conditional
expectation is an affine function of the row parity bit. Independence
between rows makes the term a polynomial of degree at most the number
of fully covered rows. If all terms had degree below $d$, averaging
again over parity vectors of weight $j$ would give a univariate
polynomial of degree below $d$ with $d$ sign changes. Indeed a multilinear
monomial of degree $i$ averages to $\binom ji/\binom mi$. The intermediate
value theorem excludes this. Thus a surviving term must cover all live
bits in some $d$ rows.

For a fixed term and fixed such rows, each bit in them either occurs in
the term and must avoid being fixed false, or is absent and must be fixed.
Both probabilities are $2/3$. A union bound gives the formula.
This check concerns a simpler bottom layer than arbitrary thresholds or
symmetric gates. It gives no improvement to the general exponential
scale already obtainable for parity.

## 4. What exactly is rigid, and which circuit gates survive?

### The second December source

[Yang Cao, Haoran Qi and Hanzhi Wang, 14 December v1](https://arxiv.org/abs/2612.21418v1)
(CQW) use $D=2^n$ and $H_n(x,y)=(-1)^{x\cdot y}$. Rigidity $R_M(t)$
is the fewest **individual entries** to change, to arbitrary field
elements, to attain rank at most $\lfloor t\rfloor$. Their Theorems
1.1–1.3 and Corollary 1.4 say the following over any field of
characteristic different from two.

* For $n\ge100$, $R_{H_n}(2^{\sqrt n})>D^2/512$.
* For fixed $0<\alpha<1$, $R_{H_n}(D^\alpha)\ge
  D^{1+\sqrt{1-\alpha^2}-O(1/\sqrt n)}$.
  At any fixed fraction $0<\alpha<1/2$, the lower bound at $\alpha D$
  is $D2^{\Omega_\alpha(\sqrt n)}$, whereas rank $D/2$ costs at most
  $2D$ changes for $n\ge2$, at most $D$ for even $n$.
* In two-party communication, $\mathrm{IP}_2\in
  \mathrm{PSPACE}^{cc}\setminus\mathrm{PH}^{cc}$.
  Their Theorem 1.5 over $\mathbb F_3$ also characterizes the log rank
  at error $\varepsilon\le\varepsilon_0<1/2$ up to constants by
  $\min(n,\sqrt{n\log(1/\varepsilon)})$. We only use the lower bound
  at $1/512$ and its character-table generalization.

### Check of the geometric reduction used below

The exact external input is [CQW Theorem 2.1, pp. 8–9](https://arxiv.org/pdf/2612.21418v1#page=8),
which restates [The logarithmic exponent of finite Fourier transforms, §2](https://github.com/openai/math/blob/main/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/build/geometry.tex)
using the [companion geometry paper](https://github.com/openai/math/tree/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026).
For the four-site tensor $\sum M_{ij}e_i\otimes e_j\otimes e_i\otimes e_j$
let $P_M(l,w)$ be its rectangle price. For a $D$ by $D$ matrix set
$t=\log D$. The needed facts are subadditivity in the pair of dimensions,
axis prices $P_M(0,w)=w\log\operatorname{rank}M$ and
$P_M(l,0)=l\log|\operatorname{supp}M|$, and
$P_M(l,w)\le t(l+\sqrt{l^2+w^2})$ with equality for a full abelian
character table $K$. At fixed positive perimeter,
$P_{B+E}\le\max(P_B,P_E)+l+w$ by subadditivity of $2^{P/(l+w)}$.
Work over an algebraic closure, which preserves nonzero minors and
supports. The characteristic must not divide the group order and the
working field must contain primitive roots for its exponent. In this
setting the table has full rank since the sum of a nontrivial character
is zero (translate by an element where it differs from one), whereas
the trivial character sums to $D\ne0$. Pairing rows with the inverse
characters thus gives $D I$.

Here is the numerical argument of [CQW §3](https://arxiv.org/pdf/2612.21418v1#page=10)
so the threshold used in the circuit proof can be checked independently.
Write $K=B+E$ with $\operatorname{rank}B\le D^p$,
$|\operatorname{supp}E|\le D^{1+q'}$, $0\le p,q'\le1$,
$p^2+(q')^2<1$. Neither summand vanishes by full support and full rank.
Let
\[
 U=(\sqrt{1-p^2},p),\quad V=(q',\sqrt{1-(q')^2}),\qquad
 Z=(l,w)=(U+V)/\|U+V\|.
\]
The slope of $Z$ lies between those of $U$ and $V$. For $B$ split
$(l,w)$ into $(l,lp/U_1)$ and the remaining horizontal width. For $E$
split off $(wq'/V_2,w)$ and the remaining height. Using the universal
price on the first pieces and the respective axes on the rest gives
upper bounds $t(l+Z\cdot U)$ and $t(l+Z\cdot V)$. Both dot products
equal $\|U+V\|/2$. Comparison with $t(l+1)$ gives
\[
 t\|U-V\|^2/8\le t(1-\|U+V\|/2)\le l+w.                 \tag{8}
\]
The left inequality follows by squaring and the parallelogram identity.
In particular $q'\ge\sqrt{1-p^2}-\sqrt{8\sqrt2/t}$, also true outside
the unit disk. This verifies the polynomial rank exponent above.

For $t\ge100$, set $x=1/\sqrt t$, $p=x$, $q'=1-9x^2$.
Then $p^2+(q')^2-1=x^2(81x^2-17)<0$.
Distances of $U,V$ from $(1,0)$ are respectively at most
$(101/100)x$ and exactly $\sqrt{18}x$. Indeed
$2/(1+\sqrt{1-x^2})\le200/199<(101/100)^2$.
Since $424/100<\sqrt{18}<425/100$, the left side of (8)
exceeds $(323/100)^2/8>13/10$. But $U_1+V_1>19/10$ and
$l+w\le1+w/l<1+ (1+425/100)/19<128/100$, impossible.
Thus every eligible $K$ satisfies
\[
                  R_K(2^{\sqrt t})>D^2/512.             \tag{9}
\]
For Walsh this requires characteristic other than two. In characteristic
two its signs coincide, giving rank one. As a finite control, over
$\mathbb F_3$ the order-four Walsh matrix reaches rank two by adding
1 at zero-based positions $(0,0),(1,2),(2,1)$. The probe rules out
all edits of size at most two. Subtracting $2I$ works as well but
costs four edits, so the half-rank upper construction need not minimize
the edit count.

### Communication implication and the failed circuit implication

In $\mathbb F_3$ the 0/1 IP matrix $B$ gives $H=J+B$, where $J$
is all ones. On a depth-$d$ AND/OR formula with $s$ nodes over rectangle
indicators replace OR on $z$ by
$1-\prod_{j=1}^{h}(1-(a_j\cdot z)^2)$ with independent uniform
$a_j$ and $h=9+\lceil\log_3 s\rceil$. Error is zero at zero and
$3^{-h}$ elsewhere. Complement to implement AND. A union bound on
the true gate inputs followed by averaging leaves fewer than $D^2/512$
bad entries for some coins. Degree at most $(2h)^d$ gives at most
$(s+1)^{(2h)^d}$ products of rectangle indicators after expanding
complements, each of rank at most one. The PH communication model
has constant depth and quasipolynomial size, so even adding $J$ falls
below (9) eventually. A balanced XOR formula over the rectangles $x_i y_i$
has logarithmic depth and polynomial expanded size, furnishing the
PSPACE communication upper bound in this model.

The Boolean IP bit already has **one** parity over $n$ two-input ANDs.
That gate even has a MOD6 implementation by tripling each input and
choosing the appropriate output polarity. A foreign unlimited parity
cannot be charged as a low-degree $\mathbb F_3$ rectangle polynomial.
The repair below changes the group and embeds its characters in the
same Boolean function used in loop 3.

## 5. Can one Boolean distribution carry rigidity in both characteristics?

A hard submatrix by itself could be negligible under the uniform
distribution. The following local random embedding avoids that loss.
Partition a two-bit row into Alice's $x_j$ and Bob's $y_j$. Now
$W=|x\oplus y|\bmod5$. All probabilities on a Boolean matrix below
use independent uniform bits and, for random matrices, independent coins.

**Lemma (residue bias).** Let $C$ be a random 0/1 matrix on these two
$m$-bit strings, with rank at most $R\ge1$ in every realization over
a field of characteristic different from 5. Put
$\mu_z=\Pr[C=1,W=z]$. Then
\[
 \max_z\mu_z-\min_z\mu_z
       =O\left(\frac{\log(2mR)}{\sqrt m}\right).
 \tag{10}
\]
In fact for the good experiment below, if the largest joint mass is $a$
and its spread is $\Delta>0$, we get
$\Delta\sqrt m=O(a\log(2R/\Delta))$. The loss from conditioning is
$O(1/m)$ in additive probability. Thus a low-rank test sees all five
residues almost equally often. There is no requirement that its own
acceptance rate be near one half.

### A 40-row experiment

Let $h=\lfloor m/40\rfloor$, $r=\lfloor h/8\rfloor$. In each of $h$
blocks independently use an active block with probability $1/4$.
On an active block encode one pair $a_i,b_i\in\mathbb F_5$. Choose a
uniform offset $c\in\mathbb F_5$. Use five segments of four bits each
indexed by $u=0,\ldots,4$, plus twenty padding bits.

* Alice sets all four bits of segment $a_i$ to 1 and everything else to 0.
* Bob puts $t_u=(ub_i+c)\bmod5$ ones at the beginning of segment $u$
  and $20-\sum t_u$ ones in the padding.

The distance is $24-2t_{a_i}$, congruent to $24-2c-2a_i b_i$
modulo five. Apply a common uniform permutation and a common independent
uniform XOR mask to both strings. Conditional on distance, the result is
uniform on ordered pairs at that distance, since the difference support
is uniform and the first string is uniform independently of it.
For each fixed input the active distance is uniform on
$D_0=\{16,18,20,22,24\}$.

An inactive block draws distance $e$ with probability
\[
 \frac{\binom{40}{e}2^{-40}-[e\in D_0]/20}{3/4}
\]
and then a uniform pair at distance $e$. This is a law since
$20\binom{40}{16}>2^{40}$ and the subtracted mass is $1/4$.
The unconditional mixture is exactly a pair of independent uniform
40-bit strings. Use independent uniform pairs on leftover coordinates.

Assign the $r$ field pairs in order to the first $r$ active blocks,
and zeros to any further active blocks. If too few are active, encode
only the available prefix. Conditional on the active pattern, the
distribution of Boolean pairs for **any fixed field input** depends only
on that pattern, by the uniform offset. This both proves unconditional
uniformity and allows conditioning on the good event $G$ of enough active
blocks. The binomial count has mean $h/4$ and variance $3h/16$, hence
$\Pr[\neg G]\le12/h$ by Chebyshev. Conditional on $G$,
\[
        W=s-2\langle a,b\rangle\bmod5,                 \tag{11}
\]
where $s$ is known solely from the public randomness. Each fixed seed
gives a row map and a column map, so pulling back any sample of $C$
does not increase rank. The embedded joint masses
$\nu_z=\Pr[C=1,W=z\mid G]$ are independent of the field input and
differ from $\mu_z$ by at most $\Pr[\neg G]$. Conditional uniformity
of the Boolean inputs is neither assumed nor needed.

### Decoding an additive shift at low rank

Denote $a_*=\max\nu_z$, $\Delta=a_*-\min\nu_z$. Suppose $\Delta>0$.
For true dot product $v$, a trial returns a bit and a public $s$,
and the five probabilities of the events $[C=1,s=u]$ form the vector
$(\nu_{u-2v})_u$. Any two such vectors have sup distance at least
$\Delta/4$. Indeed every nonzero translation cycles through all five
indices. In at most four steps one travels from a maximum to a minimum,
so one adjacent difference has this magnitude.

Take $T=\lceil 2^{20}a_*/\Delta^2\rceil$ independent good trials. For
each of the five counts, variance is at most $Ta_*$. With probability
at least $1-5\cdot144/2^{20}>1-1/512$, every count differs from its
mean by less than $T\Delta/12$, by Chebyshev and the union bound.
Nearest vector in sup norm then recovers $v$. All five counts on this
event belong to the same integer interval from
$T\min\nu_z-T\Delta/12$ to $Ta_*+T\Delta/12$, rounded outwards
and clipped to $[0,T]$. Its length in steps is $D=O(T\Delta)$.

For completeness, on any $D+1$ consecutive nonnegative counts
$b,b+1,\ldots,b+D$, the functions $\binom{x}{j}$, $0\le j\le D$,
form an invertible table in every characteristic. At $b=0$ it is unit
triangular, and translating by $b$ right-multiplies by a unit triangular
matrix by Vandermonde's identity. Use the integer binomial coefficients
before reducing. On a sum of bits each is the elementary symmetric
polynomial of degree $j$. Tensoring five such tables realizes the
decoder output $\zeta^v$ on the box by a polynomial of total degree
at most $5D$, where $\zeta$ is a primitive fifth root in the algebraic
closure. The polynomial's values outside the box are immaterial. No division
by a factorial in the field is used.

For fixed seeds the five input lists consist of the sampled matrices
times the constants $[s=u]$. A degree-$b$ polynomial on $t$ matrices of
rank at most $R$ has rank at most $(1+tR)^b$ by expanding products of
rank-one sums, allowing a constant factor in each slot. Entrywise
products of rank-one matrices have rank at most one. Hence some fixed
seeds give an approximation to the character table of $\mathbb F_5^r$
with error below $1/512$ and rank at most $(1+5TR)^{5D}$.
Its order is $5^r$, and its field satisfies precisely (9).
For all sufficiently large $m$, $r\log5\ge100$ and
\[
   \sqrt{r\log5}<5D\log(1+5TR)
       =O\left((a_*/\Delta)\log(2R/\Delta)\right).
\]
Here $T\Delta=O(a_*/\Delta)$ and $T=O(1/\Delta^2)$.
If $\Delta<1/m$ the additive claim is immediate. Otherwise insert
$\Delta\ge1/m$ into the logarithm and undo the conditioning to get
(10), enlarging the constant for small lengths. Applying the same
argument to the constant-one matrix shows $\Pr[W=z]=1/5+
O(\log(2m)/\sqrt m)$ without a separate mixing assumption.

**Control.** In characteristic five the count is already the polynomial
$\sum_j(x_j+y_j-2x_jy_j)$ of rank at most $m+2$. The residue-zero bit
has rank at most $1+(m+2)^4$ by Fermat's identity. Thus (10) would be
false with that characteristic included. A binary Walsh table likewise
cannot substitute for the order-$5^r$ table in this proof.

### Extension to binary inner product and other local statistics

In fact let $q$ be any fixed prime. For a function
$\psi:\{0,1\}^2\to\mathbb F_q$ write
$\psi(x,y)=c_0+c_1 x+c_2 y+\gamma xy$, determined uniquely by the
four values. If $\gamma\ne0$, (10) holds for
$W_\psi=\sum_{j=1}^m\psi(x_j,y_j)$ modulo $q$, with a constant depending
on $q$ and with the sole restriction that the rank characteristic
differs from $q$. This includes ordinary binary inner product with
$\psi=xy$. If $\gamma=0$ the residue is a sum of local values and a
single residue test has rank at most $q$ by grouping rows, so the
interaction hypothesis is essential.

Here is a construction that preserves **all four joint bit frequencies**
within each active type, removing the need for an XOR mask. Write
$u=q(q-1)$, $b=\lfloor(q-1)/2\rfloor$. Use $4u$ positions with both
weights equal to $2u$ and intersection size $u-b+t$, where
$t=(a_i b_i+c)\bmod q$ and $c$ is uniform. In the first $u$ positions
use $q$ segments of length $q-1$ as before, with Alice filling only
segment $a_i$ and Bob filling the first $(j b_i+c)\bmod q$ bits of
segment $j$. Let $s_B$ be Bob's weight there. Outside these segments
Alice fills a fixed $2u-(q-1)$ positions. Bob fills $u-b$ of those
and $u+b-s_B$ of the remaining $u+q-1$ positions. Both counts fit since
$0\le s_B\le u$. All choices use only local inputs and shared coins.
The sum on the block is a known offset plus $\gamma a_i b_i$.

A common random permutation gives the uniform law on ordered pairs of
that type, since the counts of $00,01,10,11$ are fixed. The type with
intersection $j$ has uniform mass
$w_j=2^{-8u}\binom{4u}{2u}\binom{2u}{j}^2$. Choose a fixed
$0<\theta<1$ with $\theta/q\le\min_{0\le t<q} w_{u-b+t}$.
Use the active experiment with probability $\theta$ and otherwise
draw the residual law obtained by subtracting $\theta/q$ on each
of these $q$ types from the uniform law and renormalizing by $1-\theta$.
The mixture is exactly uniform. With $h=\lfloor m/(4u)\rfloor$ blocks
take $r=\lfloor\theta h/2\rfloor$. The same variance bound loses at
most $4(1-\theta)/(\theta h)$ by conditioning. In particular for
$q=5$ one may take $4u=80$ and $\theta=1/256$.

On good trials $W_\psi=s+\gamma v$. Any two translated observation
vectors differ by at least $\Delta/(q-1)$ in one component, since
a nonzero shift generates $\mathbb Z_q$. In the preceding decoder
take $T=\lceil 2^{16}q^3 a_*/\Delta^2\rceil$ and tolerate
$T\Delta/(3q)$ error per count. The union probability is at most
$9/2^{16}<1/512$. Interpolate the $q$ counts in a common interval
of length $O_q(T\Delta)$ as before, outputting a primitive $q$th
root raised to $v$. Equation (9) applies with $t=r\log q$, proving
(10) in this generality. This construction also works for Hamming
distance in odd characteristic of the **statistic** ($\gamma=-2$).
The earlier 40-row version has a better sampling rate.

## 6. Can mixed moduli be separated without putting the circuit in one field?

### The class and its rank budget

First take $L=2$. Let $S$ bound total gates and fan-in, including
multiplicities or using weights reduced modulo the gate modulus. Put
$B=\log(2+m+S)$. For each of a fixed set of primes $p\ne5$, consider
an OR of arbitrarily many failed congruences modulo a fixed power
$p^a$, each on integer linear combinations of outputs of at most $d$
layers of AND/OR gates over arbitrary real linear threshold gates.
An offset is allowed, as are complements. Charge all these tests and
gates to $S$. The same $d$ internal layers within each $p$ branch
can also use MOD gates of bounded powers of $p$. The $p$ branch admits,
for any fixed $\epsilon>0$, a random Boolean matrix over $\mathbb F_p$
of pointwise error $\le\epsilon$ and
\[
                    \log(2R)=O_{p,a,d,\epsilon}(B^{d+1}). \tag{12}
\]

Here is the full construction, allowing sharing.

1. Each real threshold is a comparison $[u(x)\ge v(y)]$. Jointly sort
   its at most $2^{m+1}$ local values, giving equal values the same
   $(m+1)$-bit code. Strict less-than is a disjoint sum over first
   unequal bits, with local tests for 0 and 1 there and equality of
   the preceding prefixes. Hash both prefixes by the same random map
   into $\lceil(m+1)/\tau\rceil$ buckets. The bucket equality matrix
   is the sum of that many rectangles. Equality never fails on equal
   labels and false matches have probability at most $\tau/(m+1)$.
   Thus summing and complementing costs rank
   $1+(m+1)\lceil(m+1)/\tau\rceil$ and error at most $\tau$ per
   threshold. Raise to power $p-1$ to ensure Boolean outputs even
   on errors. This also allows arbitrary real **local** scores. A
   symmetric gate of literals with bounded occurrence count has
   exact rank at most its fan-in plus one, by Alice's partial count.
2. For an internal OR use $1-\prod_{j=1}^t(1-(u_j\cdot z)^{p-1})$
   with uniform independent vectors and $t=\lceil\log_p(1/\tau)\rceil$.
   Its pointwise error is at most $\tau$ on true Boolean inputs.
   AND uses complements. If incoming rank is at most $R_0$ the new
   rank is at most $(1+S R_0)^{(p-1)t}$. A congruence modulo $p^a$
   is exact in degree at most $p^a-1$. Reduce the weights and offset
   modulo $p^a$ and repeat wires or constant ones. For their integer
   sum $v=\sum v_i p^i$, the coefficient of $X^{p^i}$ in
   $(1+X)^v=\prod_j(1+X^{p^j})^{v_j}$ over $\mathbb F_p$ is $v_i$.
   Use elementary symmetric polynomials as above and multiply the $a$
   digit tests $1-(v_i-c_i)^{p-1}$. Degree is
   $(p-1)\sum_{i<a}p^i=p^a-1$. Arbitrary fixed residue subsets use a
   disjoint sum. These gates cost only a constant multiplier on log rank.
3. Take $\tau=\epsilon/(2S+2)$ below the final OR. On any input the
   first error occurs at a gate failing on its true inputs, so the
   total probability is at most $S\tau$ regardless of sharing.
   Each internal level multiplies the $O(B)$ initial log-rank budget
   by $O(B)$. The final congruences are exact given their inputs.
   For the single OR **after grouping all failures of the same prime**
   spend $\epsilon/2$, so its degree is constant. This proves (12).

### Error accounting across fields

For a Boolean branch $C_i$ write $\alpha_i=\Pr[C_i=1]$. Applying (10)
to (12) and allowing error $\epsilon$ shows, for each residue $z$,
\[
 |\Pr[C_i=1,W=z]-\alpha_i/5|
     \le 2\epsilon+O_{d,p,a,\epsilon}(B^{d+1}/\sqrt m).
 \tag{13}
\]
There is no product of matrices in different fields. For $r_0$ fixed
branches let $U=\bigvee_i C_i$, let the desired union label be
$Y=[W\in D']$, and put $\pi=|D'|/5$, $T_0=\sum_i\alpha_i$.
Up to additive $O_{r_0}(\epsilon)+O_{d,p,a,r_0,\epsilon}
(B^{d+1}/\sqrt m)$, true positives are at most
$\pi\min(1,T_0)$ by the union bound and the mass of $Y$.
False positives are at least $(1-\pi)\max_i\alpha_i\ge
(1-\pi)T_0/r_0$ by taking just one branch. Error is therefore at least
\[
 \pi\max(0,1-T_0)+(1-\pi)T_0/r_0
 \ \ge\ \min\{\pi,(1-\pi)/r_0\}                         \tag{14}
\]
up to the same additive losses. The last minimization is linear on
each side of 1. The numerical cutoff is best possible from these
marginals alone. With a uniform residue, one can either use all-zero
tests or on positives choose one uniformly random test to fire and
on negatives fire all together with probability $1/r_0$. Each test
then has constant conditional mean. This example only addresses the
probability inequality.

For a conjunction of MOD6 zero tests, its complement is the union of
all failures modulo 2 and modulo 3 by the Chinese remainder theorem.
Thus $r_0=2$, $D'=A^c$, $\pi=2/5$ and (14) is $3/10$.
An OR of MOD6 **nonzero** tests instead has $D'=A$, $\pi=3/5$
and cutoff $1/5$. At error below the relevant cutoff by fixed
$\delta>0$, choose $\epsilon$ sufficiently small depending on $\delta$.
Then (13)–(14) force $B^{d+1}=\Omega_\delta(\sqrt m)$, proving
the claimed size bound. Randomized circuits with that uniform average
error have a fixed seed at least as good. For $L>2$ fix the other
$L-2$ bits per row by averaging and absorb their parity by complementing
Alice's corresponding bit. The resulting two-string distribution is
uniform, and real thresholds are closed under these substitutions.
Thus there is no hidden $\log L$ cost in this lower bound.

The identical proof with the extension of (10) works for $W_\psi$
modulo $q$ and any fixed output modulus $M>1$ coprime to $q$.
Replace $1/5$ in the uniform residue law by $1/q$, use $r_0=\omega(M)$
prime branches and $\pi=|D'|/q$. In particular for the zero-test
target $[\sum x_j y_j=0\bmod q]$ and MOD$\,M$ testing zero, the union
models the complementary label with $\pi=1-1/q$. The cutoff is
$\min(1-1/q,1/(qr_0))=1/(qr_0)$. Thus below this error by a fixed
gap the same $2^{\Omega(m^{1/(2d+2)})}$ lower bound holds, including
for a conjunction of such tests. For the original $q=5$ example
with **one** prime branch and
$\pi=3/5$, (14) gives the $2/5$ cutoff. In particular
$\mathrm{AC}^0[p]\circ\mathrm{THR}$ with $d$ AND/OR levels plus a
constant-degree modular output has the indicated bound for $p\ne5$.
An AND/OR output can use constant error at the last step, saving one
factor $B$ if counted in $d$. This does not cover an arbitrary accepting
subset of $\mathbb Z_6$.

### Attack with another mixed layer

One can permit a layer of MOD6 gates of fan-in at most $b$ between
the thresholds and the $d$ AND/OR levels, even though it is foreign to
both prime branches. In characteristic $p=2$ or $3$, for any Boolean
input vector $z$ and integer coefficients reduced to $w_i\in[0,5]$,
replace $w_i$ independently by $w_i-6$ with probability $w_i/6$ and
$w_i$ otherwise. Include the offset as a constant input. These variables
are centered and preserve the residue modulo 6. The resulting sum has
absolute value less than $K=O(\sqrt{(b+1)\log(2/\tau)})$ except
with probability $\tau$. Indeed a centered summand of range at most 6
has natural log moment generating function at most $36t^2/8$ at $t$, since
its second derivative is a tilted variance at most $36/4$ and value
and derivative vanish at zero. Multiply the bounds, apply Markov
to both tails and optimize $t$ to obtain
$2\exp(-2K^2/(36(b+1)))$. Compute the sum modulo the smallest $p^j>2K$,
using the digit construction for any desired centered residue lookup.
This gives a Boolean probabilistic polynomial of degree
$O_p(\sqrt{(b+1)B})$. Negative sampled weights reduce modulo $p^j$.

With this extra layer (12) becomes
$O(\sqrt{b+1}\,B^{d+3/2})$. Consequently at the same error gap
\[
                       (b+1) B^{2d+3}=\Omega_\delta(m).
 \tag{15}
\]
For example, at $L=2$ and polynomial size, one lower MOD6 layer must
have maximum fan-in $\Omega(m/\log^{2d+3} m)$ in this architecture.
The argument gives no contradiction at linear fan-in. The opposite
polarity, an unrestricted OR of **successful** CRT intersections,
also need not split as the union in (14). Even two unbiased bits can
have equal marginals but coincide on one label and be opposite on
the other. Ignoring their dependence would invalidate such a transfer.

### Prior-work and small-circuit checks

* [Williams, 13 December, Theorems 4 and 8, §§6, 9–10](https://people.csail.mit.edu/rrw/ai-findings/fourier-matrix-rigidity.pdf)
  already gives stretched-exponential bounds for binary IP with
  $\mathrm{AC}^0[p]$ above thresholds for odd $p$, and a CRT argument
  for an **odd** modulus over AND/OR and strong bottom gates. It also
  treats limited foreign gates. The window interpolation in loop 5
  uses the idea of his Lemma 3.1. The added step here is the same
  uniform **binary Hamming distance** law in every characteristic
  except five, using five translated count coordinates, and its
  extension to the joint bit frequencies for binary IP. This allows
  concurrent 2 and 3, the grouped zero tests and the asymmetric error
  calculation. A hard block for one prime and a disjoint hard block
  for another would not suffice.
* [Tomar v5, Theorems M and D](https://arxiv.org/pdf/2612.00720v5#page=2)
  gives truly exponential bounds for composite tops coprime to the
  target with bounded integer linear-form gates, and geometric
  exponential bounds in prime-top models with real thresholds.
  We gain no improvement to those exponential estimates. Our bound
  on the same binary IP target in the coprime composite case allows
  arbitrary real bottom weights and constant uniform error at the cost
  of a smaller exponent. At $q=5$, $A=\{0\}$ it gives cutoff $1/10$
  for the MOD6 zero convention for both IP and Hamming distance.
* Already for $L=2$ the target is an easy **unrestricted single SYM**
  on $O(m)$ small conjunctions encoding XOR. This explains the dependence
  on $L$ in (7). A MOD5 branch is easy by summing row parities.
  The target has linear-size bounded fan-in circuits by tracking
  the current residue in five states and updating it once per row.
  No superlinear general-circuit lower bound follows.
* The symmetric-circuit theorem needs no conjecture or new preprint
  assumption. The mixed-modulus theorem is a deduction from the
  **stated** geometric theorems behind CQW, with no hardness assumption.
  As in [Williams's manuscript note](https://people.csail.mit.edu/rrw/ai-findings.html),
  recent preprint inputs warrant scrutiny. The numerical checks do
  not certify existence of a spectral assignment.

## Reproduction

Run the following from this directory on a host with CPU 6 available.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -W error -B probe_seam40l.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -O -W error -B probe_seam40l.py)
~~~

The probe uses explicit exceptions in both modes. It tests finite
identities and small examples, including the conditioning and joint
residue laws, the price inequality constants and the failure of the
wrong characteristic. The two runs gave identical output. In particular
the 125-voter example had maximum error $1/25$ over all 512 row parity
vectors, and the joint-type test covered every two-bit Boolean truth
table at primes 2, 3, 5, 7 and 11. The asymptotic results rest on
the proofs above.
