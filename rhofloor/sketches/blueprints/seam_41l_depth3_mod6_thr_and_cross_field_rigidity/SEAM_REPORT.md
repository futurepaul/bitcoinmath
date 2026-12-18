# Seam 41L · A third layer below real thresholds

Stage 1, 17 December 2026. Logarithms are binary. The proofs below use
a recent matrix rigidity theorem as the external input. Loop 5 also
derives the needed polynomial threshold sensitivity bound. All circuit
transfers are proved here. No priority claim is intended.

## Results and the change of target

On $N=2mL$ independent fair bits in $m$ pairs of length-$L$ blocks put
\[
 X_i=\bigoplus_{j=1}^L x_{ij},\quad Y_i=\bigoplus_{j=1}^L y_{ij},\quad
 W=\sum_{i=1}^m X_iY_i\bmod 5,\qquad F_A=[W\in A].
\]
This is an explicit linear-wire function in $\mathrm{ACC}^0$ by using
parities, ANDs and a constant number of MOD5 tests. The same lower bounds
hold replacing $X_iY_i$ by $X_i\oplus Y_i$. In particular the latter choice
is exactly the row statistic of Seam 40L on rows of length $2L$.

There are $H\ge1$ middle gates, each a threshold of an arbitrary affine
**real** score on its Boolean inputs, with equality accepted. The output
tests whether an integer affine combination of the $H$ bits is zero modulo
six. Coefficients there can be reduced modulo six. Allow signed literals,
constants, arbitrary sharing and arbitrary real thresholds including
negative weights. Count each distinct input to a threshold once after
combining repeated wires. Write $f_j$ for that number, $f=\max_j f_j$,
and $T=\sum_j f_j$ for the number of wires into thresholds. Raw inputs
can be treated as unary gates. There is no charge or bound on bit precision.
Output conventions beyond a zero test are in Loop 2.

Use $A=\{0,1,2\}$ and uniform error at most $3/10-\delta$, or $A=\{0\}$
and error at most $1/10-\delta$, for any fixed positive gap. This includes
exact computation. Randomized circuits with the same resource bounds and
this average error, in particular this pointwise error, are covered by
fixing a seed. Implicit constants can depend on the gap and on fixed
model parameters, including the degree of a polynomial size cap. In
the following statements $m$ is sufficiently large.

1. **Unbounded AND width.** For $\mathrm{MOD}_6\circ\mathrm{THR}\circ
   \mathrm{AND}$, $L\ge64$, either
   \[
       H\ge 2^{c_\delta\sqrt m}\qquad\text{or}\qquad
       f\ge c'_\delta L^2\sqrt m.                              \tag{1}
   \]
   In particular one may take $L=m$, allow $cL^{5/2}$ inputs at every
   threshold for sufficiently small $c$, and retain the square-root
   exponent in $m$. For any $0<\eta<1$, choosing $m$ of order $N^{2\eta/3}$
   with sufficiently small leading constant forces $H\ge 2^{\Omega_\delta
   (N^{\eta/3})}$ even at $f\le N^{2-\eta}$. No bound on the number of
   different conjunctions across thresholds is needed.
2. **Unrestricted middle fan-in, wire count.** Below the exponential
   alternative in (1), at least
   \[
       \Omega_\delta\left(\frac{\sqrt L}{\log(2+T)}\right)
   \]
   different thresholds each need $\Omega_\delta(L^2\sqrt m)$ inputs.
   For fixed width the denominator can be replaced by a constant.
   Choosing $m=\Theta_\delta(\log^2 N)$ gives
   \[
       T=\Omega_\delta(N^{5/2}/\log^5 N)
       \quad\text{and}\quad
       \#\text{total gates}=\Omega_\delta(N^2/\log^3 N).
                                                                  \tag{2}
   \]
   For fixed AND width the wire denominator improves to $\log^4 N$.
   Below the $H$ cutoff even the distinct bottom gates alone satisfy
   the gate bound. Equation (2) allows unbounded fan-in at all layers.
   It is polynomial. It does not give a superpolynomial unrestricted
   gate bound.
3. **Full-width MOD6 at the bottom.** Already at $L=1$ on binary
   $\mathrm{IP}_5$, allow every bottom gate an arbitrary accepting
   subset of an integer affine form modulo six on *all* inputs. Then
   \[
      \sqrt{1+f}\,\log(2+f)\log(2+f+H)=\Omega_\delta(\sqrt m).
                                                                  \tag{3}
   \]
   Thus polynomial size (fixed exponent) requires $f=\Omega_\delta(m/\log^4 m)$,
   and $f\le m^{1-\eta}$ forces $H\ge 2^{\Omega_\delta
   (m^{\eta/2}/\log m)}$. The bound works also for any fixed bottom
   modulus, including 2 and 3, and arbitrary-width ANDs. The same proof
   gives a pointwise probabilistic degree bound
   $O_p(\sqrt{b+1}\log((f+2)/\epsilon))$ over $\mathbb F_p$ for a real
   threshold on $f$ bits promised to have at most $b$ ones.
4. **Combined restriction and hashing.** Loop 4 gives a tradeoff
   strengthening (1) for smaller $H$, and allows arbitrary mixtures
   of ANDs and modular gates. For example, with $L=m$ and polynomial
   $H$, AND fan-in *into a threshold* must reach
   $\Omega_\delta(m^3/\log^4 m)$ in the all-AND model. For MOD6 gates
   of width $k$ one gets (1) with $k^2 f$ in place of $f$, even with
   a small bank of extra dense linear forms local to each threshold.
   Several count conventions and an explicit failure of the unrestricted
   extension are detailed below.

## Loop 1 · Attack the old target before trying a restriction

Let $L=1$ and $z=\sum x_i y_i$ over the integers. Compute all products
by width-two ANDs. Put $h_j=[z\ge j]$ for $1\le j\le m$ and
$a_j=[j\bmod5\in A]$. The integer score
\[
          a_0+\sum_{j=1}^m(a_j-a_{j-1})h_j=a_z
\]
telescopes. Subtract one and test zero modulo six. This costs $m$
bottom gates, $m$ thresholds and $m^2$ middle wires, with unit weights
in every threshold. A MOD3 or MOD6 test of $x_i+y_i-2$ implements each
AND. With MOD2 one can instead sum $x_i+y_i-(x_i\oplus y_i)=2x_i y_i$
and double each comparison level. The distance variant uses the XOR
directly, or two disjoint signed ANDs for it. Both output polarities
are available by changing the final affine score.

Thus even an **exact** superpolynomial lift on unchanged binary IP is
false. The very same examples prevent eliminating all crossings by
selecting a smaller diagonal submatrix. Even the full set of quadratic
monomials on the raw bits is polynomial size. A restriction keeping $m$
bits on each side leaves a complete bipartite crossing graph for that
set, requiring $m$ vertices to cover by the diagonal matching.

There is a quantitative failure for a *single* middle gate. Call an
error-$\tau$ rank-$R$ representation a distribution on matrices of rank
at most $R$ with probability of disagreement at most $\tau$ at each entry.
The gate $[\sum_{i=1}^{2m} x_i y_i\ge m]$ has no such representation
with $R\le(2^{\sqrt m}-1)/m$ and $\tau\le1/(512m)$ over either prime
field, for $m\ge100$. Fix the last $m$ pairs to have $m-j$ products
equal to one to realize $h_j$. Replace $a_j$ above by $\zeta^j$ for a
primitive fifth root in the algebraic closure. The resulting randomized
matrix has rank at most $1+mR$ and expected error at most $1/512$.
Some sample contradicts [Cao–Qi–Wang v1, p. 12, “Other matrices”](https://arxiv.org/pdf/2612.21418v1#page=12)
for $\left(\begin{smallmatrix}1&1\\1&\zeta\end{smallmatrix}\right)^{\otimes m}$.
All entries of the factor are nonzero and its determinant is $\zeta-1$.
This use of their general-factor extension also uses
[Tomar v5, Theorem 4.2](https://arxiv.org/pdf/2612.00720v5).
The **positive** results only need character tables.

**Repair.** Give each of the $2m$ inputs its own length-$L$ parity.
Choose independently one live coordinate per block, fixing every other
coordinate by fair coins. The two live strings are Alice's and Bob's
inputs. Every parity is its live bit XOR a fixed bit. Relabel live bits
by those signs. Thus the target is exactly the original binary problem
for every restriction, and the average of the restricted uniform errors
is the original error. The challenge becomes simultaneous control of
interactions *within each threshold*, with different covers allowed for
different thresholds.

## Loop 2 · Recover both characteristics and audit the top gate

We give the fixed-gap version of the 40L argument so that the error
budget and the distribution used after restriction are explicit.

### The external rigidity input and the common law

Use [Cao–Qi–Wang v1, Theorem 3.1 (5), p. 10](https://arxiv.org/pdf/2612.21418v1#page=10)
at parameter $a=1$. For $D=5^r$ and $\log D\ge100$, the matrix
$K(u,v)=\zeta^{u\cdot v}$ on $\mathbb F_5^r$ differs from every matrix
of rank at most $2^{\sqrt{\log D}}$ in more than $D^2/512$ entries.
Use $\overline{\mathbb F}_p$ for $p=2,3$ independently. The group order
is invertible and fifth roots exist in these fields. Extending the
field preserves rank by minors. This theorem relies on recent spectral
geometry results, whose existence proof we have not independently
verified. The numerical checks in this directory do not verify them.

On two fair independent $m$-bit strings let $W=\sum_i\psi(x_i,y_i)$
modulo five where $\psi=xy$ or $x\oplus y$. Write
$\psi=c_1x+c_2y+\gamma xy$, with $\gamma=1$ or $-2$ respectively.
For each constant $\lambda>0$, there is $c_\lambda>0$ such that any
random Boolean matrix $C$ of sample rank $\le 2^{c_\lambda\sqrt m}$
in either field satisfies, for large $m$ and each $z$,
\[
    \left|\Pr[C=1,W=z]-\Pr[C=1]/5\right|<\lambda .               \tag{4}
\]
The probability includes the sample coins. In particular $C=1$
gives near uniformity of $W$.

To prove (4), split the coordinates into $h=\lfloor m/80\rfloor$
blocks, with independent fair pairs on leftovers. Activate each block
independently with probability $\theta=1/256$. For field inputs $u,v$
assign the first $r=\lfloor\theta h/2\rfloor$ active blocks their field
pairs in order, truncating if necessary, with zero pairs for surplus
blocks. On an active block for $a,b\in\mathbb F_5$ draw a public uniform
$c\in\mathbb F_5$. In the first twenty positions use five groups of four.
Alice fills group $a$ only. Bob fills the first $(jb+c)\bmod 5$ positions
in group $j$. Let $s_B$ be Bob's weight there. Outside those groups Alice
fills a fixed 36 of the remaining 60 positions. Bob fills a fixed 18 of
those 36 and $22-s_B$ of the other 24. Both weights are 40, and the
intersection is $18+((ab+c)\bmod 5)$. Apply a common uniform permutation
of all 80 positions. For fixed $a,b$, the intersection is uniform on
$18,\ldots,22$, and conditional on this statistic the pair is uniform
among pairs of this type, by transitivity on the four joint bit counts.

The mass of such a type $j$ under independent fair strings is
$2^{-160}\binom{80}{40}\binom{40}j^2\ge\theta/5$, by direct integer
comparison at the endpoints and monotonicity to the middle. Use for
inactive blocks this fair law less mass $\theta/5$ uniformly from each
of the five types, normalized by $1-\theta$. This gives precisely the
independent fair law before conditioning for **each fixed field input**.
Even given the activity pattern the distribution is input independent.
On the event $G$ that at least $r$ blocks activate, of failure probability
at most $4(1-\theta)/(\theta h)$ by variance, we have
$W=s+\gamma u\cdot v$, where $s$ depends only on coins. Each fixed seed
maps rows and columns separately, so pulled-back matrices do not increase
in rank.

Write $\nu_z=\Pr[C=1,W=z\mid G]$. Conditioning changes each joint mass by
$o(1)$. Failure of (4) implies $\max\nu_z-\min\nu_z\ge\lambda/2$ for
large $m$. On a trial conditional on $G$, the expectations of the five
bits $C[s=j]$ form the vector $(\nu_{j-\gamma u\cdot v})_j$. Two distinct
shifts have sup distance at least $\lambda/8$ since a nonzero shift cycles
through all five positions and a path from maximum to minimum takes at
most four steps. Use $M=\lceil 2^{22}/\lambda^2\rceil$ independent trials.
By variance at most $1/(4M)$ and a union bound, all five averages have
error below $\lambda/32$ except with probability
$\le 5\cdot32^2/(4M\lambda^2)<1/512$. A nearest vector therefore decodes
$u\cdot v$.

For fixed coins output $\zeta^{u\cdot v}$ according to this decoder. Its
table on $M$ bits (the offsets are constants) is the sum of the products
of literals for the $2^M$ patterns times their decoded values. Products
here and below are entrywise. Sums add rank upper bounds and products
multiply them by expanding rank-one terms. The decoder has rank at most
$2^M(1+2^{c_\lambda\sqrt m})^M$. Since $r=\Theta(m)$, a sufficiently small
$c_\lambda$ contradicts rigidity after fixing coins by averaging. This
proves (4). A deterministic bit with a pointwise error-$\epsilon$
representation by such Boolean matrices satisfies (4) with additive loss
at most $2\epsilon$.

### The marginal test and its precise limitation

Suppose the count entering the top gate is $Z$. In each prime field
assume a low-rank representation as above of each predicate of
$Z\bmod p$. On conditioning on $F_A=1$ or $0$, the two laws of
$Z\bmod p$ differ by arbitrarily little in total variation, by summing
(4), since $\alpha=|A|/5$ and $1-\alpha$ are bounded away from zero.
Also $\Pr[F_A=1]$ differs arbitrarily little from $\alpha$.
All required tolerances can be made smaller than any fixed fraction of
$\delta$ by choosing $\lambda,\epsilon$ and then the rank constant.
We may thus reason with identical marginals and exact density $\alpha$,
up to an arbitrarily small additive loss. Formally, in the negative
conditional law couple each coordinate separately to its positive
marginal by retaining their common mass and redistributing the excess.
The probability of any change is bounded by the sum of the two total
variations, regardless of dependence.

For a rectangular accepting set in $\mathbb Z_2\times\mathbb Z_3$ let
$u,v$ be the conditional acceptance rates on positives and negatives.
The two relevant marginal probabilities are each at least $u$, so
$v\ge\max(0,2u-1)$. Thus
\[
 \alpha(1-u)+(1-\alpha)v\ge\min(\alpha/2,1-\alpha).             \tag{5}
\]
The minimum follows at $u=1/2$ or 1. This includes a singleton, in
particular the MOD6 zero test. Complementing the accepting table replaces
$\alpha$ by $1-\alpha$ in the bound. This is the origin of the two stated
cutoffs. For instance two fair events can coincide on positives and be
disjoint on negatives, so the $\alpha/2$ term is sharp from marginals.

More generally, any fixed MOD6 accepting set whose two rows are nested
by inclusion gives a cutoff of at least $\min(\alpha,1-\alpha)/2$.
The always-accept columns contribute the same on both labels. On the
columns accepting only the larger row, the acceptance contribution lies
in $[\max(0,M+r_0-1),\min(M,r_0)]$, with $M$ their total mass and
$r_0$ the mass of that row. The interval has length at most $1/2$,
so $u-v\le1/2$. Of the 64 tables, $2\cdot3^3-2^3=46$ are nested.
Every other table contains a checkerboard. The uniform laws on its
opposite diagonals have identical marginals and can give perfect
classification. This is a barrier to the marginal inference alone.
No independence between the two fields, and no field product of their
matrices, has been used.

## Loop 3 · A real threshold with genuine crossing terms

On a rectangle of the input space, call a bottom bit local if it is a
function of only Alice's or only Bob's input. An AND of literals has
rank at most one. Any Boolean table on the residue of a single affine
form modulo six has rank at most six **over either field** by grouping
rows by Alice's contribution. This last fact by itself says little
about the rank of the sign of a weighted sum, as Loop 1 shows.

### No crossings

For a comparison $[U(x)\ge V(y)]$ jointly sort its at most $2^{m+1}$
real values, assigning equal values equal $(m+1)$-bit codes. Strict
less-than is a disjoint sum over first differing bits, with local tests
for a zero and a one and a prefix equality. Hash each prefix by a shared
uniform random function into $\lceil(m+1)/\tau\rceil$ buckets. Equality
of buckets is a sum of that many rectangles. A union bound on false
matches gives pointwise error at most $\tau$. Subtract from one and
raise to the power $p-1$ to keep even erroneous outputs Boolean. The
rank is at most
\[
       (1+(m+1)\lceil(m+1)/\tau\rceil)^{p-1}.                  \tag{6}
\]
This is the [Alman–Williams, Appendix D, Lemmas D.1–D.3](https://arxiv.org/pdf/1611.05558)
comparison argument. Its cost is independent of the number or nature
of local bits and of the weights.

### A bounded number of crossings

Suppose instead that among at most $f$ input bits there are at most $b$
exceptional bits of rank at most six, and the rest are local. For $b\ge1$
we claim pointwise error $\tau\le1/3$ with Boolean samples of rank $R$
where
\[
       \log(2R)=O\big(\sqrt{b+1}\log(b+2)\log((f+2)/\tau)\big)
                 \quad(p=2,3).                                \tag{7}
\]
We use a circle-valued hash for equality and pay for error reduction
only once in the degree. The argument has three steps.

**Disjoint equalities.** A real threshold on $f$ bits has an integer
score of $O((f+1)\log(f+2))$ bits per coefficient. Indeed, perturb off
ties on the finite cube, rescale to margin one and impose all the signed
margin inequalities. The signed augmented input vectors span
$\mathbb R^{f+1}$. If the tight rows do not span, move along a direction
annihilating them, choosing the sign to hit some new constraint, until
the first hit. That row increases the tight rank. Solve the final square
system by determinants and clear the common denominator with positive
sign. The determinants are bounded by $(f+1)!$ by expansion.

Include the bias as one more input always one. Write $d=f+1$,
$S_j=\sum_i\lfloor w_i/2^j\rfloor z_i$, and take $J=O(d\log(2d))$
with $2^J>\max_i|w_i|$. Then $S_J\le0$ and
$S_{j-1}=2S_j+r_j$ with $0\le r_j\le d$, even for negative weights.
The event $S_0\ge0$ is a disjoint union of the equalities $S_0=a$,
$0\le a\le d$, and pairs
\[
         S_j=a,\quad S_{j-1}=c,\qquad
         1\le j\le J,\quad 0\le a\le d,\quad d<c\le3d .
\]
Indeed if $S_0>d$ there is a unique transition into $>d$ when descending
from $J$, since this property persists. Its predecessor must be positive.
Conversely every such transition suffices. There are only
$(f+2)^{O(1)}$ tests. This is a version of the disjoint equality
decomposition of [Hansen–Podolskii, Theorem 7](https://cs.au.dk/~arnsfelt/Papers/exactcircuits.pdf)
and the scale argument in [Srinivasan, §3.3](https://drops.dagstuhl.de/storage/00lipics/lipics-vol024-fsttcs2013/LIPIcs.FSTTCS.2013.201/LIPIcs.FSTTCS.2013.201.pdf).

**Hash one equality.** Group its difference into integers
$D=A(x)+B(y)+\sum_{i\le b} w_i z_i(x,y)$, absorbing the offset into $A$.
Choose an integer $P>128\max(1,\max|D|)$ and sample $\xi$ uniformly
from $\{0,1/P,\ldots,(P-1)/P\}$. For nonzero $D$, the fractional part
of $\xi D$ is uniform on a grid of size $P/\gcd(P,|D|)>128$ by counting
the fibers. Put $K=\lceil4\sqrt{b+2}\rceil$ and let $Q=p^a$ be the
smallest power at least $128K$. Independently round $Q\xi A(x)$,
$Q\xi B(y)$ and each $Q\xi w_i$ to adjacent integers with the correct
means. Use a random table of roundings for each local side. On each
input the rounded sum $C$ differs from $Q\xi D$ by more than $K$ with
probability at most $(b+2)/(4K^2)\le1/64$, conditionally on $\xi$,
by variance. Accept when $C\bmod Q$ has distance at most $K$ to zero
on the circle. At zero this is correct on the good rounding event.
Otherwise acceptance there requires $\xi D$ within $2K/Q$ of an integer.
The grid gives probability at most $4K/Q+1/128$, so the total error is
less than $1/16$.

To implement the residue table in $\mathbb F_p$, first reduce integer
coefficients modulo $Q$. For the two local rounded values use one-hot
lists of $Q$ indicators on each side, each of rank at most one. Represent
nonnegative integer weights by repeated bits. For an integer sum $v$ of
these bits, the coefficient of $X^{p^i}$ in $(1+X)^v$ equals digit $v_i$
in base $p$ by $(1+X)^v=\prod_j(1+X^{p^j})^{v_j}$ over $\mathbb F_p$.
It is an elementary symmetric polynomial of degree $p^i$. Multiply
$1-(v_i-c_i)^{p-1}$ for $0\le i<a$ to test a residue $c$, then sum
over accepted residues. The degree is at most $Q-1$, including repeated
variables. Thus for fixed coins a trial has rank at most
$(1+2Q+6b)^{Q-1}$ by expanding products of rank-one sums.

**Amplify and assemble.** Majority of an odd $s$ independent trials
has error at most $2^s(1/16)^{s/2}=2^{-s}$. Use its exact Boolean table
on the trial bits as in Loop 2, at a multiplicative rank cost bounded
by $2^s(1+R_{\rm trial})^s$. Take $s=O(\log((f+2)/\tau))$ so a union
bound over all the equalities costs at most $\tau$. Multiply the two
tests in each pair and sum the disjoint answer terms. Raise to $p-1$
to restore Boolean values under errors. This proves (7), including the
polynomial factor for all the summands. If the original threshold
is promised at most $b$ ones, use the same construction directly with
all $f$ coefficients rounded and only the bias local. At most $b+1$
errors contribute. The resulting degree bound is
$O_p(\sqrt{b+1}\log((f+2)/\tau))$ for any fixed prime $p$. The promise
is used only for the rounding variance, so the distribution works at
every promised point.

For (3), constants alone fail by (4), so take $f\ge1$. Apply (7)
with $b=f$ and $\tau=\epsilon/(H+1)$. Compute a
predicate of the output count modulo $p$ exactly by a polynomial
of degree at most $p-1$ on the simulated bits, using the same residue
tests. The log rank costs $O(\log(2+H)+\log(2R))$. Individual gate
errors need no independence for the union bound. Applying Loop 2 gives
(3), since $\epsilon$ is fixed depending only on the gap. For a different
fixed bottom modulus replace six by that modulus in the rank cost.
The construction never evaluates the real sum by reducing its weights
modulo two or three.

## Loop 4 · Remove interactions without a width loss

Here is a precise sufficient condition ruling out small circuits. In
addition to arbitrary ANDs allow MOD6 bottom gates as follows. At each
threshold choose its own bank of at most $r$ affine forms modulo six
on all raw inputs. Each MOD6 input to that threshold may test any subset
of residues of a linear combination of its bank **plus** an affine form
on a specified set of $k_i$ raw variables. A single shared input may
have different descriptions at different thresholds. Count
\[
     a_j=\#\{\text{AND inputs of gate }j\},\qquad
     q_j=\sum_{i\text{ modular at }j}\binom{k_i}{2}.
\]
In this loop $a_j$ is a count of gates, independent of the sequence in
Loop 1. Let $t\ge1$ and $b\ge0$ be integers, $L\ge64$. Assume throughout
the circuit
\[
       \max(a_j,q_j)\le L^2\max(t,b)/4096 .                     \tag{8}
\]
For $b=0$ the modular inputs may even be arbitrary Boolean tables of
the bank and their specified $k_i$ raw variables. Define
\[
    E_b=\begin{cases}
       0& b=0,\\
       \sqrt{b+1}\log(b+2)\log(2+f+H)&b\ge1 .
    \end{cases}
\]
Then at the stated error gap
\[
       \log(2+m+H)+t+r+E_b=\Omega_\delta(\sqrt m).              \tag{9}
\]
When $0<b<t$ we can use the stronger $b=0$ version for standard gates.
In particular (9) has no $\log f$ cost at $b=0$.

### Counting witnesses for wide conjunctions

Delete contradictions and repeated literals. Call a conjunction surviving
if no fixed literal is false. We seek a set of at most $2t$ live bits
such that at most $b$ surviving terms contain two or more live variables
outside it. This is stronger than requiring the other terms to be local
once the set is fixed. For a specified family of terms of joint support
size $w$, the probability that all survive with at least $2t$ distinct
live variables in their union is at most
\[
       \binom w{2t}L^{-2t}
       \left(\frac{1+1/L}{2}\right)^{w-2t}
       \le 4(4/L)^{2t}.                                       \tag{10}
\]
The bound is zero on the left for $w<2t$. A prescribed set of $2t$ bits
is live with probability at most $L^{-2t}$, zero if two are in the same
block. Given this event any further specified $s$ bits are live with
probability at most $L^{-s}$. At each other coordinate choose just one
required literal, even if the union contains both signs. The probability
it is not fixed false, conditional on live locations, is
$(1+\mathbf1_{\rm live})/2$. Expand the product before averaging.
For the last bound sum $\binom{2t+h}{2t}(3/4)^h$ over $h\ge0$, obtaining
$4^{2t+1}$ by differentiating the geometric series.

If a cover fails, start with the empty set and repeatedly select a
surviving term with at least two fresh live variables, adding **all**
its live variables. Stop on first reaching at least $2t$. Until then
there is a choice, and stopping takes at most $t$ steps. For $b=0$,
an unordered witness of at most $t$ terms therefore exists. There are
at most $\sum_{j'=0}^t\binom{a_j}{j'}\le\binom{a_j+t}{t}
\le [3(1+a_j/t)]^t$ choices, by padding with dummy elements and the
factorial bound $t!\ge(t/e)^t$ from integrating $\ln x$. Thus (10)
bounds failure by $4[48(L^{-2}+1/4096)]^t\le4\cdot32^{-t}$.
Charging pairs separately inside a wide term would have lost the width
squared. Equation (10) charges the full union only once.

For $b\ge t$, choose uniformly among eligible terms at each step.
If a cover fails then for the given restriction the process stops
with probability one, and each particular path of length $j'\le t$
has probability at most $(b+1)^{-j'}$. Average the indicator of failure
times the total stopping probability over restrictions, bounding each
path by (10). This gives at most
\[
       4(4/L)^{2t}\sum_{j'=1}^t(a_j/(b+1))^{j'}
          \le 4t\,256^{-t}
\]
by $L^2/4096\ge1$ and (8). No independence between surviving terms is
assumed. In both counts the cover returned on success is allowed to
depend on the gate and the restriction.

### Modular inputs and the rank ledger

For modular inputs the fixed literals do not kill the gate. Instead
form a list of all $q_j$ pairs inside the exceptional supports, with
multiplicities. If there is no cover by $2t$ live bits leaving at most
$b$ inputs with two fresh live coordinates, we can successively choose
$t$ disjoint live pairs. For $b=0$ union-bound their unordered choices
by $\binom{q_j}{t}L^{-2t}\le(3/4096)^t$. For $b\ge t$ there are at
least $b+1$ choices at each step on failure. Counting ordered lists
with the same multiplicity weighting gives at most
$(q_j/((b+1)L^2))^t\le4096^{-t}$. This argument needs neither
independence nor coefficient bounds. It does require the pair budget.

In proving (9) increase $t$ if needed to
$\max(t,\lceil\log(100(H+1)/\delta)\rceil)$. This only relaxes (8),
and its cost is absorbed in (9). Use $b=0$ if now $b<t$. The sum of
the two failure estimates over all gates is below $\delta/8$. Some
good restriction has uniform error at most the original error divided
by $1-\delta/8$, keeping a fixed gap. Alternatively average after
replacing the output arbitrarily on failed restrictions.

For a single threshold partition the matrix by the values of both
covers (at most $4t$ live bits total), and the two local partial residues
of every bank form. This gives at most $2^{4t}6^{2r}$ disjoint rectangles.
On each such rectangle every remaining ordinary input is local except
at most $2b$ crossing bits of rank at most six. A covered AND may become
constant. A covered modular gate knows its bank and has at most one
unfixed exceptional variable. Use (6) or (7) separately on each
rectangle with error $\epsilon/(H+1)$, extend by zero outside, and sum.
A fixed entry uses exactly one piece, so there is **no** union error
over pieces. Gates need no common partition. The count predicates of
Loop 2 now have log rank at most a constant times the left side of (9)
and pointwise error at most $\epsilon$. That loop proves (9).

Take $r=b=0$, $t=\lfloor c\sqrt m\rfloor$ with $c$ sufficiently small
in (9) to get (1). For width $k$ modular inputs $q_j\le k^2 f$ gives
the stated consequence, including $r\le c\sqrt m$ with small enough
$c$. For polynomial $H$, $L=m$ and all ANDs, suppose
$f<c_1 m^3/\log^4 m$. Take $t=\lceil C\log m\rceil$ and
$b=\lceil4096 f/L^2\rceil$ (zero allowed). Now
$E_b=O(\sqrt{c_1m}+\log^2 m)$, with a constant depending on the fixed
polynomial exponent. Choosing $c_1$ small gives the contradiction.
Similarly for $H\le 2^{m^\beta}$, $0<\beta<1/4$, one obtains
$f=\Omega_\delta(L^2 m^{1-2\beta}/\log^2 m)$ at $L=m$. In (1), the
$N$-variable scaling follows from $L^2\sqrt m=N^2/(4m^{3/2})$.
Block lengths may be rounded down from a prescribed input budget and
unused bits ignored. Fixing them by averaging cannot increase resources.

## Loop 5 · Challenge the fan-in condition with a few very large gates

The old restriction can leave dense interactions at a high-fan-in gate.
Instead of trying to cover them, freeze the whole gate at one value on
each restriction and charge the average error. This loop concerns ordinary
AND inputs first.

### Sensitivity estimate

For completeness here is a two-filtration derivation of the estimate
from [Average sensitivity of polynomial threshold functions, Theorem 1,
§§2–5](https://github.com/openai/math/blob/main/preprints/Average-Sensitivity-of-Polynomial-Threshold-Functions-September-25-2026/main.pdf).
Let $P$ have degree $d$ on $u$ signs. Perturb the constant positively
to remove zeros while preserving the tie convention. Write $D=2^u$,
$F=\operatorname{diag}(\operatorname{sgn}P)$ and let $J$ multiply by
full parity. Using the counting inner product, take the two flags
\[
 V^\pm_k=|P|^{\pm1/2}\{\text{polynomials of degree at most }k\}.
\]
Use $V^\pm_{-1}=0$. Give each orthogonal increment $k$ eigenvalue
$k-u/2$ in operators $M_\pm$. Its dimension is $\binom uk$ by
orthogonality of distinct squarefree monomials (flip a differing sign).
Indeed $(V^+_k)^\perp=J V^-_{u-k-1}$ by degree and dimension, so
$M_-=-JM_+J$. Put $M=M_+$ and use squared Frobenius norm throughout.

In the matrix of $F$ between the two graded bases, sample an entry
proportionally to its squared magnitude. The probability of source grade
$r$ and destination grade $s$ is the squared norm of that block from
the plus to the minus basis divided by $D$. Orthogonality gives both
marginals $\operatorname{Bin}(u,1/2)$. Since
$F |P|^{1/2}=|P|^{-1/2}P$ pointwise, $s-r\le d$. For
$g(x)=(x-u/2)|x-u/2|/2$, integration of $|x-u/2|$ gives for $a<b$
\[
 (b-a)^2/4\le g(b)-g(a)\le (b-a)(|a-u/2|+|b-u/2|)/2
\]
by centering the interval for the minimum and using the chord for the
maximum. Equal marginals imply
\[
 D^{-1}\|M_-F-FM\|_F^2=\mathbb E(s-r)^2
 \le8\mathbb E(g(s)-g(r))_+
 \le 4d\sqrt u
\]
by Cauchy–Schwarz on the two absolute deviations.

For a coordinate multiplier $X_i$, the blocks in the plus basis vanish
outside the three central diagonals by degree and symmetry. With $U$
acting by $\mathrm i^k$ on grade $k$, we have
$\mathrm i[M,X_i]=(UX_iU^*-U^*X_iU)/2$ by checking the three diagonals.
Its operator norm is at most one. Thus $|M_{xy}|\le1/2$ off the
diagonal by choosing a differing bit, and
\[
 \sum_{xy}\operatorname{dist}(x,y)|M_{xy}|^2
 =\tfrac14\sum_i\|[M,X_i]\|_F^2\le uD/4=\|M\|_F^2
\]
where the last identity is the binomial variance. Consequently squared
mass beyond edges is at most diagonal mass $A_0$. The total deficit
$\sum_{\text{ordered edges}}(1/4-|M_{xy}|^2)$ is at most $2A_0$.
In the point basis $M_-F-FM$ doubles magnitudes on the diagonal
and on edges where the sign changes, by $M_-=-JMJ$. If $B_0$ is
the squared $M$ mass of those ordered edges, their number is at most
$4(B_0+2A_0)\le2\|M_-F-FM\|_F^2$. Dividing by $D$ proves that the sum
of the uniform coordinate flip probabilities is at most $8d\sqrt u$.
The degree bound survives translating between signs and bits and
reducing powers on the cube.

### Freezing on a common restriction

Suppose $g$ is any such threshold of degree at most $d$ on the $2mL$
raw bits. For a restriction $\rho$ as in Loop 1 let $g_\rho^*$ be a
most frequent value of $g$ on the live cube. Then
\[
       \mathbb E_\rho\Pr[g\ne g_\rho^*\mid\rho]\le 8d/\sqrt L.    \tag{11}
\]
Indeed the minority mass is at most the probability of disagreement
on two independent live completions, since $\min(a,1-a)\le2a(1-a)$.
Permute the $L$ coordinates of each block independently to form $L$
columns. Choose a uniform column as the live set. Take a uniform base
string and an independent fair mask on every bit. Flip the base by
the mask in the chosen column only. This produces exactly the two
completions just described. For fixed columns, base and masks, define
a Boolean function on $L$ control bits by applying the mask of each
column whose control is one and evaluating $g$. Each raw bit is affine
in one control, so this is a degree-$d$ threshold. Start at a uniform
control vector and flip the chosen control. Averaging over the uniform
base restores exactly the same pair law, since the translated base is
still uniform independently of masks, columns and controls. The sensitivity
bound divided by $L$ proves (11). Summing raw influences without this
coupling would incur an unnecessary dependence on $m$.

Assume $H<2^{c_\delta\sqrt m}$ for a sufficiently small constant, and
call a threshold heavy when its original fan-in exceeds
$tL^2/4096$, $t=\lfloor c'_\delta\sqrt m\rfloor$ as in Loop 4.
Let $h_*$ be their number. Delete all ANDs of width greater than
\[
          d=\max(1,\lceil\log(16(1+T)/\delta)\rceil)
\]
by setting them to zero. Contradictions can be discarded first. Their
union has uniform mass at most $T2^{-d}\le\delta/16$, even with sharing.
For fixed maximum width $k$ use $d=\min(k,d)$ and delete nothing when
$k$ is smaller. Each new middle bit is the sign of a degree-$d$ polynomial.
Freeze all originally heavy gates as above, at expected loss at most
$8d h_*/\sqrt L$. If this is below $\delta/8$, the expected error after
both changes is below the cutoff by more than $\delta/2$. The cover
failure probability for the other gates is below $\delta/8$ by Loop 4
for large $m$ and small enough $c_\delta$. Hence there exists a good
restriction retaining at least a $\delta/4$ gap. The frozen contributions
are constants in the output offset. Equations (6) and (4) on the other
gates give the same contradiction as in (9), with constants chosen for
the reduced gap. Consequently
\[
       h_*\ge\delta\sqrt L/(64d),\qquad
       T=\Omega_\delta(L^{5/2}\sqrt m/d).                      \tag{12}
\]
A single such gate already forces $\Omega_\delta(L^2\sqrt m)$ distinct
bottom functions or distinct input nodes after merging identical
functions within each threshold. This last statement uses the bound
on $H$. With unlimited $H$ even just the raw bits as bottom gates
suffice for a truth-table circuit, using one threshold per accepting
assignment and an output testing that exactly one fires modulo six.

For a prescribed large input budget $n$, take
$m=\lceil C_\delta\log^2 n\rceil$, $L=\lfloor n/(2m)\rfloor$ so
$N=2mL\sim n$. After deleting thresholds with no inputs and absorbing
their constants, $H\le T$. If $T\ge n^3$ the wire result is automatic.
Otherwise choose $C_\delta$ large enough that $n^3<2^{c_\delta\sqrt m}$.
Now $L^{5/2}\sqrt m=\Theta_\delta(n^{5/2}/\log^4 n)$,
$L^2\sqrt m=\Theta_\delta(n^2/\log^3 n)$, and $d=O_\delta(\log n)$.
This proves the unrestricted wire bound and the conditional distinct-gate
statement of (2). It also proves the same near-quadratic lower bound
on **total** gates without a condition on $H$, by the other alternative.

For arbitrary bottom Boolean functions on at most $k\ge2$ bits, use
the $b=r=0$ table case of (8) and the same freezing argument. Each
table is a multilinear polynomial of degree at most $k$ by its literal
expansion. Now heavy means more than $tL^2/(4096 k^2)$ inputs, and
$h_*=\Omega_\delta(\sqrt L/k)$, so $T=\Omega_\delta(L^{5/2}\sqrt m/k^3)$.
This includes bounded-width modular gates. Dense modular gates of weight
one on every bit can compute parity (via a residue subset or tripling
coefficients), of average sensitivity $N$. Truncating such gates like
wide conjunctions is invalid.

## Loop 6 · Reverse constructions and scope

* **Parity blocks can be short.** Each $X_iY_i$ is the disjoint sum
  of $2^{2L-2}$ minterms of width $2L$, by counting the odd strings on
  each side. Feed all these terms to the same $m$ comparisons as in
  Loop 1. This gives $H=m$, $f=m4^{L-1}$. For $L=O(\log m)$ even the
  wire count is polynomial. For the distance variant use $2^{2L-1}$
  odd-parity minterms per row. Unrestricted AND width does not imply
  the fan-in hypothesis in (1).
* **Full modular bottoms defeat the padded target at linear fan-in.**
  A MOD6 gate can compute the parity of an arbitrary block by tripling
  its input wires and using an offset. Compute the three parities
  $X_i,Y_i,X_i\oplus Y_i$ per row. Their signed sum as in Loop 1 is
  $2X_iY_i$ over the integers. Thus $H=m$, $f\le3m$ suffice for all
  $L$, with linear total bottom occurrences in $N$. This construction
  has wide exceptional supports and many independent parity forms.
  Merely knowing that each bottom gate is low rank in both fields
  does not remove the fan-in requirement in (3).
* **Arbitrary SYM defeats both targets even without a bottom layer.**
  Parity of a length-$s$ string of weight $w$ is
  $\sum_{i=1}^s(-1)^{i-1}[w\ge i]$ over the integers. In the preceding
  three-parity identity substitute these comparisons directly. Replace
  every negative threshold bit $-h$ by $1-h$ and adjust a known offset.
  Each complemented comparison is a threshold. A symmetric table on the
  resulting $O(N)$ bits can read $2\sum_i X_iY_i$ up to that offset,
  then divide the even integer by two and test its residue. For distance
  just use the parity of the whole row. This explains why the
  checkerboard issue cannot be dismissed by extending the proof to
  unrestricted SYM. The checkerboard example itself only tests marginals.
* **The two-field obstruction in 40I.** Seam 40I Loop 5 eliminates a
  high-rank binary bank by annihilating exceptional affine subspaces
  and treating the other aggregate in characteristic three. Its Loop 6
  leaves the ternary alphabet over characteristic two. For instance,
  for a primitive cube root $\omega$ in that field,
  $\omega^{|x\oplus y|}$ has rank $2^m$ by the invertible factor
  $\left(\begin{smallmatrix}1&\omega\\\omega&1\end{smallmatrix}\right)$.
  A threshold may still accept when a given bank test fails, so the
  subspace supporting a conjunction need not support the new gate.
  For example the OR of two parity equations is already a threshold
  and need not vanish off either equation. Here each affine residue on
  the original split has at most six row types. We pay for bank values
  or crossing bits *before* taking the sign. No elimination of an
  unbounded bank under a real sign is inferred.

### Comparisons and dependencies

* Seam 40L §§4–6 supplies the common Boolean law, the two-field argument
  and the comparison case (6). Its intervening gates sit **above** THR.
  Here the new cost is below THR. The restriction uses a separate set
  of coordinates for every gate and a survival event on the union of
  several terms. The fixed-gap proof lets us use the finite decoder
  table in place of quantitative small-advantage interpolation.
* [Tomar v5, Theorems M, D, 3.40 and 6.10](https://arxiv.org/pdf/2612.00720v5)
  gives exponential exact bounds with a coprime composite top for
  bounded integer linear forms (and extensions with one side unrestricted),
  a one-party modular theorem, and geometric exponential bounds for
  prime tops with arbitrary real thresholds, including a family of
  IP residue tests. These stronger exponents in their settings do not
  supply (7) or a real middle threshold over arbitrary crossing tests.
  We use no claim of a fully unrestricted composite-top exponential
  bound from those results.
* [Williams, Theorems 4, 7, 8 and §§9–10](https://people.csail.mit.edu/rrw/ai-findings/fourier-matrix-rigidity.pdf)
  treats prime fields, odd composite tops for binary parity IP, certain
  foreign symmetric gates, and two threshold layers with restricted
  middle fan-in in a prime-field model. His Lemma 10.1 gives degree
  $O_p(\sqrt{b\log(2f/\epsilon)}\log(2f/\epsilon))$ with a Hamming
  weight promise. Loop 3 uses a disjoint transition and a constant-error
  circle test, giving one power of the logarithm, with two extra
  arbitrary local scores available after integer conversion. Our
  near-linear fan-in requirement is for a composite top with both 2 and
  3, on the same binary input law. The finite rank control uses the
  earlier [Alman–Williams comparison framework](https://arxiv.org/pdf/1611.05558).
* [Hansen–Podolskii, Proposition 5 and Theorem 7](https://cs.au.dk/~arnsfelt/Papers/exactcircuits.pdf)
  also highlight that an exact threshold is implementable by a threshold
  of quadratic monomials. Expanding an equality of a real **sum of
  products** still leaves products in that sum.
  [Chattopadhyay–Hansen, Theorems 1–3](https://www.cs.au.dk/~arnsfelt/Papers/fewmodsym.pdf)
  concern few symmetric or modular gates added to $\mathrm{AC}^0$ and
  a majority-top simulation against generalized inner product. Their
  number of special gates and gate order differ from the unrestricted
  number of arbitrary real middle thresholds here.

**Boundary.** The superpolynomial results have a middle fan-in or
interaction hypothesis. The fully unrestricted AND result is a wire
bound and a polynomial gate bound. A superpolynomial lower bound on
this padded family against unrestricted MOD6 of thresholds of ANDs
is unresolved here for large $L$. For the full-width modular model
and unrestricted SYM, these particular targets have the small circuits
above. There is no separation of unrestricted $\mathrm{ACC}^0\circ
\mathrm{THR}$ or $\mathrm{TC}^0$ here.

## Reproduction

From this directory run

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -W error -B probe_seam41l.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -O -W error -B probe_seam41l.py)
~~~

The probe uses integers, rational arithmetic and exact finite fields,
with explicit failures independent of optimization. It checks the finite
identities, couplings, witness counts and small circuits, including the
negative controls. The asymptotic and external statements are not
inferred from a finite run. The two modes produced identical output,
including 268,912 signed score checks, 264 pairs of CRT couplings per
table, and the two weighted degree filtrations on a 16-vertex cube.
