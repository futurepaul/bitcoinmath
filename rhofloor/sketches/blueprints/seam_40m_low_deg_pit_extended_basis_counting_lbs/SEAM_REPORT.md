# Seam 40M · Counting small circuits on a low-degree computation check

Stage 1 research claim for independent review. All logarithms are binary. The
[probe](probe_seam40m.py) checks finite identities. The asymptotic claims
rest on the proofs below.

## Result

There is **one advice-free language** $F$ in $\mathsf E^{\mathsf{NP}}$ and
there are rational constants $c,\delta,\eta>0$ such that at **every sufficiently
large** length $m$, each of the following nonuniform circuits disagrees with
$F_m$ on **more than $\eta 2^m$ inputs**.

| Model | Maximum number of noninput gates | Additional budget |
|---|---:|---:|
| B, arbitrary binary gates | $cm\sqrt{\log m}$ | $\delta m$ |
| U, unbounded AND/OR and sparse polynomials over $\mathbb F_2$ | $cm\sqrt{\log m}/\log\log m$ | $\delta m$ |

In both rows the additional budget buys shared sums of arbitrary arity,
including parities, and table lookups as defined below. In U, all XORs on up
to $\log^2 m$ inputs are free of the additional charge. Depth and fanout
are arbitrary. The budget applies to the *whole* circuit. The algorithm
making the full table of $F_m$ uses $2^{O(m)}$ time and **only $m^{O(1)}$
adaptive SAT queries**. Even the existential strings in the underlying
exponential-time search predicates have polynomial length in $m$.
The queries themselves can have exponential length. There is also a
polynomial-space implementation without the oracle, with no such time claim.

Two further consequences, for possibly different languages, are proved in §6.

* At the **same** size scales the agreement bound can be any fixed
  $1/2+\epsilon$, with smaller constants. With a size and budget divisor
  $O((\log m)^{2a}\log\log m)$ one gets **vanishing advantage**
  $(\log m)^{-a}$ for any fixed rational $0<a<1/4$. Both sizes remain
  superlinear, even with the divisor.
* At time $2^{O(m/(\log m)^b)}$ with a SAT oracle and polynomially many
  queries, constant error survives with a divisor $(\log m)^b$ on both
  size and budget for any fixed rational $0<b<1/2$.

These are improvements in frequency, average error and the allowed gates
over the two worst-case infinitely-often bounds of Wu and Wang. The
subexponential variant trades size for time. There is no claim of a strict
separation of uniform classes, of a better worst-case gate exponent at full
budget, of priority over all uses of known transfers, or of an NP, NQP or
unrestricted threshold separation. The proof uses established unconditional
algorithmic theorems as specified below. I have not independently formalized
them.

### Gate conventions

Use signed wires, constants and one output, counting every ordinary gate,
including a lookup, once. COPY and NOT are allowed. All data may be
nonuniform. Put $\lambda_m=\lceil\log(m+2)\rceil$. Here is one precise
version of the two extensions.

* An ordinary gate in B is any Boolean predicate of at most two arguments.
  An ordinary gate in U may also be AND/OR on any list of distinct signed
  wires, or a polynomial over $\mathbb F_2$ of degree at most 3 with at most
  $\lambda_m^2$ squarefree monomials on **unsigned** earlier signals,
  including a possible constant. Signed AND/OR allows both signs. Binary
  gates include binary XOR. Inputs, constants and earlier gate outputs
  are signals.
* A list of statistics is available. A parity of any subset of signals
  with an optional constant costs one. An integer statistic
  $h=\sum_i w_i z_i$ on signed Boolean signals has nonnegative integer
  weights, $D=\sum_i w_i\le m^4$, and costs $\lceil\log(D+1)\rceil$.
  Drop zero-range statistics. A negative coefficient can be replaced by
  its absolute value on a complemented wire and a shift in the table.
  Each statistic has at most $m^4$ occurrences. Charge each statistic
  once. A lookup gate reads a sublist with product of range sizes at most
  $m^4$ and applies **any explicit Boolean table** on that box. Every
  source of every statistic it reads must precede this gate. Statistics
  serve only through lookups. The ordinary gates need not read statistics.
* In particular a parity or symmetric gate is one lookup with one
  statistic. The change from $\log(d+1)$ to its ceiling costs at most a
  factor two for $d\ge1$. All small circuits of Wu–Wang Theorem 2 with
  sufficiently small linear budget are covered. Their Theorem 1 needs
  no statistics. A common Hamming weight can feed as many different tests
  as there are gates, even at different depths.

The table extension really enlarges the class at these caps. Every Boolean
function of the first $\lfloor 3\log m\rfloor$ bits fits in one lookup of
singleton parities for large $m$. There are $2^{\Omega(m^3)}$ such distinct
functions. At $g=O(m\sqrt{\log m})$ the two original models together have
at most $2^{O(g(m+g)\log(m+g))}$ descriptions after normalizing duplicate
AND/OR wires and listing symmetric tables. This is smaller even with
arbitrary fixed constant factors in the gate cap. This comparison prices
a polynomial-size table as one gate explicitly. The frequency and error
improvements also hold with **all** such extensions switched off.

## 1. Baselines and attack 1 · the wrong Boolean branch

I checked the four arXiv v1 texts and the relevant proof steps
against the Part 1B entries in HISTORY.md at lines 408, 426, 432–433, 443
and 454 at revision `ada3e39`. Here and below a circuit lower bound
without a uniformity modifier concerns arbitrary circuits per length.

**Low-degree PIT.** [Chukhin, Gajulapalli, Golovnev and Mihajlin,
Theorems 1–3, 5, 7.1, 8.8 and Corollary 4](https://arxiv.org/pdf/2611.07972)
give the unconditional **OR**
\[
 \mathsf{NE}\not\subseteq\mathrm{SIZE}[2^n/(2n)]
 \quad\lor\quad
 \mathrm{VP}^0_{\mathbb Z}\ne\mathrm{VNP}^0_{\mathbb Z}.
\]
The first arm is one $2^{O(n)}$ nondeterministic language, no advice,
hard infinitely often. Their §2.2 counts all gates, including input
and constant gates, over all binary Boolean functions with free fanout.
This differs from pricing only noninput gates by at most $n+2$ after
merging repeated leaves. I keep their convention for the exact threshold.
For any fixed $k$, padding this language to length about $2^{n/(2k)}$
would turn eventual $m^k$-size circuits for the padded NP language into
size $O(2^{n/2})$ circuits on the hard lengths. This gives a possibly
different NP language for each $k$ **on that arm**. The arithmetic classes
use constant-free circuits with polynomial formal degree and exponential
Boolean summation for VNP. A finite-field separation suffices for the
arithmetic arm by their Proposition 8.7 and §1 discussion. See also the
later [November 23 manuscript, Theorem 1.1](https://github.com/openai/math/blob/main/preprints/VP-and-VNP-are-different-November-23-2026/paper.pdf)
on border complexity over every field. Even granting that result, the
disjunction supplies no Boolean consequence by itself.

For a fixed finite field and fixed output degree bound $d\ge1$, deterministic
formal PIT takes $O_d(st^{d-1})$ on $t$ variables. Intermediate degrees
are unrestricted. A nondeterministic $s^\alpha t^\beta$ test with
$\alpha\ge1,\beta\ge0,\alpha+\beta<d$ gives the same Boolean arm or a
characteristic-dependent explicit VNP family with size $>N^\kappa$ i.o.
for each $1<\kappa<(d-\beta)/\alpha$. An $s^{o(d)}t^{(1-\epsilon)d}$
test for infinitely many integers $d$ with one fixed positive saving
gives the VP/VNP alternative over that field. Infinitely many degrees
and infinitely many hard lengths are different quantifiers.

Over the integers the test in Theorem 5 for syntactically set-multilinear
circuits on $d\ge2$ blocks of width at most $t$ costs
$t^{d-\lceil d/6\rceil}\operatorname{poly}(d,s,L,\log(2t))$.
It rejects every nonidentity and guarantees acceptance of identities
when **each** gate has coefficient one-norm at most $2^L$. For the
two balanced cuts in §8.2, write their intersection counts as a
two-by-two array. Some diagonal has both entries at least $d/6$.
Otherwise the two small entries, one from each diagonal, would lie in
a row or column of sum below $d/3$. This explains the rounded saving
in the two orders of contraction. The squared coefficient norm can
vanish spuriously in finite characteristic, already
for $(1,1)$ modulo two. Theorem 8.8 uses eventual polynomial-size,
polynomial-bit-norm circuits for a particular universal partition
polynomial. Theorem 7.1 needs both small universal arithmetic circuits
and a nondeterministic UNSAT clock $O(2^{(1-\rho)n})$ up to Boolean
size $2^{\rho n}$ for some fixed $0<\rho<1/2$. A near-linear-size
counter supplies neither premise. The hard-table certification in §7
works on infinitely many lengths and selects a fixed residue class.
Their Theorem 6 also makes the conditional MA interface precise.
Fix integer density $c\ge1$, a finite field and a nondecreasing,
polynomial-time computable $s(N)\le 2^N$ eventually. An eventual
$s(N)$ bound for integer permanent, their finite-field universal
family, or their designated Boolean evaluation language at lengths
$M_N=\Theta(N\log N)$ suffices for a perfectly complete input-oblivious
MA protocol for $c n$-clause 3-UNSAT in $s(D n)n^D$ time for some
fixed $D$. The honest message can depend on length. A deterministic
empty-message protocol at the bounded-density counting clock does
not imply the small circuits in this one-way implication.
[Sheshadri, December 1, abstract and §9](https://arxiv.org/abs/2612.00999)
also reports a contraction-based improvement of integer PIT to an
arbitrarily small fixed coefficient of $d$ in the exponent, up to
polynomial factors. This does not supply the missing small circuits.

**Counting.** [Wu and Wang, Theorems 1, 2, 6 and 8](https://arxiv.org/pdf/2611.02560)
give $W\in\mathrm{DTIME}(2^{O(m)})^{\mathsf{NP}}$ without advice,
worst-case hardness at infinitely many lengths. The first bound is
$\Omega(m\sqrt{\log m}/\log\log m)$ for unbounded AND/OR, binary XOR,
COPY/NOT. The second is $\Omega(m\sqrt{\log m})$ for binary gates plus
a sufficiently small linear budget counting arbitrary XORs at one and
each other symmetric gate of arity $d$ at $\log(d+1)$, without duplicate
signed wires. Both count noninput gates at unrestricted depth and fanout.
The second uses their Appendix A extension of the OpenAI contraction
theorem. For the first, their signed selectors and a parity chain cost
at most $n+3g$ variables in each of two ordinary 3-CNFs, to which
[Claude, Theorem 1](https://github.com/anthropics/formal-math/blob/main/eth/paper.pdf)
applies at arbitrary density. For the second, rank $r$ and symmetric
cost $B$ give $2^{r+B}$ branches. Recover the scaled count at precision
$N+r+1$ before integer division by $2^r$ on $N$ bits.

Their transfer starts from the [unary hierarchy, Theorem 2.1](https://www.cs.cmu.edu/~ryanw/improved-algs-lbs2.pdf)
at clocks $2^n,2^{n/2}$ and [Jahanjou–Miles–Viola, Theorem 1](https://arxiv.org/pdf/1311.3171)
with $r=2$. Constant decision-tree depth gives constant support per
decoder bit (recoverable by testing all bounded-weight pairs), hence
$O(n)$ binary gates. The formula has $n+O(\log n)$ clause address bits.
Pad variable indices to $m=dn$ for fixed integer $d$. The canonical
first satisfying word, zero on failure, uses up to $2^{dn}$ successive
NP prefix queries. Three guessed copies plus decoding cost $9s+O(n)$
variables in the first reduction, $3s+O(n)$ and branch exponent at most
$3\delta dn$ in the second. Small constants put the whole check below
$2^{n/2}$. Eventual easiness contradicts hierarchy. This alone does
not contradict easiness at a sparse set of lengths.

**Advice and promises.** [Ren–Williams, Theorems 1.1, 4.3, 4.5 and
Corollary 4.6](https://arxiv.org/pdf/2607.09963) reach near maximum
in smart $\mathsf E^{\mathrm{prMA}}/1$. On the correct length bit their
deterministic $2^{O(n)}$ machine stays in promise. The avoidance success
sets are infinite, and the corollary states noncontainment at $2^n/n$
and separately agreement hardness at $1/2+2^{-\delta_2 n}$ against
size $2^{\delta_1 n}$ whenever $\delta_1,\delta_2>0$ and
$\delta_1+2\delta_2<1$. There is no almost-everywhere conclusion there.
An existential message followed by random coins is not an NP query.
Nor can fixing the bit on one infinite subsequence ensure promise
compliance at all other lengths.

**Repair.** Use low degree only to check a *particular written computation*
with a small random seed. Treat a missing succinct circuit for this proof
as one possible hard table. Certify the soundness gap by exact counting.
This avoids any assumption that formal polynomial hardness transfers to
Boolean evaluations, where $X^2-X$ vanishes identically.

## 2. Attack 2 · extending both counters

The external contraction input is [Wu–Wang, Theorem 4 and Appendix A](https://arxiv.org/pdf/2611.02560#page=5),
based on [OpenAI, Appendix D.1–D.4](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/paper.pdf).
We use a bipartite Boolean tensor network with $O(s)$ wires, polynomially
many vertices, degree at most $\lceil s^{9/10}\rceil$, and entries in
\[
 R=(\mathbb Z/2^p)[U]/(f),\qquad p=O(s),
\]
where $f$ lifts a monic binary irreducible of degree $O(\log s)$.
Uniform local entries computable in polynomial space and
$2^{O(s^{9/10})}$ time, with polynomial descriptions, suffice for
deterministic polynomial-space contraction in $2^{O(s/\sqrt{\log s})}$
time. We use no truncated series extension of this ring. Polynomial
space in explicit parameters permits polynomial access overhead per step
on tapes. [Dias–Lima](https://arxiv.org/abs/2611.00517) address constants
and a distinct interpolation cost model. Nothing here asserts a practical
crossover.

**Counting lemma.** For $N$ equal to inputs plus gates plus a constant,
and statistics budget $b$, output-one preimages are exactly countable in
polynomial space and time
\[
 \operatorname{poly}(N)\,2^{2b+O(N/a_i(N))},\qquad
 a_B(N)=\sqrt{\log N},\quad a_U(N)=\sqrt{\log N}/\log\log N.       \tag{1}
\]
Here $b=O(N)$ and every list, table and range is polynomial in $N$ with
a fixed exponent. Any fixed power of $\log N$ in the sparse polynomial
cap works. We may count the conjunction of up to three circuits of the
**same** model on common inputs, including output complements or
systematic parities. This adds their gate and budget bills plus $O(N)$
ordinary gates for the parities. No independence of inputs is used.

**Shared statistics.** Give each gate one output bit. For each tuple of
statistic values pin every lookup to its table result and enforce the
tuple by unary weights. For the integer statistics the product
$\prod_j Z_j^{h_j}$ factors by signal, even with negations. Extract
the coefficient of the specified tuple by a tensor product of univariate
interpolation formulas on $D_j+1$ residue-distinct points. In fact the
matrix $(\alpha_k^t)_{0\le t,k\le D_j}$ has unit determinant, since
distinct residues have unit difference. A nonzero residue is invertible
by lifting its field inverse through the nilpotent ideal $(2)$. Choose
the extension degree large enough for the largest grid, using exhaustive
irreducibility tests in polynomial time. Use $0^0=1$.
For a parity with specified value $v$, insert $1+(-1)^{h+v}$, again
a two-term sum of products of unary weights. If there are $r$ parities,
the result is scaled by $2^r$. Count and sum in precision $p=N+r+1$,
read the canonical constant coordinate and divide as integers. Here
$r=O(N)$ in our applications. The other coordinates vanish, since after
interpolation this is the ordinary scaled count and each circuit input
has a unique extension. There are at most $2^b$ tuples and at most
$2^b$ terms per tuple. For example, branching only on the value and
dropping the equation for that value would let a lookup of the identity
accept even a false input.

For B, each remaining relation has at most three bits. Introduce one
tensor per relation and equality trees for variable occurrences, placing
the unary factors on a port and summing an isolated variable directly.
Subdivide wires by equality to make the graph bipartite. This is a
bounded-degree $O(N)$-wire network and proves (1) in B.

**The dense case.** A direct use of this graph for U can cost quadratic
wires. For $y=\bigwedge_i l_i$ impose each implication $y\Rightarrow l_i$
and the clause $y\vee\bigvee_i\neg l_i$. For OR use complementation.
For each long clause add a selector $z$ weighted $(-1)^z$ with
$z\Rightarrow\neg l$ for every literal $l$ of the clause. Summing $z$
gives exactly its satisfaction indicator, including for a tautology.
The other gates impose constant-degree sparse binary-field equations
($y+P=0$). We have $v=O(N)$ bits, $O(N)$ such equations, unary weights,
and possibly quadratically many **binary** clauses. Keep all original
bits declared, with pins when needed.

Here are the details of the density reduction to avoid applying a
nonnegative greedy argument to signed sums.

1. Normalize binary clauses and propagate pins. Branch on a variable
   with a sign occurring against at least $L=\lceil\log(v+2)\rceil^2$
   distinct other variables. Falsifying that literal fixes at least
   $L$ neighbors or fails immediately. The other branch fixes at
   least one bit. Hence the paths have length at most $v+1$ with
   at most $v/L+1$ expensive choices. Encoding the positions gives
   $2^{O(v\log L/L+\log v)}$ nodes by the binomial bound. At a leaf
   there are $M=O(vL)$ remaining clauses. Hard equations outside this
   list and the weights can be left untouched until the leaf.
2. If $M>0$, apply OpenAI **Lemma 6.1** with $B=\lceil M/v\rceil$,
   $\mu=\lfloor\log M\rfloor+1$. This external sparse parity-check
   construction gives at most $3v$ rows of weight at most
   $320000B^2\mu^3$ whose binary kernel has minimum nonzero weight at
   least $M/P$, $P=20000B^2\mu^2$, in polynomial space and
   $2^{\operatorname{polylog}(v)}$ time. Apply it to the vector of
   clause violations. Each row now tests a sparse quadratic. Append
   $3v$ rows greedily as in their Lemma 6.2. For each row enumerate all
   ordered lists of $P$ clause indices with independent coefficient
   bits. A nonzero surviving violation vector is hit with probability
   at least $1-(1-1/P)^P>1/2$, then rejected with probability $1/2$
   conditional on a hit. Minimize the **unweighted** number of surviving
   assignments to the $v$ bits, using just these parity equations.
   True solutions are always retained, so the spurious count falls
   by a factor at most $3/4$ each time. At the end it is at most
   $(27/32)^v<1$. Thus the replacement is *pointwise* correct.
   There are at most $3v(2M)^P$ trial counts. If $M=0$ no rows
   are needed. Only now restore all other constraints and weights.
3. For completeness here is the weighted sparse counter for both kinds
   of calls. Pad the dimension by the original $N$ in estimates. Write
   the $a=O(N)$ equations as XORs of $\operatorname{polylog}(N)$
   Boolean monomials of degree at most a fixed $k$. Pin by enumeration
   any variable in more than
   $\lceil\max(1,I/N)\rceil\lceil\sqrt{\log N}\rceil$
   scopes, where $I$ is total scope size. There are at most
   $N/\sqrt{\log N}$ such variables. Pull out their fixed weights.
   Occurrences of the remaining variables are polylogarithmically
   bounded. For a row of monomials $M_i$ the exact integer indicator
   of zero parity is
   \[
     1+\sum_{\varnothing\ne S}(-1)^{|S|}2^{|S|-1}\prod_{i\in S} M_i .
   \]
   This follows by expanding $(1+\prod_i(1-2M_i))/2$ **before**
   reducing modulo $2^p$. Give each row-variable incidence its own
   indeterminate and multilinearize within each row. Terms with
   $j$ selected monomials across all rows have valuation at least
   $j-a$. Thus only incidence subsets of size at most
   $K=k(a+p)$ matter, including after multiplying by integral unary
   weights. The row coefficient of a subset $S$ is the alternating
   subset sum $\sum_{T\subseteq S}(-1)^{|S|-|T|}[\text{row}(1_T)=0]$
   with all other coordinates zero. This costs $2^{\operatorname{polylog}N}$
   time and polynomial space.
4. As in OpenAI D.3, partition rows and variables separately into
   $J=\lceil N^{1/4}\rceil$ balanced groups. For each group pair with
   $I_{gh}$ incidences enumerate a selected count $d_{gh}$, retaining
   arrays of total at most $K$. This costs at most
   $(K+1)^{J^2}$ arrays. Connect the two vertices by
   $\lceil\log\binom{I_{gh}}{d_{gh}}\rceil$ bits indexing a subset,
   with invalid words weighted zero. Binomial prefixes unrank in
   polynomial time. The wire count is at most
   $J^2+\log\binom{I+K}{K}=O(N\log\log N)$, since $I$ is
   $N\operatorname{polylog}N$ at most and $K=O(N)$.
   Every degree is $O(N^{3/4}\operatorname{polylog}N)$.
   Row vertices multiply the indicated coefficients. Variable vertices
   multiply $w_x(1)$ if selected anywhere and $w_x(0)+w_x(1)$ otherwise.
   These factors sum each monomial over the original shared variables.
   Every retained subset occurs exactly once. Apply the stated contraction
   with $s=\Theta(N\log\log N)$ and sum over arrays and pins. The
   enumeration, greedy calls and binary branches fit (1). All loops
   stream with polynomial workspace.

This proves (1) including exact recovery. The logarithmic loss for U
remains. The two budget factors in this implementation are deliberate,
one for choosing a common statistic, one for enforcing it.


## 3. Attack 3 · making a low-degree check usable

A canonical exponentially long PCP found by prefix search can use
exponentially many oracle queries. A verifier for an arbitrary explicit
exponential-size circuit can also take exponential time just reading it.
We need both a short **local** verifier and an efficient honest prover.
Here is a construction for the structured computations used below. It
uses the low-degree encoding idea in [Ren–Williams §3.2, Theorem 3.4](https://arxiv.org/pdf/2607.09963#page=12)
with an explicit grid identity test. No hypothesis about arithmetic
circuit complexity enters it.

**Lemma.** Fix a nondeterministic one-tape machine with clock $2^{O(u)}$,
given an explicit input of length polynomial in $u$ and the scale $1^u$.
There is a uniformly constructible polynomial-size Boolean verifier
with an oracle proof of address width $O(u)$, $O(u)$ fair random bits
and polynomially many reads. An accepting run gives a proof accepted
on every seed. On a NO instance every proof is rejected on at least
half the seeds. The proof can be computed from the run in $2^{O(u)}$
time. If a cell of the run is regenerable in this time and polynomial
space, so is each bit of the proof. All polynomials in this lemma
concern $u$. The exponents in verifier size can be fixed from the input
length exponent and a fixed universal machine, independent of the
program it interprets.

**Tableau.** Use a one-sided tape, return the accepting head to cell zero
and freeze the final state. Allow time for this, and use a larger square
tableau so the right boundary cannot be reached. A fixed number of bits
per cell encodes the symbol, a head-state or absence marker and a choice
at a head. Enforce admissible cell codes, a legal choice for a head and
the next symbol and head-state from three neighboring codes in the
previous row. The new choice is unconstrained except for legality.
Fixed ghost cells and first/last flags handle the ends. The initial
configuration and final accepting head are checked separately. Induction
from the unique initial head proves that these local predicates suffice.
A deadline is part of the machine if stopping at it matters.

Take $h=2^{\lceil\log u\rceil}$ and $r=\lceil C u/\log h\rceil$
for a sufficiently large fixed $C$. Time and position each use $r$
base-$h$ digits. Let $l=2r$, $d=u^8$, and take a binary field of size
$Q=2^{\lceil14\log u\rceil}$, constructing a modulus by exhaustive
search in polynomial time. Use any ordered set $H$ of $h$ distinct
field elements for the digits. Ignore bounded small $u$ throughout.
Each bit plane has a unique interpolant on $H^l$ of individual degrees
below $h$, total degree $\le l(h-1)$. Use the local predicates as
constant-degree polynomials by their Boolean truth tables, and include
$X(X-1)$ tests on cell bits. Boundary indicators are products of
digit Lagrange indicators. Successor digits are obtained by a
single-digit successor interpolant conditional on the product of
all lower-digit maximal indicators. Predecessors use minimal indicators.
These maps and ghost selection flags have degree $O(lh)$ and polynomial
evaluation size. The initial tape contents are sums of equality
indicators for the polynomially many specified positions with blank as
default. Thus each local residual $P$ uses constantly many evaluations
of bit planes, at computable transformed points. With honest interpolants
its total degree is $O((lh)^2)<d$. The number of residuals is constant.

**A grid identity.** Put $Z(X)=\prod_{a\in H}(X-a)$. Require, separately
for every residual, auxiliary proof tables for $A_i$ in
\[
                 P(X)=\sum_{i=1}^l Z(X_i)A_i(X).                 \tag{2}
\]
Successive monic division by $Z(X_i)$ leaves a remainder of individual
degrees below $h$. It vanishes on the grid on an honest computation,
so is zero by repeated univariate interpolation. Each quotient has
total degree at most $d$. Conversely (2) forces all grid tests. Each
table is a function on the field cube with field values. Tags, output
bits and field coordinates fit $O(u)$ address bits. Unused entries can
be fixed to zero. The grid, every dense coefficient box and the full
field cube have size $2^{O(u)}$ because $l=O(u/\log u)$.

Here are space details for regenerating honest proofs. A bit-plane value
is a streaming Lagrange sum over grid cells. For a quotient at a point
$x$ off $H$ in coordinate $i$, subtract from $P$ with its first $i-1$
coordinates already interpolated on $H$ the version with the first
$i$ interpolated, then divide by $Z(x_i)$. Each such partial interpolant
is a direct tensor product sum of at most $h^l$ terms. This is exactly
successive division since the remainder operator in each coordinate
is the interpolation operator. At a root interpolate the quotient
from $d+1$ off-grid values. Products of constantly many exponential
time bounds here still cost $2^{O(u)}$. No array must be retained.

**Checking untrusted tables.** A seed chooses a random affine line
$a+tb$ with independent uniform $a,b\in\mathbb F_Q^l$, allowing
$b=0$. Read the entire line of each table and test degree at most $d$
by interpolation and comparison. If a table fails with probability
$p_0\le 1/(100Q^3)$, it has a corrected polynomial as follows.
For any fixed $x$ predict its value from a uniform direction $A$ by
interpolating at zero on the punctured line $x+tA$ from $d+1$ fixed
nonzero arguments. In the plane $x+tA+vB$ with $A,B$ independent,
each row with $v\ne0$ and column with $t\ne0$ has the tested distribution.
Except with probability $2Qp_0$ they are all good. The two predictions
then agree by interpolating the same punctured rectangle in opposite
orders. Hence the most likely prediction $g(x)$ occurs with probability
at least $1-2Qp_0$, since the collision probability is at most the
largest atom.

For any fixed line $x+ty$, take independent $A,B$ and consider
$x+ty+v(A+tB)$. For each nonzero $v$ this is a random tested line
in $t$. For each $t$ the prediction in direction $A+tB$ is correct
except with probability $2Qp_0$. The union bound
$Qp_0+2Q^2p_0<1$ supplies one choice with all properties. Thus
$g(x+ty)$ is the fixed interpolation combination of degree-$d$ rows,
hence has degree at most $d$. Axis lines give individual degree at most
$d$ by interpolation. The resulting polynomial has total degree at
most $ld<Q$. Lines from the origin show that each homogeneous part
above $d$ vanishes as a function of the direction, hence as a polynomial
by the individual degree bound. This proves the correction claim even
for tables that lie on an entire special slice.

In the same trial check (2) at a fresh uniform $x$, using punctured-line
predictions for **every** table read, including shifted points. One
fresh uniform direction independent of $x$ can be shared. If all tables
have the small failure probability above, the chance any read differs
from its corrected value is at most $O(l)2Qp_0$ using the maximum $p_0$.
If the machine has no accepting run, some corrected identity is false.
Its degree is $O(dlh+h)<Q/10$ eventually, even using degree-$d$ bit
planes. A nonzero polynomial of total degree $D$ vanishes on a uniform
point with probability at most $D/Q$ by induction on variables, splitting
off the leading coefficient in the last variable. Thus the trial rejects
with probability at least $1/(100Q^3)$ in either case. On an honest
proof every check passes. In particular this use of PIT tests formal
identities **after** degree control. Evaluating the residual directly
outside the grid without the quotients is unsound for completeness.

A trial takes $R=O(u)$ random bits. Amplify with
$J=\lceil400 Q^3\rceil$ pairwise independent trials. For distinct
$\lceil\log J\rceil$-bit indices $i$ use $a+Ti$ over $\mathbb F_2$
with uniform $R$-bit vector $a$ and independent random Toeplitz
matrix $T$ of the indicated rectangular shape. For nonzero $v$,
$Tv$ is uniform by exposing a fresh diagonal in each consecutive row
using the first nonzero column. Adding $a$ gives pairwise independence.
The number of rejections has mean at least four and variance at most
its mean, hence is zero with probability at most $1/4$. The seed length
is still $O(u)$ and all operations are polynomial in $u$. This proves
the lemma.

## 4. Attack 4 · a fixed gap, with two possible hard tables

This step uses [Chen–Williams, Lemma 24](https://doi.org/10.4230/LIPIcs.CCC.2019.19)
as an external PCP-of-proximity theorem. For any fixed proximity
parameter it gives perfect completeness, constant rejection on far
inputs, logarithmic randomness in the circuit description, a
three-literal OR per test and a polynomial-time honest proof algorithm.
We use two elementary consequences, giving details to specify the
resources.

**Pointwise check.** For a circuit $D$ on $q$ seed bits there is a
polynomial-size list of three-literal clauses on fixed parity functions
of the seed and auxiliary bits. If $D(x)=1$, an honest polynomial-time
algorithm fills the bits to satisfy every clause. If $D(x)=0$, every
filling violates at least a fixed rational fraction $\gamma>0$.
Indeed encode the seed systematically and append the Hadamard encodings
of the evaluations of the polynomial with the seed bits as coefficients
over a binary field of size in $[4q,8q)$. Each output bit is linear
over the binary field of two elements. Distinct polynomials agree on
fewer than one quarter of the field, and different symbols disagree
on half the Hadamard positions. Thus the relative distance including
the systematic part is at least $1/4$ for large $q$. A polynomial-size
circuit checks the encoding and $D$ on the systematic part. Apply
Lemma 24 with proximity $1/8$ and list all random strings. The list
has power-of-two length. This gives the claim without a decoding
assumption.

Suppose $D$ is the verifier from §3 with a guessed general proof
circuit substituted for every oracle call. This is a polynomial-size
ordinary circuit by making one copy per read and hardwiring the
explicit data. Use a common seed length
$q=C_0u$ padded with unused bits. Guess one target circuit for each
auxiliary **name**, all in B or all in U. Compute exactly the fraction
of violated clauses averaged over clauses and all seeds by (1), at
most three circuits per call. Accept below $\gamma/4$. If the source
is NO, at least half the seeds reject for every guessed proof circuit,
so every filling costs at least $\gamma/2$ on average.

If $D$ accepts everywhere, make one table on $q+\log M+2$ bits,
where $M$ is the clause count. Address a seed, a clause and one of four
slots, listing its three names and duplicating the last. Return the
honest bit **before negation**. For an approximator of error $e$, choose
for each auxiliary name its lowest-error address cofactor over seeds.
Every occurrence can only improve by this choice. Use exact systematic
parities. Each failed clause has some erroneous occurrence, hence the
expected violation rate is at most $4e$. This holds with repeated
names and correlated errors. If the machine rejects every guess, this
table cannot have $e\le\gamma/32$ under the allowed cofactor caps.
This is the incidence argument behind [Nag's transfer, Appendix A
on almost-everywhere hardness](https://github.com/devnag/wire4_gate3/blob/main/paper/paper.tex),
here using direct triples instead of pair penalties.

**When a general circuit is missing.** For any fixed $A$, let $H_0$ be
a table on at most $Au$ bits. There is a uniform encoding on $O_A(u)$
bits, computable in time $2^{O_A(u)}$ from it, such that an approximator
of error at most $1/1000$ and ordinary binary size $u^{12}$ implies
an exact circuit of size at most $u^G$ for $H_0$, for one absolute
integer $G$. To see this, embed the table by digit blocks in $H^l$
as above, padding missing bits with zero values, with
$l=O_A(u/\log u)$. Interpolate and encode evaluations on the full
field cube by the binary Hadamard inner code. This is a power-of-two
table. Decode a symbol by exhaustively finding the nearest Hadamard
word. A wrong symbol costs at least a quarter of its bits, so wrong
symbols have density at most $4/1000$. Through a requested point use
a uniform random direction and decode every nonzero parameter on
the line. Each marginal point is uniform. With probability at least
$1-16/1000$ fewer than a quarter of the positions are wrong by Markov.

For clarity, let $D_0=l(h-1)$ and $t=\lfloor(Q-1)/4\rfloor$.
Solve $B(i)=E(i)y_i$ at all $Q-1$ nonzero parameters for a monic
degree-$t$ polynomial $E$ and $\deg B\le D_0+t$. On a good line
the error locator times padding factors works. Every solution has
$B=E P$ for the true line polynomial $P$ by agreement on more than
$D_0+t$ correct positions. Divide and evaluate at zero, using a default
on failure. Independent repetition $O_A(u)$ times and majority can be
fixed simultaneously for the entire input cube by a union bound
(the failure per point is at most $2^j(16/1000)^{j/2}$ for $j$ trials).
All field operations, linear systems, exhaustive inner decodings and
circuit copies have polynomial cost in $u$ with an absolute exponent,
as $Q\le2u^{14}$ and $l\le u^2$ eventually for each fixed $A$.
For example $G=200$ suffices by schoolbook arithmetic and cubic
elimination with a linear scan for each memory access. Hardwired
directions are allowed on the **circuit** side only. Computing each
encoded bit uses a streaming interpolation sum, preserving the
regeneration bound of §3.


## 5. Attack 5 · short guesses give every length

The diagonal is a specialization of [Chen–Lyu–Williams, §4](https://eccc.weizmann.ac.il/report/2020/150/).
The important change to the unary easy-witness argument is that the
**honest accepting path itself** can be recovered with short searches.
We spell out the self-reference, size order and clock.

### A fixed universal computation

Fix $G=200$. At scale $u$, let $B_*=u^K$ for a large integer $K$ to
be chosen. An index $i$ is a $B_*$-bit string, starting with index zero,
ending with $I=2^{B_*}-1$. Write $M_e(e,K,u,i;w)$ for a deterministic
program with code $e$ and an explicit $B_*$-bit guess $w$. Write
$M_e(i)$ for existence of an accepting guess at the current parameters.
Use a fixed machine model and polynomial-overhead universal simulation.
A universal procedure $D$ gets $(e,K,1^u,B_{\rm src})$, where
$B_{\rm src}$ is a binary circuit of at most $u^G$ gates producing
the bits of $i$ from $\lceil\log B_*\rceil$-bit addresses. The input is
padded to a fixed polynomial length, say $u^{G+3}$, with validity
checks. For each fixed $e,K$ this suffices eventually. Expand $i$ and
test
\[
 D(i)=
 [M_e(e,K,u,0;i)=0]\ \land\
 \big[\,i=I\ \text{or}\ \exists w\ M_e(e,K,u,i+1;w)=1\,\big].       \tag{3}
\]
Here zero in the first bracket means an actual rejecting verdict.
Choose the second guess by binary transitions. Bound each interpreted
run by $2^u$ steps, rejecting on timeout. Cap the universal procedure
itself at $2^{C_1u}$ steps including conversion to one tape and
stop on malformed inputs. A fixed large $C_1$ works by naive scans,
including constructing the index and reading the padded input. In
particular for the fixed final code and $K$, all polynomial overheads
in $u$ fit, and the cap does not change (3) once the interpreted
program runs within its bound. For arbitrary encoded $K$ use guards
before expansion. No runtime hypothesis on arbitrary programs is needed.

Apply §3 to this fixed machine. Its seed and proof-address widths
are at most $q=C_0u$ for one fixed integer $C_0$, padding if necessary.
Proof oracle circuits operate on $q$ bits, with unused address positions
defined to be zero in the honest table. This means unused **addresses**
have value zero. For the verifier use canonical padded addresses.
The verifier seed can simply ignore its unused bits.

### The weak program and the order of constants

The following is the program whose code will be passed as $e$.

1. Guess $B_{\rm src}$, verify it agrees with the given $i$ on all
   $B_*$ bits by scanning addresses, and construct the §3 verifier for
   $D(e,K,1^u,B_{\rm src})$.
2. Guess a binary proof circuit of at most $u^G$ gates and form its
   deterministic seed circuit. Generate the §4 pointwise clauses.
3. Guess one row $j\in\{B,U\}$ and the auxiliary circuits for that
   row. Use gate cap $\lfloor\alpha q a_j(q)\rfloor$ and statistics
   cap $\lfloor\beta q\rfloor$, with small fixed positive rationals.
   Permit ranges, occurrence counts and table lengths up to $q^6$
   and at most $\lambda_q^4$ monomials per sparse gate. Validate
   topological order, descriptions and bills. Accept exactly by the
   $\gamma/4$ test of §4. Integer versions of the caps replace
   $\sqrt{\log q}$ by $\lfloor\sqrt{\lfloor\log q\rfloor}\rfloor$
   and the denominator by $\lceil\log\lfloor\log q\rfloor\rceil$
   for large $q$. They are asymptotically equivalent.

There is no circular size choice. The universal machine and its **input
format** are fixed before the weak program. Circuit and verifier sizes
in steps 1–2 have fixed polynomial exponents independent of $K$,
since they use only the compact source. The number of
auxiliary names and bits per description in step 3 likewise have fixed
polynomial bounds. Choose $K$ larger than the combined guess exponent,
so a whole guessed tuple fits the single string $w$ for large $u$.
The extra scan of $u^K$ positions affects time only. Use delimited,
bounded fields, pad with ignored bits, reject if the fields do not fit.
For bounded exceptional sizes guards can return zero. The code takes
$e,K$ as input. Instantiating $e$ with this code in (3) requires no
program to compute its own description.

For either row the call dimension in (1) is bounded by
$N_*=(3\alpha+o(1))q a_j(q)+O(q)$ with branch exponent at most $6\beta q$.
The functions $x/a_j(x)$ increase eventually, and
$a_j(N_*)/a_j(q)\to1$ for fixed $\alpha>0$. Thus the logarithm
of total time is at most
\[
               (6\beta+3A\alpha+o(1))C_0u                       \tag{4}
\]
for a common fixed $A$ in (1), including polynomially many calls.
The constants of contraction use fixed structural bounds and may be
taken uniform for $0<\alpha,\beta\le1$ (in particular $p=O(N)$
as the $q$ inputs remain declared). Choose $\alpha,\beta$ so this
is below $u/2$ eventually. This leaves any fixed polynomial factors
and the data scan affordable. Take the fixed program's code now.
Every run on every guessed string halts within $2^u$ for large $u$,
and uses polynomial space in $u$. There is no recursive execution of
$D$ by this program. It builds a local verifier circuit and counts.

### Finding the hard slice

Soundness of §4 gives $M_e(i)=1\Rightarrow D(i)=1$, where (3) on
the right is the expanded predicate even if a source circuit does
not exist. If $M_e(0)=1$, a witnessing index $j$ makes the first
bracket false at $j$. Yet acceptance propagates from zero through
every successor up to $j$, a contradiction. So $M_e(0)=0$. If there
is an accepting index, take its least one $j$ and put $i=j-1$.
Otherwise put $i=I$. Now $M_e(i)=0$, while (3) is true. Obtain the
least accepting guess for $j$ when necessary. This is a mathematical
propagation proof, never a traversal of $2^{B_*}$ indices.

Make the following choices deterministically.

* Recover $i$ and the indicated guess by prefix search for an accepting
  pair $(j,w)$, minimizing $j$ first. If there is no source circuit
  of size $u^G$, take the bit table of $i$ on address inputs, padded
  with zero entries, and apply the missing-circuit encoding of §4.
* Otherwise find the first valid source circuit by prefix search. For
  it, the accepting computation of $D$ is specified by the recovered
  guess. Make the honest §3 proof. If its padded table has no binary
  circuit of size $u^G$, use the same §4 encoding on that table.
* Otherwise find the first such exact proof circuit, form the pointwise
  system and output the honest incidence table of §4. Both source and
  proof circuits would be legal guesses. Since $M_e(i)=0$ on all
  guesses, neither row admits the stated approximation to this table.

Each prefix test guesses only polynomially many bits in $u$ and then
works deterministically for $2^{O(u)}$ time. This includes comparing
an entire proof circuit with the honest table, by regeneration. On
the chosen program the interpreted computations in (3) use polynomial
space. One can use a sequential multitape universal interpreter storing
only the used tape intervals, with binary clocks, and convert it to one
tape by scanning tracks instead of laying out a time-sized blank array.
Thus each cell is regenerable in polynomial space by replay on the
fixed guesses. The interpolation algorithms of §§3–4 preserve this
space. This is the useful checkpoint fact here. There is no need to
guess a separate certificate for each replay.

Each search predicate can be queried by padding its deterministic
verification clock to exponential length and asking a single ordinary
NP question, or by writing its Cook–Levin SAT instance. This uses
$2^{O(u)}$ time for the query including writing it, and $u^{O(1)}$
queries overall. Without an oracle one can instead enumerate the
polynomial-length candidate strings in polynomial space at cost
$2^{u^{O(1)}}$. In particular the reduced query count is not based
on parallelizing lexicographic search for an arbitrary long PCP.

### Lengths and restrictions

All three candidate tables have arity at most $C_2u$ for a fixed
integer $C_2\ge C_0$, including the $O(\log u)$ clause and slot bits.
For the first table $\lceil\log B_*\rceil\le u$ eventually. At final
length $m$ take $u=\lfloor m/C_2\rfloor$ and ignore extra bits.
For any fixed $C_2$, circuits within either final cap have ordinary
binary simulations of size at most $u^{12}$ eventually. Indeed there
are $O(u^2)$ gates and statistics, each sum takes $O(m^4\log m)$
binary gates by addition, and a lookup takes $O(m^4\log m)$ by
explicit comparison and disjunction. The other gates have still smaller
bills. Thus neither encoded hard case permits error at most $1/1000$,
since fixing ignored inputs can preserve or improve agreement.

In the incidence case first fix ignored inputs by averaging. Then
take the address cofactors separately for each name as in §4. Pins
can be left as constants in lists, with duplicate constants simplified
in AND/OR. A parity can absorb a constant, integer statistics can
keep the original ranges, and monomial restriction cannot increase
sparsity. The expanded $q^6,\lambda_q^4$ caps cover the original
$m^4,\lambda_m^2$ because $m/q$ is bounded. Since
$a_j(m)/a_j(q)\to1$ and $m/q$ is bounded, choose $c,\delta$ small
enough to fit **both** weak caps, with slack for floors. The weak
program may choose the row of the putative single approximator, so
mixed calls between different rows never arise. Taking
$\eta=\min(1/1000,\gamma/32)$ proves the result at every large $m$.
All fixed constants are part of one machine. No advice string selects
a successful length or a case.

The same proof allows any *fixed* polynomial table/range cap and
fixed polylogarithmic sparsity exponent, by increasing the slack
exponents, the binary simulation exponent and then $G$ if needed.
Below we only require $m^5,\lambda_m^3$, already covered by the
displayed $q^6,\lambda_q^4,u^{12}$ bounds.


## 6. Attack 6 · push agreement and lower the uniform clock

**An XOR tradeoff.** A weak predictor of an XOR need not give a
near-perfect predictor of a single block by fixing the others.
Here is the quantitative repair. Use the §5 language with the slightly
larger $m^5,\lambda_m^3$ specifications. Write $f$ for its sign on
$L$ bits. For a desired error above random guessing
$0<\epsilon<1/2$, take
\[
 k=\lceil (2/\eta)\log(2/\epsilon)\rceil,\quad
 \rho=\epsilon\eta/4,\qquad R=\lceil\rho^{-2}\rceil .
\]
Extra rounding upward in $k$ is harmless. On $m$ bits take
$L=\lfloor m/k\rfloor$, XOR the $k$ independent blocks of length
$L$ and ignore any suffix. Orient the sign so agreement equals
$(1+\text{correlation})/2$.

If a sign circuit $C$ has correlation at least $2\epsilon$ after
fixing the suffix favorably, consider all restrictions to any single
block with all other blocks fixed. In the real Hilbert space with
uniform expectation, start at $h=0$. Take $h$ to be the orthogonal
projection of $f$ onto the span of the sections collected so far.
If a section $g$ has $|\langle f-h,g\rangle|>\rho$, add it and
reproject. The squared residual falls by more than $\rho^2$,
since even optimizing only along $g$ gives that gain. Thus at most
$R$ sections are used. Suppose no threshold of that many sections
has classification error at most $\eta$. In particular sign of the
final $h$, with a fixed tie rule, errs on more than $\eta$ of inputs.
Then $\|f-h\|_2^2>\eta$ and
$\mathbb E|h|\le\sqrt{1-\eta}\le1-\eta/2$ by orthogonality.
Telescope the product of $k$ copies of $f$ to the product of $k$
copies of $h$. Conditioning all but the changed block turns $C$
into a section. The absolute correlation is at most
\[
    (1-\eta/2)^k+\rho\sum_{j=0}^{k-1}(1-\eta/2)^j
        \le\epsilon/2+2\rho/\eta=\epsilon .
\]
This contradicts the assumed $2\epsilon$. The unrestricted real
coefficients in this proof cause no cheap threshold gate assumption.
On the finite sign cube perturb the bias to implement the tie rule
and rescale to margin one. A minimum-norm solution of these linear
inequalities belongs to the span of its tight normals, since otherwise
a small step removing the orthogonal component preserves all constraints
and decreases norm. A basis of tight normals gives an invertible Gram
system with integral entries of magnitude at most $R+1$. Cramer's rule
and clearing the positive determinant give integer weights of
$O((R+1)\log(R+2))$ bits. Addition and comparison cost
$\operatorname{poly}(R)$ ordinary binary gates.

Consequently $R$ copies of the approximator plus this polynomial
overhead must exceed the §5 gate or budget cap at $L$. Restrictions
and concatenation preserve each row, adding budgets, and for
$k=O(\log\log m)$ the enlarged local specifications cover the original
ones. Since $a_j(L)/a_j(m)\to1$, sufficiently small constants times
\[
               \frac{m a_j(m)}{k R},\qquad \frac{m}{k R}           \tag{5}
\]
are simultaneously excluded at agreement $1/2+\epsilon$ or better.
This works for fixed rational $\epsilon$ and, for instance, for
$\epsilon=\lceil\log m\rceil^{-a}$ with fixed rational $0<a<1/4$.
Use an integer upper bound on $k$ by rounding $\log\lceil\log m\rceil$
and rational constants upwards. This gives the claimed divisor and
agreement strictly below $1/2+(\log m)^{-a}$. The total evaluation
time is $k2^{O(L)}$ with polynomially many SAT queries. The independent
blocks cost a factor $k$ in length. No vanishing advantage is claimed
at the undivided caps.

**Lower time.** Separately take one §5 table on
$L=\lfloor m/\lceil\lambda_m^b\rceil\rfloor$ inputs, ignoring the
suffix. An approximator can be restricted by averaging. Again
$m^4\le L^5$, $\lambda_m^2\le\lambda_L^3$ eventually, and
$a_j(L)/a_j(m)\to1$. This proves the time/size statement in the
opening. It is an upper bound on the uniform resources, with no
assumption that the corresponding time classes are distinct.

**Where the route stops.** For the compiler used here the loss from
direct padding is sharp up to constants. If a scale $u$ pays for
$2^{\Theta(u)}$ work and proves protection through $\Theta(u a_j(u))$
gates, ignoring a suffix yields a superlinear *certified* cap precisely
when $m=o(u a_j(u))$. Polynomial time by this clock requires
$u=O(\log m)$, and even quasipolynomial time requires only
$u\le(\log m)^{O(1)}$ as the affordable range. Either leaves a
polylogarithmic cap. A function ignoring all but $u$ inputs can be
approximated on its original domain by fixing any ignored inputs
optimally, and any small circuit on that domain extends for free.
There is no gain hidden in the restriction step. This says nothing
about other reductions. Even a polynomial-time SAT-oracle computation
would still require an oracle-removal argument for NP.

Here is a more local diagnostic for (4). If the certified time includes
$2^{A s/\sqrt{\log s}}$ and one keeps the same linear seed dilation,
an affordable exponent $O(u)$ implies $s=O(u\sqrt{\log u})$
by eventual monotonicity, and the analogous U inversion loses
$\log\log u$. For $s=2^{\rho u}$ the displayed **upper-bound formula**
has exponent $\Omega(2^{\rho u}/\sqrt u)$, so cannot certify the
clock in CGGM Theorem 7.1. These inversions apply only to the stated
sufficient bounds. A faster implementation could escape them.

### Audit against the local predecessors

I used the reports at the revisions recorded in HISTORY.md and kept
their machine assumptions separate.

* **34A** (2f9134aadcdb, §§1–3, 5.2) prices a sign by $23242/28433$
  per free-XOR multiplication, cyclic equations by $18193/20000$
  and a translated pair by $399797/400000$ per original product.
  Even the single rate times $u\sqrt{\log u}$ exceeds a linear exponent
  eventually. The special $2/3$ bound uses multiplicative depth two
  and shared masks. The three possibly different names of a clause need
  not be translated copies. The identity $2ab=a+b-(a\oplus b)$
  can lower query arity with auxiliaries but cannot confer shared
  masks. Our statistics share actual signals and are enforced exactly.
* **36C** (a293ed526c44, §§1–4, 7) excludes six simultaneous SAT
  time/space pairs on a uniform RAM. Its local checkpoint optimization
  is $\min_r\max(e+r,d-r)=(d+e)/2$ for $0\le e\le d$.
  [Williams, Theorem 1.1, Corollary 1.4 and §5](https://arxiv.org/pdf/2502.17779)
  give deterministic multitape time $t\ge n$ in
  $O(\sqrt{t\log t})$ space and a $2^{\sqrt s\,\operatorname{polylog}s}$
  branching-program upper bound for fan-in-bounded circuits of size
  $s\ge n$. There is no simultaneous time-$t$ promise or general
  adaptive RAM simulation at that cost. Even keeping time for free,
  replacing $e$ by $d/2$ gives $3d/4$, worse than $d/2$ at $e=0$.
  For $t=2^{\Theta(u)}$ the configuration-count clock from the space
  guarantee alone is doubly exponential. The counter already has
  polynomial workspace. In the opaque chain of 36C, restored scratch
  still has to access the same charged entries.
* **37C** (61bb9533d334, §§1–2) uses an inductive set containing the
  initial state, closed across all segments, with a rejecting final
  slice. Giving such a set a succinct interpreter is extra structure.
  Here the analogue is a circuit for an honest tableau proof. It is
  either obtained by short search or its absence yields a hard
  encoded table. In particular a malicious proof cannot select just
  favorable reachable states. The grid equations test initialization,
  propagation and termination.
* **38C** (4adf0bc6b30a, §§5–6) leaves the first message at
  $3(1.80194)/4=1.351455$ on its tested scale. Removing coins cannot
  make that fit below one. We use no NW/Williams–Xi feedback. Pairwise
  independent seeds amplify a *local* polynomial test and the counter
  evaluates the entire clause expectation. All guessed strings, including
  the circuit descriptions, are paid for before the universal check.

The genuine unresolved task for this route is a faster uniform way to
locate the accepting boundary and certify its consequences at much
smaller scale, or a much wider counting regime with an efficient
selection procedure. No lower bound on the intrinsic cost of that
search follows from these calculations.

## Reproduction

Run from this directory with CPU 3 available.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 3 python3 -W error -B probe_seam40m.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 3 python3 -O -W error -B probe_seam40m.py)
~~~

The tests are small exact arithmetic checks, including bad witnesses,
signed cancellation, the common statistic and precision bills, and
finite versions of the line, diagonal and correlation arguments.
The verifier is a mathematical construction. The probe does not execute
the external asymptotic tensor contractor or build its enormous hard tables.
