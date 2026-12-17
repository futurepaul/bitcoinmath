# Seam 38C · Hard checkpoints as randomness for Merlin and Arthur

Stage 1 research note. [Exact arithmetic and finite tests](probe_seam38c.py).

## 0. Result and limits

Write $c=1.80194$ and let $S$ mean uniform deterministic RAM CNF-SAT
in time $n^{c+o(1)}$ and work space $n^{o(1)}$. All logs are binary.
Here is my **unconditional disjunction**. Either $S$ fails, or **all**
of the following hold. Bounds are for all sufficiently large sizes.

* There is a uniform deterministic generator of $N$ bits with seed
  length at most $1.605\log N$ such that for **every nondeterministic**
  fan-in-two circuit $D$ of size $N$,
  \[
       \Pr[D(G(U))=1]\le \Pr[D(U_N)=1]+1/20.                 \tag{1}
  \]
  Acceptance means that *some* witness works. For deterministic tests
  the error is two-sided. There is also a generator with **two-sided**
  error $1/20$ for the nondeterministic tests with seed at most
  $2.251\log N$. The first generator prints its whole list in time
  $N^{5.211}$ and space $N^{1.6046+o(1)}$ on a write-only output model.
  Its individual bits can instead be computed in time $N^{6.211}$
  and space $N^{o(1)}$. Its entire ordered list can be **certified**
  in nondeterministic time $N^{2.892}$, with no accepting branch
  producing any other list. The three algorithms are different.
* With $\lfloor N^{.5548}\rfloor$ output bits, (1) holds with seed
  at most $1.2475\log N$, print time $N^{4.050}$ and certification
  time $N^{2.248}$. The test size is still $N$.
* A single list with seed at most $.4454\log N$ fools a class of
  two-stage tests. They can use $N^{.445}$ bits of nonuniform data,
  preprocess in time $N^{.55}$, then run for $N$ steps in subpolynomial
  space on a **short** retained input. See §5 for the precise interface.
  It gives a simulation of the corresponding promise-MA computations
  in nondeterministic time $N^{.8026}$ and deterministic time
  $N^{1.4463}$ with $N^{o(1)}$ work space, including ordinary
  read-once coins in the small-space phase. Here $N$ is the verifier
  clock, possibly much larger than the input length.

The first two items also hold for fixed RAM tests with $N$ bits of
data, $N$-step time and indexed access to the coins, including an
$N$-bit nondeterministic guess. Sizes and clocks can absorb fixed
polylog factors. The samplers do not take the test as input.
The numerical result I propose is the joint tradeoff, especially
(1) and its single-valued certificate under the same SAT alternative.
I make no priority claim. I do **not** get an unrestricted SAT
improvement or a better general MA/AM time exponent than Chen–Tell
under their assumptions. Even ordinary SAT simulations are serious
competition for the *decision* corollaries (§6).

**Provenance matters.** §2 uses the literal language of Seam 37C,
including a direct long-output construction in §4. The faster rows
use the **same encoding and clocks with an enlarged diagonal test**.
The added resource is a disposable nondeterministic computation that
checks *existence* of every needed preimage. The retained string stores the test, a hash, tags and auxiliary
data. An adversarial challenge can then supply arbitrary
preimages to check a local error. This avoids assuming that deterministic
circuit hardness implies hardness against single-valued nondeterminism.
It also avoids requiring a single-valued decoder to be total on forged
advice. The proof below gives the diagonal extension explicitly.

## 1. Common resource calculation

Use the Seam 37C log-word RAM model with polynomial addresses, fixed
instructions simulable in polylog time and space, indexed read-only
input, and all writable memory charged. Sparse work memory, clocks,
malformed data and configuration caps are handled as in 37C §§1–2.
We use the following parameters throughout.

| parameter | value | unit |
|---|---:|---|
| $p$ | .554956 | retained certificate exponent |
| $L_0$ | .554957 | final list scale |
| $d,r$ | 1.246958, .554983 | segment, number of segments |
| $\tau$ | .554991 | hard input length per scale bit |
| $\lambda,z,\eta$ | .99993, 3.247, $10^{-13}$ | circuit, evaluation, prediction advantage |
| $H$ | $10^6$ | grid dimension |

Let $T=2^m$. Temporarily use exponents in $T$. With $j=40$ and $l=35$ set
\[
 v_1=2,\quad v_{i+1}=1+v_i/c,\quad v=v_j,\quad a=v/c^2,\qquad
 W_0=v,\quad W_{i+1}=1+aW_i,\quad W=W_l .
\]
Thus $caL_0>.6920181060$, $WaL_0>1.2469595669$ and $cL_0<1$.

Here is the schedule used in this note. A deterministic small-space
tail of exponent $u$ under a guess of width at most $X$ can be split
by guessing a list of states at width $X$, then challenging one
segment. For a universal top use the complement. Popping the selector
by locally generated RAM Cook–Levin and $S$ yields tail exponent
$c\max(X,u-X)$. This accounts for the parent data. Forty iterations
at $X$ reduce $vX$ to $cX$ by the recursion for $v_i$. For a short
starting input one can handle $W_iX$. Push the list at $X$, recurse
on the short selector at $aX$ for $W_{i-1}aX$, pop it at cost
$c\max(X,caX)=vX$, then use the forty iterations. At depth zero
use just the iterations. The surviving outer polarity can be chosen
either way, so **either sign** of a short-input deterministic replay
has a nondeterministic test costing $cX$ when its length fits $WX$.
Here and below this is exponent accounting with strict slack at use.

In particular the following modification of 37C Rule I is valid.

1. Guess a string $\pi$ of length exponent at most $p$. Perform an
   additional **existential** test on this data of time exponent
   strictly less than 1. Discard all its work and extra choices.
2. A **refutation** of the remaining condition can use nondeterministic
   work of exponent at most $.692$, followed by one signed short-input
   replay of exponent $d$. The first part may guess long strings.
   It passes only short data to the replay.
3. The resulting predicate is in nondeterministic time of exponent
   strictly less than 1. Indeed run the nested construction on the
   replay at $X=aL_0$. Refutation now takes at most $caL_0$ in ideal
   exponents. Pop by SAT, complement and apply the flat iterations
   at $L_0$ to $c^2aL_0=vL_0$. Leave the existential standing.
   The work in step 1 is added once and never forms part of a
   retained input. A disjunction of types of refutation costs the
   maximum. Additional short replays can also be tested in the
   first part of step 2 if the sum of their **nondeterministic**
   checking times fits there.

For clarity, the computations produced in step 3 take $\pi$ and
the local instance seed as read-only data. Their extra existential
choices need have no dependence on any discarded data except through
$\pi$. Thus the two existential computations can be run in sequence.
Trying to use only step 2 when a needed preimage might not exist
would be unsound.

All schedules are finite. At positive work exponent $e$, a list
of width $x$ buys $T^{x-e}$ checkpoints and a selector keeps at
least $e$ for the states. The nested descent has a positive minimum
scale. Maxima, sums, products by fixed clocks and the finite sequence
of pops are continuous. Choose fixed sufficiently small rational caps
and clock slack for every strict inequality, then take $m$ large.
In particular a call with running time $T^{u+o(1)}$ can be charged
$T^{u+\delta}$ for any fixed $\delta>0$. No shrinking slack depending
on the actual input is needed. Use dyadic ceilings, polynomial address
bounds and stuttering at ordinary halts. Overflow and malformed
states give a separate absorbing failure. The actual computations
eventually fit. No resource guarantee on an arbitrary guessed
configuration is inferred from the SAT hypothesis.

### 1.1 Why the extension produces a hard language

Here are details to specify the dependence on the earlier argument.
On one local formula $F_m$ the solver's run is cut into $2^{rm+O(1)}$
segments of $2^{dm+O(1)}$ steps. Each padded state has
$w=2^{\lceil\sigma m\rceil}$ bits for sufficiently small fixed
$\sigma>0$. The intended decoded list starts at the actual initial
state, ends in rejection and has correct transitions. These assertions
are sound by induction since $d+r>c$ and the real run fits its cap.
With a deterministic decoder, an error is certified by an endpoint
or neighboring states and one signed replay as above.

Keep the original deterministic invariant test, including a clocked
universal interpreter, and permit also the tests in §§4–5. They will each be sound
for rejection of **any** proposed locally generated instance,
including on arbitrary malicious data. As in 37C §2.2, fix the
finite menu first. A clocked nondeterministic program $V$ receives
a short self-delimiting program $e$ in a length-$T$ virtual input
padded with zeros. It interprets $e$ on $(e,m)$ as a local formula
generator, imposing $2^{\lceil\sqrt m\rceil}$ steps per request and
length at most $T2^{\lceil\sqrt m\rceil}$ with harmless defaults.
It tests for a passing rejection proof of any allowed kind, with
a $T$-step global cutoff. For the intended input the strict time
bounds make this cutoff inactive on every branch at large $m$.

Take $e_*$ to be the local Cook–Levin bit program for this now fixed
$V$ on the padded input specified by its *argument* $e$. It generates
the syntax in time polynomial in $m$ per bit, with a regular padded
layout of length $T\operatorname{poly}(m)$. Set $e=e_*$ to obtain
$F_m$. No execution of $V$ is needed to write a bit of the reduction.
Consequently satisfiability of $F_m$ is equivalent to existence of
a passing rejection proof, which implies unsatisfiability. Both
events are false for every sufficiently large $m$. Adding tests
can change $F_m$, hence the distinction between the old and enlarged
languages. This uses the local completeness result of Williams [W],
including RAM memory consistency, at every pop.

### 1.2 Encoding, local recovery and batch certification

For $k$ bits put $m=\lfloor k/\tau\rfloor$, $u=\lfloor k/(H+1)\rfloor$,
$q=2^u$. Use the actual 37C §7 Reed–Muller/Hadamard encoding. Pack
the checkpoint bits, followed by zeros, on a grid with side
$2^{\lfloor(1-10^{-5})u\rfloor}$ over $\mathbb F_q$. Extend by tensor
interpolation and output the binary inner product of the extension
value with the last field-sized argument. Ignore unused bits. Call
the table $f_k$. Its individual bits take time $2^{zk}$ and space
$2^{o(k)}$ by streaming the real run and accumulating Lagrange
weights. A padded state can be streamed. Stop simulating after halt.
The exponents before rounding are bounded by
$c/\tau,(r+\sigma)/\tau+1/(H+1),3/(H+1)$.

We use the **query algorithm** in the recovery statement. From any bit oracle with agreement
at least $1/2+2^{-\eta k}$ a polynomial-length fixed auxiliary
string permits deterministic recovery of every grid bit at cost
\[
   2^{\ell k+o(k)}(1+\text{cost per oracle answer}),\qquad
   \ell=20/(H+1).                                            \tag{2}
\]
For reference, 37C §§7.2–7.3 list Hadamard characters with correlation
at least $\epsilon=2^{-\lceil\eta k\rceil}$, giving at most
$\epsilon^{-2}$ entries per point and a correct entry at an
$\epsilon$ fraction of points. On random quadratic curves through
the requested point, pairwise independence gives many correct
lists. Weighted bivariate interpolation with weights
$1,2H2^{\lfloor(1-10^{-5})u\rfloor}$ and degree
$\lfloor\epsilon(q-1)/4\rfloor$ covers the true polynomial with
high probability since $10^{-5}/(H+1)>4\eta$. A supplied correct
random anchor and coefficient lifting select it even with repeated
factors. The curve is fixed by the target, a random quadratic
coefficient and that anchor position and point. The same auxiliary
data for $8k+1$ trials suffice by majority and a union bound over
the grid. Interpolation, enumeration and lifting fit $q^{20}$
per trial including queries. Fix ignored bits by averaging.
Use a clocked deterministic algorithm with defaults on **all**
oracle replies and auxiliary strings. Multiply by $w$ for whole
states. This last tiny charge is inside the strict margins.
The probe checks the grid rates and 37C numerical hypotheses.
This application uses the proved recovery lemma of 37C as input.

There are two further ways to obtain **all** of $f_k$.

* Store the cuts in one real run, then use even separate direct
  interpolation for every bit. This takes time at most
  $2^{(z+o(1))k}$ since $2+1/(H+1)<z$, and space $2^{k+o(k)}$.
* Guess the cuts and all table bits. Refute a wrong transition by
  one replay, or a wrong table entry by one direct interpolation
  from the guessed cuts. Use §1 at scale $X=1.00001$ **in units
  of $k$** for the outer flat iterations and $aX$ for the nested
  part. Retained width is $1+o(1)$, interpolation fits $1+\ell$,
  replay costs $d/\tau<WaX$. The resulting nondeterministic bound
  is $cX=1.8019580194<1.802$. An accepting branch exists and every
  such branch gives exactly the true table. No small-space claim
  for this verifier is intended.

These batch bounds hold for both versions of the diagonal.

## 2. Escalation 1 · Literal NW, then shorten the output

Use $k=\lceil\kappa\log N\rceil$, with integer rounding immaterial.
All exponents from now on are in $N$ unless stated otherwise.
For fixed rational powers these roundings use integer comparisons
after clearing denominators. We measure a seed coefficient $s$
as $s\log N+o(\log N)$ bits and a time or space exponent $t$
as an upper bound $N^{t+o(1)}$ unless a strict bound is given.
The tests may supply $N$ and $k$ as $O(\log N)$ extra bits in
the diagonal. Hardwire the index of the fixed test program or
use the clocked universal machine.

Take $f=\lfloor k/2500\rfloor$ disjoint **pairs** among $k+f$
positions. For each output keep one position of every pair
according to a codeword and all unpaired positions. This gives
sets of size $k$ with intersections at most $k-f/5$. Here is one
uniform code for all the uses below. Let $t=\lceil\log f\rceil$,
$s=\lfloor f/(16t)\rfloor$. Evaluate polynomials of degree below
$\lfloor s/8\rfloor$ on $s$ distinct points of $\mathbb F_{2^t}$.
Encode symbols by distinct binary words of length $16t$ with
distance at least $4t$, then pad to $f$. Greedy selection in
lexicographic order is polynomial in $k$, since the volume bound
uses $H_2(1/4)<7/8$. Distance is at least $(7/8)(16ts)/4>f/5$
eventually. There are enough words whenever the output exponent
$\beta$ satisfies $\beta/\kappa<1/(2500\cdot256)$.

Output the hard bit at each indexed restriction. If a deterministic
test distinguishes with error $\epsilon_0$, switch one bit at a
time from uniform to generated. Fix an index, suffix, seed outside
the target set, polarity and trial bit to obtain a predictor with
advantage at least $\epsilon_0/N^\beta$ up to rounding. Indeed,
on a fair trial bit keep it when the signed test accepts, else
flip it. The excess agreement is the signed hybrid difference.
Earlier bits are functions of at most $k-f/5$ free positions and
can be supplied by lookup tables. For circuits, their total gate
cost has exponent at most $.99992\kappa+\beta$ with polynomial
factors in $k$. Include the test itself. Thus for constant error
it suffices that
\[
 \max(1,.99992\kappa+\beta)<\lambda\kappa,\qquad
 \beta<\eta\kappa .                                         \tag{3}
\]
The seed coefficient is $1.0004\kappa$, per-bit time exponent
$z\kappa$, streaming all strings costs $1.0004\kappa+\beta+z\kappa$,
and the bit algorithm uses $N^{o(1)}$ space. A test that needs an
indexed string must store it or recompute requested bits.

| output exponent | $\kappa$ | seed coefficient | per bit | streaming all bits |
|---:|---:|---:|---:|---:|
|1|$2\cdot10^{13}$|20008000000000|64940000000000|84948000000001|
|$10^{-14}$|1.0001|1.00050004|3.2473247|$<4.248$|

The first line is a polynomial PRG using just the stated hardness
and single-bit evaluator. Using §1.2 as well, computing the table
once gives dominant evaluation exponent $z\kappa$, with space
exponent $\kappa$.
The hybrid **sufficient** condition at full output asks for
$\kappa>10^{13}$ with strict slack. The second line nearly saturates
the seed length at much smaller output. Neither line gives the
desired general feedback. IW already has its average-case starting
point here. A generic worst-case-to-PRG result with unspecified
polynomial losses, including an Umans-style optimal-up-to-powers
result, does not certify the tiny exponent slack needed in §6.
We next remove the $N^{-\beta}$ hybrid requirement on the hard bit.

## 3. Escalation 2 · A short-seed sampler with explicit constants

Use the Chen–Tell block-and-hash construction [CT], with the roles
of extractor and local list recovery separated. The following
auxiliary sampler gives concrete coefficients without assigning a
numerical value to a hidden constant in a seeded-extractor theorem.
This section is information-theoretic. It adapts the block-source
argument of [DMOZ], the polynomial lines of [TZS] and Trevisan's
hybrid. The parameters below account for the losses in the seed coefficient.

Let $b,g,\rho,\beta$ be fixed rationals, $e=b-g$, satisfying
\[
 0<g<\rho,\qquad e>b/2,\qquad 2\rho<e,\qquad e-\rho>\beta>0 .
                                                               \tag{4}
\]
Take $M=2^{\lceil b\log N\rceil}$, $K=\lfloor N^e\rfloor$,
$R_0=2^{\lceil\rho\log N\rceil}$. There is a uniform sampler
\[
 E:\{0,1\}^M\times\{0,1\}^{(b+\rho+o(1))\log N}
                 \longrightarrow \{0,1\}^{\lfloor N^\beta\rfloor}
\]
with the following property. For any Boolean set on the output
domain, fewer than $2^K$ inputs $x$ have sample mean greater than
its density plus $1/100$, and the same holds below the density
minus $1/100$. One sample takes $N^{b+o(1)}$ time and at most that
much space. **One specified bit** also takes $N^{b+o(1)}$ time,
with $N^{o(1)}$ work space and at most $N^{b+o(1)}$ indexed reads
of $x$. The distribution is obtained from unbiased binary seeds.

It suffices to extract to error $o(1)$ on every uniform source on
$2^K$ inputs. Otherwise take a flat source on exceptional inputs
of a single sign. We give the details of such extraction.

### 3.1 A block by polynomial evaluation

Split $x$ into $R_0$ equal padded blocks of field symbols. Interpret
corresponding symbols as coefficients of polynomials of degree
below $R_0$. Evaluate all at the same uniform field point $i$,
forming a string $B_i(x)$ of length $N^{b-\rho+o(1)}$. The binary
field has size between $R_0\log N$ and $2R_0\log N$ up to rounding.
Its description can be found by trial division in time
$R_0^{3/2+o(1)}<N^b$ and polylog space. Any $R_0$ different blocks
recover $x$.

For each $i$ call a value heavy if its probability exceeds
$2^{-K/(2R_0)}$. The number of $x$ with heavy values at at least
$R_0$ indices is at most
$2^{O(R_0\log N)+K/2}$ by specifying these indices and their heavy
values. Thus a random $(x,i)$ hits a heavy value with probability
$o(1)$. For all but $o(1)$ of indices, after discarding $o(1)$
mass, $B_i$ has min-entropy at least $K/(2R_0)-1$. This follows
by Markov with the square root of the average bad mass.
In the other direction, even conditioning on $i,B_i$ leaves
min-entropy at least $K/2$ in $x$ except with probability
$2^{N^{b-\rho+o(1)}-K/2}$, by counting possible values of $B_i$.
Here $b-\rho<e$ is essential.

### 3.2 Extract an auxiliary seed from the same source

We need $O(\log^2 N)$ bits with seed length $\log M+O(\log\log N)$
from min-entropy $K/2$. We spell out a lines argument to ensure
uniform local evaluation. Write $h=\lceil\log M\rceil$. Encode
$x$ as coefficients of a bivariate polynomial $P_x$ of individual
degrees below $D_0=\lceil\sqrt M\rceil$ over a prime field of
size $Q$ between $D_0 h^{100}$ and $2D_0 h^{100}$ for large $M$.
Bertrand's theorem and trial division suffice, in time
$M^{3/4+o(1)}$. Sample a uniform point $(s,t)$ and a common inner
coordinate $j$. Output at step $i$ the bit
$C(P_x(s+i,t))_j$ for consecutive $i$ from 1 through the requested
length. Use $O(\log\log M)$ extra bits for modular sampling of
each prime-field coordinate, with a sufficiently large constant,
giving $o(1)$ variation from exact uniformity.

For the inner code of a binary word $v$, take the binary dot product
of a random field vector with the polynomial whose coefficients are
the bits of $v$ evaluated at a random field point. Here the vector
is a binary representation of a field element. The two elements
together index a bit. For different words of length $l$ the absolute
sign correlation is at most $l/|\mathbb F|$, by the root bound.
Use a binary field of size between $h^{16}$ and $2h^{16}$ here.
For unit sign vectors with pairwise inner product at most $\mu$,
at most $1/(\theta^2-\mu)$ can have correlation at least
$\theta>\sqrt\mu$ with one word. Square the sum of the correlations
and apply Cauchy–Schwarz to the sum of the vectors. In particular
the inner list at correlation $h^{-5}$ has size $O(h^{10})$.

If statistical error exceeds $1/h$ for the ideal seeds, a fixed
hybrid predictor, supplied the seed and previous bits, has
correlation at least $h^{-4}$ on average for large $h$. This
uses the fair trial of §2 with a fixed suffix, polarity, position
and trial. Thus at least an inverse-polynomial fraction in $h$
of source words have correlation at least $h^{-4}/2$ over the
seed. For such a word, at at least an $h^{-5}$ fraction of target
points, the true value is in the inner list obtained by running
the predictor on all $j$ with the true previous values.

Take lines $(a t+b'+i,t)$ indexed by consecutive shifts $i$, with
$a,b'$ uniform. On each line the points indexed by different
$t$ have pairwise independent **first coordinates**, with the
second coordinate fixed to the index. Thus the expected fraction
of good points is the plane density and the variance is at most
$1/Q$. By Chebyshev and a union bound over $D_0$ target lines,
some choice makes every one good at fraction at least
$\alpha=h^{-5}/2$. Supply the preceding $O(h^2)$ parallel lines
as polynomials. Each new line now has all the point lists needed
for reconstruction.

There are only $\operatorname{poly}(h)$ possible polynomials of
degree below $2D_0$ agreeing with these lists at fraction $\alpha$.
Indeed represent each by its normalized graph indicator on
(point,value) pairs. Their pairwise inner products are at most
$2D_0/Q$, while correlation with the normalized list indicator is
at least $\alpha/\sqrt{O(h^{10})}$. Apply the same vector bound.
Supply the rank in this finite list for each successive line.
Decoding here need not be efficient. The $D_0$ reconstructed lines
determine $P_x$ by interpolation in its first variable for each
$t$. Counting descriptions gives at most
$2^{M^{1/2+o(1)}}$ such words, contradicting min-entropy $K/2$
and (4). This proves the auxiliary extraction. Evaluation uses
only polylog many scans of $x$ and polylog work space.

### 3.3 Use that seed on the block

With an independent $O(\log^2 N)$-bit seed, a Trevisan extractor
on a block of length $L'=N^{b-\rho+o(1)}$ suffices. Use the
same dot-product polynomial code, now with binary field size
at least $N^{b-\rho+2\beta+2}$ and at most a fixed polynomial in
$N$. For this larger field use a tower of quadratic extensions,
doubling dimension until the required size is reached. Over a binary
field choose an element of absolute trace 1 by testing basis vectors
and adjoin a root of $X^2+X+a$ for that element $a$. Trace is a
nonzero linear map by its polynomial degree, and the image of
$z^2+z$ is its kernel by counting. These operations on logarithmic
bit lengths take polylog time and space by recursive arithmetic.
This convention is also available for other fields where exact
dimension is immaterial.

For index length $l'=O(\log N)$ use sets of size $l'$ on a square
of side a binary field size between $l'$ and $2l'$ up to rounding.
Take graphs restricted to $l'$ argument points of distinct
polynomials of degree $O(\log N/\log\log N)$, enough to index
all output bits. Pairwise intersections are $o(\log N)$.
A distinguishing gap $1/\log N$ again gives a hybrid predictor.
For at least $N^{-\beta-o(1)}$ mass of blocks its correlation
on a uniform code coordinate is at least $1/(N^\beta\log^2 N)$
after fixing outside seed bits. Store those bits and all previous
restricted tables in $N^{\beta+o(1)}$ bits. For fixed data the
vector bound leaves only polynomially many block candidates since
$L'/|\mathbb F|\ll N^{-2\beta}/\log^4 N$. This contradicts
min-entropy $K/(2R_0)-1$ by (4). The predictor depends on the
source but is shared for the counting argument.

Generate the auxiliary seed of §3.2 on $x$ independently of the
choice of $i$, using fresh seed bits. Condition on $(i,B_i)$
to replace it by a uniform seed at cost $o(1)$ in variation, then
apply this block extraction and §3.1. This proves the sampler claim.
The seed for $i$ costs $\rho\log N+o(\log N)$ and the remaining
seed costs $b\log N+o(\log N)$.

One output bit needs a scan computing the block polynomial at one
point, forming successive block coefficients directly from $x$.
To generate **all** output bits of one sample within the same
exponent, store the block and evaluate its polynomial on the
requested field points by a product and remainder tree [MP].
There are $N^{\beta+o(1)}$ such points. Polynomial arithmetic over
these binary extension fields can use quasi-linear bit complexity.
For example convert once to a simple basis by taking a generator
of the last quadratic extension (all proper subfields lie inside
the preceding one), then use binary bivariate convolution with
coefficient spacing and integer multiplication, and reduce the
field coefficients. Fast monic division follows by reversed
series inversion with precision doubling. The logarithmically
many tree levels fit $N^{b+o(1)}$ time and space. This batch
argument is unnecessary for the bit-space bound.

## 4. Escalations 3 and 4 · Hash inversion and a split verification

Cut the actual $2^k$-bit table into consecutive blocks of length
$M$ from §3, with $k=\lceil\kappa\log N\rceil$ and $\kappa>b$.
The generator chooses a uniform block and applies $E$ with a fresh
seed. No hash function or diagonal witness occurs in its evaluation.
Its seed coefficient is
\[
                  \kappa-b+b+\rho=\kappa+\rho.                \tag{5}
\]

Suppose (1) fails. Write $p_D$ for the true acceptance probability.
Mark blocks whose sample mean is above a fixed dyadic threshold
between $p_D+.01$ and $p_D+.02$. Such a threshold of constant
description length exists in the failure case. More than $.03$
of the blocks are marked, counting multiplicity, and the set
$\mathcal B$ of **all** $M$-bit strings meeting the same test
has cardinality below $2^K$ by §3. There is a binary Toeplitz
hash to $2K+2$ bits injective on $\mathcal B$. Each nonzero
difference has uniform image, by exposing successive fresh
diagonals at its first nonzero position. Use the union bound.
Keep the hash seed, mark mask, marked tags in a fixed-slot array,
test and data, threshold, and one bit. Their combined exponent is
\[
                 P_0=\max(1,b,\kappa-g).                     \tag{6}
\]
The last bit is a constant answer chosen to agree on at least
half of the unmarked positions. Inverting a marked tag **within**
$\mathcal B$ now gives a predictor of advantage above $.015$.
The argument never assumes an efficient way to find the marks,
threshold or collision-free hash.

One preimage relation guesses a block, checks its tag and proves
it meets the threshold by enumerating the sampler seeds and showing
enough successes. A nondeterministic circuit or RAM can have a
different witnessed success on each seed. Check a subset with
an explicit bit mask and witnesses, or visit the seeds in order
and decide nondeterministically which successes to claim. False
successes cannot be claimed. For deterministic tests this also
works on their complements, giving two-sided error. To handle
both signs for **nondeterministic** tests, one option is to decide
each trial by local Cook–Levin and $S$ before counting. That is
the last row below.

Use $v_0=1$ for the ordinary upper test and $v_0=c$ for the
per-trial SAT option. Generating a sample costs exponent $b$
and evaluating a trial costs $v_0$. In the latter option supply
the already generated coin string as indexed input. The full
relation costs
\[
       J=b+\rho+\max(b,v_0).                                \tag{7}
\]
Even direct binary matrix-vector multiplication for the hash fits.
To reduce this relation to SAT, copy just the selected tag and
the test and hash data. **Do not** include the whole advice array
as input to the reduction. A fixed RAM interpreter can look up a
tag before making such a call. It can also evaluate encoded
fan-in-two circuits in quasilinear time. Invalid encodings have
fixed defaults.

### 4.1 Literal table, two cost levels

First use $S$ to answer whether a preimage satisfying the relation
exists with the requested bit equal to 1. An actual marked tag
has a unique block, so this suffices. A single such decision costs
exponent $cJ$. There is no expensive search for an entire satisfying
assignment.

* **Circuit-only line.** To use only the quoted 37C circuit
  conclusion, multiplex the tag with $\kappa-g+o(1)$ gate exponent
  once. Unroll the solver. Its writable memory costs subpolynomial
  overhead per step by parallel comparison on a sparse list.
  For local formula bits use the regular Cook–Levin layout and
  allow a full multiplexer on indexed instance data **at each
  step**, costing exponent $\max(1,b)$ per step. This is enough
  for arbitrary fixed test descriptions, including the hash.
  Index and clock arithmetic costs polylog factors. Thus
  $\max(P_0,cJ+\max(1,b))<\lambda\kappa$ suffices to contradict
  the original hardness. This line needs no new capability in
  the diagonal menu.
* **Old-guard line.** For the 37C version allowing a clocked
  universal deterministic interpreter in Rule I, use it to run
  the above lookup and SAT decision on a RAM. Equations (2) and
  (6) suffice if $P_0<p\kappa/\tau$ and
  $cJ+\ell\kappa<.69\kappa/\tau$. This gives exactly the two
  adjacent decoded states required by that rule. The interpreter
  and fixed algorithm have ordinary short descriptions. If just
  the abstract circuit theorem is taken as given, use the first
  line or explicitly include this interpreter when making $V$.

A SAT decision at each lookup is wasteful. Dropping that decision
and guessing an inverse in a universal check has a logical defect.
A malicious tag could have no inverse at all, so **every** challenge
requiring that inverse would be vacuous.

### 4.2 Faster version with the enlarged menu

In the initial existential phase, loop over **all marked slots**,
guess a preimage with a passing relation proof for each, check it
and discard it. Charge
\[
                     E_0=\kappa-b+J .                       \tag{8}
\]
Keep only (6) and the auxiliary data for (2). The second phase
refutes the assertion that every reconstruction gives the required
endpoints and transitions. For the chosen endpoint or pair of
states it guesses all answers needed by (2), including complete
valid relation proofs for every use of a marked slot. Simulate
adaptive requests in order. It tries to exhibit an erroneous
endpoint or a transition mismatch by the signed replay.

On forged advice the first phase ensures the sets of possible
answers are nonempty. Fix **any** valid preimage for each marked
slot. The resulting deterministic oracle and decoder give a single
list. Every local simulation using that choice is among the tested
ones. If no refutation exists this list proves rejection. This
argument does not require checking hash injectivity on a forged
set, or even requiring different occurrences of a slot to be
consistent during a refutation. Conversely for the advice from
a distinguisher each marked slot has a unique preimage block, so
all valid answers agree. Equation (2) gives the true states and
the first phase has a successful branch. Thus the diagonal of
§1 forbids this distinguisher.

Writing $s=\kappa/\tau$, the sufficient strict tests are
\[
       P_0<ps,\qquad E_0<s,\qquad J+\ell\kappa<.692s .         \tag{9}
\]
The small additional factor for state width is absorbed by slack.
The larger local budget $.692$ uses the explicit capacity in §1.
The first phase can exceed $cL_0s$ as long as it stays below
$s$. All machine types, lengths and arrays are clocked and
checked against the row before use. For each $m$ one can guess
$k,N$ in $O(m)$ bits, check the rounding relations and reject
invalid parameters. This lets the contradiction cover every
sufficiently large $N$, including many sizes mapping to the
same $m$.

This is a restricted easy-witness argument. An efficiently guessable
list of inverses can be **much longer** than the descriptor that
survives to the universal check. Neither a small circuit producing
the inverses nor totality of an arbitrary guessed program follows
from $S$.

### 4.3 Exact numerical rows

The upper guarantee applies to nondeterministic tests in every row.
The last row uses per-trial SAT and also gives the lower guarantee.
Every row gives both signs for deterministic tests.

| version | $\kappa$ | $\beta$ | $b$ | $g$ | $\rho$ | $J$ | $E_0$ when used |
|---|---:|---:|---:|---:|---:|---:|---:|
| circuit-only |4.62|1|1.00072|.00035|.00036|2.00180| — |
| old guard |2.91|1|1.00044|.00020|.00021|2.00109| — |
| upper |1.6046|1|1.00026|.00012|.00013|2.00065|2.60499|
| medium |1.2473|.5548|.55500|.00009|.00010|1.55510|2.24740|
| both |2.25|1|1.00036|.00016|.00017|2.80247|4.05211|

In the medium row the narrow margin $2.24740<1.2473/.554991$
matters. Taking $\kappa$ close to 1 just because the output is
short would miss the disposable work. For the upper row the
post-decoding guard charge is below $2.000683$, while the allowed
$.692s$ exceeds $2.000722$.

| version | seed coefficient up to $o(1)$ | print time exponent $z\kappa$ | strict NT list bound |
|---|---:|---:|---:|
| circuit-only |4.62036|15.00114|8.326|
| old guard |2.91021|9.44877|5.244|
| upper |1.60473|5.2101362|2.892|
| medium |1.24740|4.0499831|2.248|
| both |2.25017|7.30575|4.055|

The printing column suppresses $o(1)$. Use §1.2 once, then enumerate
seeds at exponent $\kappa+\rho+b$. Work space is
$N^{\kappa+o(1)}$. For certification charge
$\max(1.802\kappa,\kappa+\rho+\max(1,b))$ including a scan with
one ordinary test or guessed witness per string. It is safe to
write the whole list on a write-only tape and require an accepting
halt, or compare to a supplied list. The deterministic single-bit
alternative costs $z\kappa+b$ by answering each indexed table
read in §3 from scratch. For the upper row this is $6.2103962$
and even streaming all bits separately fits $N^{8.816}$ with
subpolynomial space. Do not infer small space for a test that
stores or repeatedly accesses these strings.

### 4.4 What this buys for AM, MA and BPP

For MA guess the witness once and take a majority over the list
for that fixed witness. The guarantee holds simultaneously for
all choices. For BPP omit the witness. The upper row gives a
deterministic BPP simulation in $N^{5.211}$ time with the batch
space bound. Its list is reusable across tests, including
adaptive choices. Given the verified table, another such test
costs less than $N^{2.606}$ including sample generation.

In AM, Merlin moves after the coins. Merely guessing responses to
the list in the upper row could lose completeness. For ordinary
two-sided AM first amplify by $O(\log\log N)$ independent repetitions
and majority to completeness at least $2/3$ and soundness at most
$1/(100t)$ for $t=\lceil 10\log N\rceil$. A certificate for an
accepting majority supplies the corresponding replies. Guess
$t$ shifts of the amplified coin string. Use the test that accepts
if **some** shift admits acceptance. On a no instance its uniform
density is at most $1/100$ for each choice of shifts. By (1) no
choice can cover the list. On a yes instance independent shifts
miss a given list entry with probability at most $3^{-t}$, so
some shifts cover the entire list. Guess a successful shift and
response at each entry. This proves the nondeterministic simulation
with the last column's upper-row cost. It uses only logarithmically
many shifts because coverage is required just on a polynomial list.
For the medium row the same argument works at its smaller coin budget.
Use a polylog enlargement of the clock parameter for the extra coins
and data. The strict bounds absorb it. When measuring a verifier
clock take it at least the encoded input length for these general
statements. The next result changes this balance.

## 5. Escalation 5 · Pay for each verifier as a signed replay

There is a different way to exploit the short-retained-input rule.
It works even when the running time of a test is **larger** than
the hard function's circuit bound. The distinction here is between
data needed to *assemble* the trial and data actually needed during
the long computation.

Let $N$ be a supplied clock parameter. A test has a fixed program
and at most $N^{.445}$ bits of input, advice and first message in
total. On $\lfloor N^{10^{-14}}\rfloor$ indexed random bits it
performs deterministic preprocessing of time $N^{.55}$ with space
up to its time. It passes only a short string to a deterministic
small-space suffix. Allow time $N^{1.00001}$ in the suffix.
For the precise uniform caps take the retained string and suffix
work to have at most $N^\delta$ bits for a sufficiently small fixed
$\delta>0$. The proof also allows any subpolynomial version. The
suffix does not get the old data or coin array for free. The claim
is simultaneous for all data of a fixed program at large enough
sizes. One can fix a universal clocked program with the control
code for the suffix included in the short data.

Take $\kappa=.4452$ and the NW design of §2 on the enlarged
diagonal language. Then the generator has seed coefficient
$.44537808$ and error at most $1/20$. The advantage test in (3) holds, but $1<\lambda\kappa$ fails. Here is the replacement.

A distinguishing test gives the same hybrid tables as before.
The total retained exponent including the original test data is
\[
 \max(.445,.99992\kappa+10^{-14}) < p\,\kappa/\tau .
\]
For any requested prediction, compute the restricted lookups
and preprocess in the first part of a refutation. Guess the result
of the short-input suffix, **proving that sign nondeterministically**
by §1. The prefix data do not survive into this subcomputation.
Use these predictions in (2) and check the actual endpoint or
transition as usual. Either sign is verifiable, so honest
simulations exist and false signs cannot be used in a successful
refutation. No nondeterministic behavior of the suffix itself is
allowed. On arbitrary guessed descriptors, clock every component
and define defaults, including a fixed output on excess space.
This gives a deterministic decoded list for soundness.

Specifically, put $s=\kappa/\tau$, $Y=aL_0s$. For each suffix
use the nested schedule at $.9999Y$. The real inequalities are
\[
 \begin{split}
 1.00001 &< W(.9999Y),\\
 \max(.55,c\cdot .9999Y)+\ell\kappa &< cY,\qquad
 ds<WY .
 \end{split}
\]
Thus even **all** of the queried suffix proofs fit in the
refutation before the final signed replay. The polynomial
factors and the tiny padded state width fit by strictness.
This challenge uses the full $caL_0$ capacity of §1. For general RAMs we lack the short input **and** small space
required of the suffix. An arbitrary
size-$N$ circuit may need all its gates throughout.

### 5.1 Actual simulations and work space

One bit costs exponent $1.4455644$ in subpolynomial space.
A direct enumeration generating all trial bits separately costs
exponent below $1.891$ including the tests. With the batch table
the time is below $N^{1.446}$, since both $z\kappa$ and
$.44537808+1.00001$ are below $1.446$. The table uses space
exponent $.4452$. Preprocessing or an indexed coin array can
increase the space in either implementation.

For the sharper small-space **decision** result, use a single
nondeterministic certificate.

* Guess the input's MA witness if present, the genuine hard table
  and cuts, and a vector of claimed test results, one per seed.
  Check its majority. The vector has length exponent $.44537808$.
* Refute a bad cut or table entry as in §1.2, or choose a seed
  and refute its claimed bit. Compute this trial's coin array
  directly from the guessed table and run preprocessing once.
  The only long step is a signed short-input suffix.
* Use the flat scale $X=.4454$ and nested scale $aX$. The
  retained exponent is strictly below $X$. The local work
  fits $caX$ since it costs at most $.55$ up to vanishing losses.
  Both $d\kappa/\tau$ and $1.00001$ fit $WaX$. This time there
  is no need to prove a suffix inside the reconstruction of
  other bits. There is just one refutation type per challenge.

The cost is $cX=.802584076<.8026$ in ideal exponents. Apply
one final SAT call to the nondeterministic decision to get
$c\cdot.8026=1.446237044<1.4463$ and work space $N^{o(1)}$.
All reductions have local access to the original input and the
clock, which can be supplied in binary. Time bounds here are in
$N$, not necessarily the physical input length. For example one
may take a fixed polynomial clock in the ordinary input length
with that length at most $N^{.445}$ after allowing room for a
message. No sublinear algorithm reading arbitrary linear-size
inputs is being claimed.

### 5.2 Read-once random bits

The suffix can itself be a time-$N$, subpolynomial-space machine
reading up to $N$ fresh random bits, with the initial message
fixed before the coins. First reduce its coins in the style of
Nisan [N]. Here are the parameters so the change of randomness
model is explicit.

Cap the work memory with a sufficiently small fixed positive
exponent. Take block length $B$ a power of two of order $N^\nu$,
with the work exponent sufficiently smaller than $\nu$, and
$\nu<10^{-14}$ sufficiently small relative to all the finite
schedule slacks. At block boundaries the number of states $U$
satisfies $\log U=o(B)$, including clocks and addresses. Pad with
ignored coins to a power of two blocks, at most $2N$ blocks.
Use a uniform $B$-bit block $x$ and one independent pairwise
independent hash $h_i$ per tree height. Recursively expand a node
of height $i$ on $x$ to two children on $x,h_i(x)$. Use a binary
Toeplitz matrix and independent offset, so the seed costs
$O(B\log N)$ bits. A requested block can be regenerated in
$O(B^2\log N)$ word operations and $O(B\log N)$ space.

For a fixed interval and fixed lower hashes let $A(x),D(x)$
be the two deterministic transition matrices of its children.
In an entry of the product averaged over $x$, the intermediate
state for each $x$ is determined. The sampled indicators using
$h_i(x)$ are pairwise independent as $x$ varies, with expectation
giving the entry of $(\mathbb E A)(\mathbb E D)$. The expected
absolute error of that entry is at most $2^{-B/2}$. Even summing
over all $U^2$ entries and all internal nodes gives $o(1)$.
Indeed maximum row-sum norm error under multiplication of
stochastic matrices adds, and linearity of expectation needs no
independence among the intervals. This proves the required
averaged error without treating arbitrary rereads as fresh coins.

Pass the seed as short data. If preprocessing also needs random
bits, use disjoint bits of the small outer array, reserving, for
example, half for each purpose. The total seed fits that array,
and the extra regeneration time fits $N^{1.00001}$, even recomputing
a block at each step. Choose $\nu$ and the work cap small enough
for the short-input schedule by continuity. The cap can reject
on overflow. It is eventually inactive on the stated machines.
This gives the §5.1 decision bounds for read-once small-space BPP
on short inputs and for the stated MA interface. The fixed cap and hash
seed may use a small **positive** space exponent internally.
It is the final SAT simulation that restores subpolynomial space.

## 6. Escalation 6 · Feed the rules back and compare to direct SAT

### 6.1 Why the intended contradiction still fails

At $c=1.80194$ the limiting replay capacity of the 37C schedule
at outer scale $1/c$ is $D_* =1/[c(c(c-1)-1)]$. Literal lists
have a deficit
\[
 c-1/c-D_*=\frac{c^3-c^2-2c+1}{c(c-1)-1}>.0000210474 .
\]
The cubic brackets $2\cos(\pi/7)$ between $1.8019377358$ and
$1.8019377359$ by the usual seventh cyclotomic substitution.
The sign is for this schedule. The general two-rule limitation
is [BW]. The new rules above exploit a structural hypothesis on
the test or descriptor.

At time $T^c$ the common message and verifier exponent in the
advertised Williams–Xi small-input MA limit [WX] is $3c/4=1.351455$.
Even a free perfect coin eliminator leaving that message intact
exceeds the entire $T$ budget. The advertised coin range near
$2c\log T$ bits makes direct padded enumeration expensive.
The PRGs really do handle the quantifier order for a sufficiently
small verifier. They have no way here to make a full-sized proof
fit the retained scale $L_0$. In §5 the input-to-clock exponent
must be at most $.445$ before preprocessing, and the long suffix
must lose access to the proof. A full-budget WX message has
exponent 1 in its own verifier clock. Rescaling the subroutine
does not change this ratio. Nor does the §5 SAT decision rule
speed up an ordinary deterministic tail of the same length.
The NT shortcut $.8026$ is weaker there than the existing
short-input deterministic replay rule, whose limiting ratio
in this schedule is $c/W_\infty$, with $W_\infty=1/(1-a_\infty)$
and $a_\infty=1/[c(c-1)]$.

Two quantitative checks help locate the barrier.

* With the literal averaging theorem even removing hybrid loss
  leaves the charged direct bit algorithm at $z/\lambda>3$
  in the scale of a size-one-exponent test. If instead the
  verifier is routed to a short replay as in §5, the limiting
  constraint using the displayed $d$ is $\kappa\ge\tau/d$ and
  the corresponding charged bit cost $z\tau/d>1$. These are
  costs of the specified constructions. They do not lower-bound
  all implementations of the functions.
* For full output in §§3–4 relax the hash, sampler and decoding
  losses to zero. Still $b\ge1$ for this sampler, and (7)–(9)
  require
  \[
    \kappa\ \ge\ \max\left\{
      \frac{\tau(1+v_0)}{caL_0},\frac{v_0\tau}{1-\tau}
      \right\}.
  \]
  The floors exceed $1.603978$ for upper tests and $2.247281$
  for per-trial SAT. The upper row is close to this *local*
  floor. Even for much shorter output, (8) charges at least
  $\kappa+1$ when $v_0=1$, forcing $\kappa>1.247$.
  The latter restriction comes from totality, independently
  of seed quality.

No oracle lower bound for arbitrary derandomizers follows.
In particular, [CT, Theorem 1.1] asks for a useful property with
fast nondeterministic recognition and hardness against fast
advice-taking single-valued nondeterministic computations. The
deterministic variant also needs fast table printing. Here the
$1.802$ recognition exponent for the singleton property is small
enough for a quadratic budget, but the $3.247$ printing budget
is too large for that target.
Conversely the sparse relation proof only covers the particular
block reconstruction with a joint existence check. It does
not establish those general machine lower bounds. No one-way
function or batch hardness on every samplable distribution is
assumed or derived.

### 6.2 A competing direct bound

A simple comparison prevents misreading the $2.892$ NT column
as a record decision bound. For time-$N$ AM use the same amplified
acceptance predicate and cover **all** $2^{r'}$ strings of
$r'=N^{1+o(1)}$ coins.
Use $t=\Theta(r')$ shifts and amplify first to soundness
$1/(100t)$ with $O(\log N)$ repetitions. To avoid circular
parameters one can amplify to $N^{-3}$ first, pad the coin
length to at least $N$, then take $t=10r'$. For no instances
even arbitrary shifts cannot cover by a union bound.

For yes instances a walk specifies the shifts in quasilinear
length. Start uniformly on the binary cube of dimension $r'$.
Add a fresh low-bias vector with coordinates
$\operatorname{Tr}(y x^j)$, $0\le j<r'$, for uniform $x,y$ in
a binary field of size at least $16r'$, of logarithmic dimension.
By the polynomial root bound every nontrivial Fourier eigenvalue
has magnitude at most $1/16$. For any fixed coin string, the
bad shifts have density at most $1/3$. With $P$ their diagonal
projection and $M_0$ the transition operator,
$\|P M_0 P\|\le 1/3+1/16$ by splitting off the constant projection.
Thus the miss probability is at most $(1/3+1/16)^{t-1}$.
A union bound covers the entire cube with some walk.
A selected shift is computable in quasilinear time. Sum the
generating functions $y/(1-xZ)$ over the prefix by a balanced
fraction tree, expand through $Z^{r'-1}$ by power series division
and take traces. The arithmetic justification is the same as §3.3.

Consequently the test has a quasilinear
$\exists\text{ walk}\ \forall\text{ coins}\ \exists\text{ shift, replies}$
form. For MA put the single message first as well. Pop twice by
$S$ to a deterministic small-space tail $c^2$ under the initial
guess. Since $c^2<v\cdot1.446$, the flat iterations yield NT time
exponent $c\cdot1.446<2.606$. This comparison does not produce
one reusable list for every test. At the short-input end, directly
applying a shift cover to a tiny seed followed by signed replays
can likewise give strong decision bounds. The useful extra
conclusion of §§4–5 is an **input-independent**, simultaneously
valid generator with the stated access and verification costs.
It does not certify a new unrestricted decision frontier.

## 7. Sources, reproducibility and scope

The input manuscript was Seam 37C, *SAT solvers must resist
succinct proofs of their own runs*, §§1–2 and 7, in the separate
37C checkout. It is absent from this branch's parent. The
numerical inputs and the precise lemma used are restated above.
The other references are given by bibliographic identifiers
to keep links repository-relative.

* [W] Ryan Williams, *Alternation-Trading Proofs, Linear Programming,
  and Lower Bounds*, ACM ToCT 5 (2013), Theorem 3.1 and
  Lemmas 3.3–3.4, DOI 10.1145/2493246.2493249.
* [BW] Samuel Buss and Ryan Williams, *Limits on Alternation-Trading
  Proofs for Time-Space Lower Bounds*, Computational Complexity 24
  (2015), Theorem 5.5, DOI 10.1007/s00037-015-0104-9.
* [N] Noam Nisan, *Pseudorandom Generators for Space-Bounded
  Computation*, Combinatorica 12 (1992). Also Nisan and Wigderson,
  *Hardness vs Randomness*, JCSS 49 (1994), and Impagliazzo and
  Wigderson, *P = BPP if E Requires Exponential Circuits*, STOC 1997.
  See also Christopher Umans, *Pseudo-random generators for all
  hardnesses*, JCSS 67 (2003).
* [CT] Lijie Chen and Roei Tell, *When Arthur has Neither Random
  Coins nor Time to Spare*, ECCC TR22-057, §§2–5, especially
  Proposition 4.1 and Theorems 1.1–1.2. See also Chen's thesis,
  §§13.2 and 13.4. For the separate heuristic setting see Ball,
  Chen and Tell, *Towards Free Lunch Derandomization from Necessary
  Assumptions (And OWFs)*, CCC 2025, DOI 10.4230/LIPIcs.CCC.2025.31.
* [DMOZ] Dean Doron, Dana Moshkovitz, Justin Oh and David Zuckerman,
  *Nearly Optimal Pseudorandomness From Hardness*, ECCC TR19-099,
  revision 3, §7. [TZS] Amnon Ta-Shma, David Zuckerman and
  Shmuel Safra, *Extractors from Reed-Muller codes*, JCSS 72
  (2006), §§3–4, DOI 10.1016/j.jcss.2005.05.010. See also
  Luca Trevisan, *Extractors and Pseudorandom Generators*, JACM
  48 (2001), and Sudan, Trevisan and Vadhan, *Pseudorandom
  Generators without the XOR Lemma*, JCSS 62 (2001).
* [MP] David Harvey, *Counting points on hyperelliptic curves
  over finite fields*, PCMI lecture notes, Proposition 2.4.4
  on fast multipoint evaluation.
* [WX] Ryan Williams and Z. Xi, *Short Non-Interactive Proofs for
  Time-Space Computations*, public Prove2Me statement of Theorem
  3.1, submission digest
  184c2f9522603d3000d830b74e947faca2587c65e827363ee8d4113befd9f230.
  Only the proposed parameter budget enters the comparison.

Run in this directory.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -W error -B probe_seam38c.py)
~~~

The probe uses integers and fractions. It runs the finite recurrences
and checks every row, 4,680 hybrid cases, 228 Toeplitz differences,
128 tiny split-verification cases (12 false positives if existence
is omitted), 1,960 finite shift covers and 89 pairs of line indices.
These tests check arithmetic and finite identities. They neither
execute exponential truth tables nor formalize the machine proofs.
