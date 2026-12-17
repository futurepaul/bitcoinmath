# Seam 41M · How many bits must the circuit search select?

Stage 1 research report. All logs are binary. The [probe](probe_seam41m.py)
checks finite identities. The asymptotic statements below use the external
theorems identified in the proofs. No formal verification or priority claim.

## Result and limit

**Theorem A.** There is one advice-free language $F$ and there are positive
rational constants $c,\delta,\eta$ such that for **every sufficiently large**
$m$, every circuit in either row has uniform error **greater** than $\eta$
against $F_m$. Depth and fanout are unrestricted.

| Row | Noninput gate cap | Shared statistics budget |
|---|---:|---:|
| B, binary | $c m\sqrt{\log m}$ | $\delta m$ |
| U, also unbounded AND/OR and sparse cubics | $c m\sqrt{\log m}/\log\log m$ | $\delta m$ |

Both rows include arbitrary explicit lookup tables as in 40M. Put
$\lambda=\lceil\log(m+2)\rceil$. The following resource bounds hold.
Each line permits its own language. The first language handles the two
full rows simultaneously.

| Circuits to exclude | $D(m)$ |
|---|---:|
| Full B and U | $m^5\sqrt\lambda$ |
| Both original Wu–Wang bases simultaneously | $m^2\lambda/(\log\lambda)^2$ |
| Original binary plus budgeted XOR and symmetric alone | $m^2\sqrt\lambda$ |
| Arbitrary binary basis alone | $m\lambda^{3/2}$ |

* A single uniform deterministic $2^{O(m)}$-time predicate on $O(D(m))$
  bits defines a nonempty set of records for each large $m$. **Its least
  record specifies the entire hard truth table** in another $2^{O(m)}$
  deterministic steps. The predicate depends on length alone besides the
  record. No oracle occurs inside it.
* Thus $O(D(m))$ adaptive SAT answers suffice for the whole table.
  Alternatively for any integer block width $1\le b\le m$ one needs
  $O(\lceil D(m)/b\rceil)$ batches of at most $2^b$ parallel SAT questions
  each. Query lengths and total time are $2^{O(m)}$. For instance, the
  binary-only version uses $O(\log^{3/2}m)$ batches at $b=m$.
* A single simultaneous competition with $O(D(m))$ bits per player and a
  deterministic $2^{O(m)}$-time judge selects the table. Either player can
  force it with the **same** record. This is a restricted single-valued
  symmetric computation. One can also enumerate the records without
  oracles in polynomial space and time $2^{O(D(m))}$.
* For any **fixed** rational $0<\epsilon<1/2$, one can instead exclude
  agreement $\ge1/2+\epsilon$ at the same orders of gates, budget and
  resources (§5). Constants and language may depend on $\epsilon$.

The gain over 40M (commit `35efc042bf08`, §§3–6) is a bound in terms of
the description length of a **constant number of target circuits**. In
particular the exponent no longer pays for general circuits for the
source and proof, a separate circuit for every proof-of-proximity bit,
or the polynomial blowups of the proof compiler. The construction below
works directly with an explicit index, a noisy proof circuit and a single
circuit for all clause occurrences. The original 40M bound was an
unspecified polynomial in $m$ with a large exponent in its proof.

**The strict class target remains open here.** In particular
$\mathsf E^{\mathsf{NP}}\subseteq\mathsf S_2\mathsf E$, so symmetric
competition alone cannot establish the requested lowering. We prove
no separation among these uniform classes. We do not obtain one batch
of ordinary SAT questions, $O(\log m)$ SAT answers,
$\mathsf{NE}\cap\mathsf{coNE}$, nondeterministic quasipolynomial time
(NQP), or NP for these bounds.

**Theorem B (§6)** gives a sharp obstruction to collapsing the remaining
search by treating its verifier as a black box. With a $g$-bit chain,
even **one bit** of the boundary can require $g$ adaptive yes/no answers,
or $\prod_j(1+q_j)\ge2^g$ with $q_j$ parallel questions in round $j$.
The questions themselves may use nondeterminism and both positive and
negative oracle probes. Witnesses can be unique and reveal their
successors. This is a statement about the interface, with an explicit
probe budget. It leaves open use of the actual circuit syntax.

**Theorem C (§6)** turns this into a single-oracle, advice-free,
a.e. average-case separation for encoding the selected boundary.
For polynomially bounded $g=\omega(m)$ as specified there, $g$
adaptive relativized NP answers suffice, but even $(1-\xi)g$ answers
for fixed $0<\xi<1$ or $o(g/m)$ exponential-width rounds fail at
agreement $1/2+2^{-\lfloor m/5\rfloor}$, even with logarithmic advice
for the competing machines. This does not put the unrelativized hard language
in a smaller class.

### Conventions

All gates have one Boolean output. Inputs and constants are free, wires
may be signed, and COPY, NOT and arbitrary binary Boolean gates are allowed.
In U also allow AND/OR of distinct signed wires and $\mathbb F_2$
polynomials with at most $\lambda^2$ squarefree monomials, degree at most
three, on unsigned signals including a possible constant monomial.
A signal is a constant, input or earlier gate output.

Each parity statistic of a subset of signals with optional constant costs
one. An integer statistic sums signed Boolean wires with nonnegative
integer weights of total $1\le d\le m^4$, costs $\lceil\log(d+1)\rceil$,
and has at most $m^4$ occurrences. Signed here means a bit or its complement.
A lookup is one gate with an arbitrary Boolean table on a sublist of
statistics, with product of range sizes at most $m^4$. Its sources must
all precede it. Statistics are only used by lookups and charged once
across the circuit. Cost is summed globally. This gives the full rows.

In the original Wu–Wang B row allow arbitrary XORs at cost one and
other symmetric gates on $d$ distinct signed wires at $\log(d+1)$, with
no other extensions. Rounding the positive costs up loses at most a
factor two, which we absorb into the constant. The original U row has
only AND/OR, binary XOR and unary gates, without statistics. Exact counts
in the proof can use the full models for either restriction.

The table of $D$ follows by explicit encoding. With $s=O(m\sqrt\lambda)$
gates there are $O(m+s)$ signals and $O(m)$ statistics. Merge repeated
terms of the same sign. A weight vector uses $O((m+s)\lambda)$ bits,
a parity just a mask. Each lookup takes $m^4$ table bits at most, plus
a list of at most $4\log m$ indices. U masks use $O(m+s)$ bits per gate,
and sparse cubics use $O(\lambda^3)$ bits per gate. In original B there
are $O(m)$ exceptional gates with masks and symmetric tables of length
$O(m+s)$ each. In original U use $O((m+s)^2)$ bits at its own smaller
cap. The original U bill eventually dominates the original B bill,
since $\sqrt\lambda/(\log\lambda)^2\to\infty$. Binary gates alone
take $O(s\lambda)$ bits. Fixed-width fields,
padded slots and validity tests suffice throughout.

## 1. Attack 1 · Competing transcripts and the class order

Define $\mathsf S_2\mathsf E$ with a deterministic exponential-time
predicate and two strings of length at most $2^{O(m)}$. For a yes input
some first string forces output 1 against all second strings. For a no
input some second string forces output 0 against all first strings.

Consider **any** deterministic exponential-time machine with a SAT
oracle. Pad its answer stream with dummy unsatisfiable queries to a fixed
exponential bound. A player supplies an answer stream and satisfying
assignments for claimed yes answers. Replay its computation and reject
malformed submissions or false yes claims. The all-no stream is feasible.
The genuine stream is the lexicographically greatest feasible stream,
since a larger feasible stream would first diverge by correctly witnessing
a genuine no. Pick the larger valid stream and output its decision, with
a fixed default if both are invalid. A true transcript wins from either
side. Total length and verification time are still single exponential.
This proves the inclusion above. Limiting the judge to **polynomial**
messages changes the resource accounting. Theorem A obtains this plus
a total order with a deterministic record verifier.

[Li, Theorems 1.1–1.2, Corollaries 1.3–1.4 and Lemma 4.2](https://arxiv.org/pdf/2310.17762)
already gives advice-free a.e. worst-case hardness at $2^m/m$ in
$\mathsf S_2\mathsf E$, also in $\mathsf{ZPE}^{\mathsf{NP}}$ and
$\Sigma_2\mathsf E\cap\Pi_2\mathsf E$. Li compares succinct partial
tree histories, locating a discrepancy when one history is correct.
The symmetric algorithm for avoidance works at every size. Its
near-maximum scale already dwarfs polynomial gate budgets. Even constant
average error at our scales in the ordinary symmetric class follows by
encoding Li's table using §3 and fixing decoding coins by a union bound.
Indeed these gate sets have polynomial binary simulations, and a polynomial
number of copies and field operations still has polynomial size. The
encoding can be evaluated by competing on the whole original truth table,
attaching one forcing pair of strategies per input, and running the
symmetric predicate on all inputs. Only singly exponential time and
message length are required. This observation gives no short messages.

[Wu–Wang, Theorems 1, 2, 6 and 8](https://arxiv.org/pdf/2611.02560)
give the two original gate orders in advice-free $\mathsf E^{\mathsf{NP}}$,
worst case **infinitely often**. Their hierarchy transfer can use
exponentially many prefix queries. [Cruz, §§3–5 and Theorems 1 and 4,
revised November 25](https://raw.githubusercontent.com/SeniorMars/ai-research/main/02-almost-everywhere-circuit-lower-bounds/almost-everywhere-circuit-lower-bounds.pdf)
gets every large length in the same class for binary gates from sparse
SAT and for binary plus unbounded AND/OR from exact counting at the
respective rates. His chain uses a short description, then selects an
accepting **table** with up to $2^m+1$ further queries. His Theorem 5
is a disjunction about E and fast two-sided nondeterministic simulation.
It does not place the hard table in that intersection. We use the
root-and-successor argument of [Chen–Lyu–Williams, §4, Theorem 4.6](https://eccc.weizmann.ac.il/report/2020/150/),
as in Cruz and 40M. Their general average-case transfer in §6 pays
polynomial size losses that matter at these gate budgets.

## 2. Attack 2 · Exact checking with the full gate lists

The following proof states the counting input explicitly because a
generic conversion of a lookup or a dense gate to binary gates would
lose the claimed rates. Write $a_B(x)=\sqrt{\log x}$ and
$a_U(x)=\sqrt{\log x}/\log\log x$ for large $x$.

**Counting lemma.** On $N$ inputs plus gates in total, with statistics
cost $b=O(N)$ and polynomial local range, list and table bounds, one
can count output ones uniformly in polynomial space and time
\[
                    2^{2b+O(N/a_j(N))}.                         \tag{1}
\]
The hidden constant is uniform at fixed polynomial bounds and fixed
upper bound on $b/N$. We retain all declared inputs. Up to three
circuits on common inputs of the same row can be conjoined at the
sum of their costs plus constant gates. A parity of the inputs can
also be built with $O(N)$ binary gates.

We import [Wu–Wang, Theorem 4 and Appendix A](https://arxiv.org/pdf/2611.02560#page=5).
A bipartite Boolean tensor network with $O(s)$ wires, polynomial
description, polynomially many vertices, degree at most
$\lceil s^{9/10}\rceil$ and local entries computable in polynomial
space and time $2^{O(s^{9/10})}$ can be contracted in polynomial space
and time $2^{O(s/\sqrt{\log s})}$ over
$R=(\mathbb Z/2^p)[U]/(f)$ for $p=O(s)$ and a monic binary lift of an
irreducible polynomial of degree $O(\log s)$. Contraction means summing
the product of local entries over Boolean edge labels.

Give each ordinary gate an output variable. Enumerate statistic values,
pinning lookup outputs accordingly. Enforce every chosen integer value
$t$ of $h$ by extracting $[Z^t] Z^h$. The monomial factors into unary
weights, even for complements. Use $d+1$ interpolation points distinct
modulo 2. The Vandermonde determinant is a unit because every difference
is invertible modulo 2 and inverses lift by a finite geometric series
in the nilpotent ideal $(2)$. Choose the field size above the largest
range by trial division for irreducibles in polynomial time. Interpret
$0^0=1$. For each parity of specified value $v$ insert
$1+(-1)^{h+v}$ with constant absorbed. This is twice its indicator and
a sum of two products of unary weights. With $r$ parity statistics
use $p=N+r+1$. There are at most $2^b$ tuples and at most $2^b$ terms
per tuple. After summation, the constant coordinate is the ordinary
count times $2^r$, strictly below $2^p$ by uniqueness of gate outputs.
Divide the recovered integer by $2^r$.

For B make each remaining relation of arity at most three a tensor.
Use equality trees for repeated variables and subdivide edges by
equality for bipartiteness. Attach unary weights once and sum isolated
variables directly. This costs $O(N)$ wires of bounded local degree.

For U encode $y=\bigwedge_i l_i$ by $y\Rightarrow l_i$ and the clause
$y\vee\bigvee_i\neg l_i$, and use complementation for OR. For a long
clause add a bit $z$ of weight $(-1)^z$ with binary constraints
$z\Rightarrow\neg l$ for every clause literal $l$. Summing it gives
the clause indicator. The system has $v=O(N)$ bits including selectors,
possibly quadratically many binary clauses, and $O(N)$ sparse equations
of degree at most three over $\mathbb F_2$, including output pins.
The following compression of the binary clauses must hold pointwise
because the weights can be negative.

1. Normalize, propagate units and branch on a signed literal having
   at least $L=\lceil\log(v+2)\rceil^2$ distinct neighboring variables.
   Falsifying it fixes at least $L$ neighbors unless inconsistent.
   Choosing the positions of at most $v/L+1$ such steps in paths of
   length at most $v+1$ gives $2^{O(v\log L/L+\log v)}$ nodes. At a
   leaf at most $M=O(vL)$ binary clauses remain. Keep pins separately.
2. For $M>0$ use the [OpenAI sparse-check lemma, §6, Lemma 6.1](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/main_full_version.tex)
   with $B_0=\lceil M/v\rceil$, $\mu=1+\lfloor\log M\rfloor$ and
   $P=20000B_0^2\mu^2$. It constructs at most $3v$ parity checks of
   weight at most $320000B_0^2\mu^3$ on $M$ bits, whose nonzero kernel
   vectors have weight at least $M/P$, in polynomial space and
   $2^{\operatorname{polylog}v}$ time. Apply them to the vector of
   binary clause violations. Add $3v$ greedy rows. Enumerate all $P$
   independent draws of clause indices with replacement and independent
   coefficient bits. A surviving nonzero vector is hit with probability
   $\ge1-(1-1/P)^P>1/2$ and then rejected with probability $1/2$.
   Minimize the **unweighted** surviving count on all $v$ bits using
   only the parity rows. True solutions survive every choice. The
   spurious count therefore drops by a factor at most $3/4$ per row
   and ends below one since $2^v(3/4)^{3v}=(27/32)^v$. The trials cost
   at most $3v(2M)^P$ sparse counts, with **$p_{\rm greedy}=v+1$**
   even when selectors make $v>N$. This is distinct from the outer
   scaled-count precision. For $M=0$ skip the rows. Restore pins,
   remaining equations and unary weights only after compression.
3. To count $a=O(N)$ sparse parity equations, let $I$ be the total
   number of variable-row incidences. Each row uses polylogarithmically
   many monomials of degree $\le k=3$. Enumerate and fix variables of
   incidence above $\lceil\max(1,I/N)\rceil\lceil\sqrt{\log N}\rceil$,
   at most $N/\sqrt{\log N}$ variables. Extract their unary factors.
   For monomials $M_i$ in a row the integer zero-parity indicator is
   \[
             1+\sum_{S\ne\varnothing}(-1)^{|S|}2^{|S|-1}
                              \prod_{i\in S}M_i .
   \]
   Expand $(1+\prod_i(1-2M_i))/2$ over the integers before reduction.
   Multilinearize separately within each row. A term with $j$ selected
   monomials across rows has valuation at least $j-a$, so only subsets
   of at most $K=k(a+p)$ incidences matter modulo $2^p$. A row's
   coefficient on subset $S$ is obtained by summing its indicator at
   $1_T$ times $(-1)^{|S|-|T|}$ over $T\subseteq S$ by inclusion-exclusion.
4. Split rows and variables separately into $J=\lceil N^{1/4}\rceil$
   balanced groups. For each group pair with $I_{ij}$ incidences
   enumerate selected counts $d_{ij}$ of total at most $K$. There are
   at most $(K+1)^{J^2}$ arrays. Encode each pair's subset by its
   binomial rank on $\lceil\log\binom{I_{ij}}{d_{ij}}\rceil$ wires,
   giving invalid ranks weight zero. Unranking uses binomial prefix
   counts. The wires total at most $J^2+\log\binom{I+K}{K}=
   O(N\log\log N)$. Degrees are $O(N^{3/4}\operatorname{polylog}N)$
   by the incidence bounds. Row vertices multiply row coefficients.
   Variable vertices multiply $w_x(1)$ when selected anywhere and
   $w_x(0)+w_x(1)$ otherwise. This sums each monomial with shared bits
   correctly. Local time is $2^{\operatorname{polylog}N}$ in polynomial
   space. Contract with $s=\Theta(N\log\log N)$ and sum over the
   arrays, pins and branches. Empty groups or zero-wire factors just
   contribute scalars. All overheads fit (1) and can be streamed.

This proves the counting lemma. Only here do we need the fast contraction
and sparse-check inputs.

## 3. Attack 3 · A noisy circuit in place of an exact proof

This section and §4 prove the short-record claim. The starting point
is the low-degree computation check in 40M §3. For related encodings
see [Ren–Williams, §3.2](https://arxiv.org/pdf/2607.09963#page=12).
The first attempt, substituting an approximator for every proof read,
fails because even one wrong address can occur on every seed.
We first protect the table and then share decoder coins across reads.

### A local test for a fixed interpreter

At scale $u$ consider a fixed nondeterministic one-tape machine on
explicit inputs of length $\le u^8$, with a clock $2^{O(u)}$.
There is a uniformly constructible verifier of size polynomial in $u$
using $O(u)$ random bits, proof addresses of $O(u)$ bits, and
polynomially many nonadaptive Boolean reads. An accepting computation
gives an honest table accepted everywhere. If none exists, every table
is rejected on at least half the seeds. Given a specified accepting
run, its table is constructible in $2^{O(u)}$ time. The constants
depend only on the fixed machine and its clock.

Here are details. Make the head return to the origin on acceptance
and freeze. Use a square grid of time and position with enough space
that the right boundary is never reached by a run. Cell bits encode
the symbol, head-state or absence, and a legal choice when present.
Check cell validity, the initial configuration, the update of the
center from the previous three cells, and the final accepting head at
the origin. Give boundary neighbors fixed ghost codes. The next choice
is free subject to validity. Induction from the unique initial head
shows that passing every local test gives a real run. The clock can
be enforced by the machine.

Use $h=2^{\lceil\log u\rceil}$, $r=\lceil C u/\log h\rceil$ digits
per coordinate for sufficiently large fixed $C$, $\ell=2r$, $d=u^8$
and a field of size $Q=2^{\lceil14\log u\rceil}$ constructed by
polynomial-time trial division. Fix an ordered set $H$ of $h$ elements.
Each bit plane on $H^\ell$ has a unique polynomial extension of
individual degrees below $h$ by tensor Lagrange interpolation. Express
each Boolean predicate by its constant-degree truth-table polynomial
and include $X(X-1)$ for bitness. Equality to a position and boundary
flags are products of single-digit Lagrange indicators. Increment uses
the one-digit successor polynomial conditional on the product of the
lower digits' maximal indicators, and decrement uses minimal indicators.
These maps and flags have degree $O(\ell h)$. Initial contents use a
sum over the specified polynomially many positions with blank default.
There are constantly many residuals $P$ involving a constant number
of possibly shifted point evaluations. On honest planes their degrees
are $O((\ell h)^2)<d$. For each residual, ask for additional tables
$A_j$ and require
\[
          P(X)=\sum_{j=1}^{\ell} Z(X_j)A_j(X),
          \qquad Z(T)=\prod_{a\in H}(T-a).                         \tag{2}
\]
Successive monic division leaves individual degrees below $h$ in the
remainder, which vanishes by interpolation on a legal grid. Each
quotient has degree at most $d$. Conversely the identities imply all
grid checks. Table tags, coordinates and field-bit indices use $O(u)$
bits, and unused addresses have honest value zero. All dense coefficient
boxes up to the degrees used, grid and field cube have $2^{O(u)}$
entries since $\ell=O(u/\log u)$.

For each table check degree $\le d$ on an entire random affine line
$a+tb$ with independent uniform $a,b$ (allow zero direction). The
same random line suffices for all tables. Suppose one table fails with
probability $p\le1/(100Q^3)$. At any point $x$, predict by interpolation
at zero from $d+1$ fixed nonzero parameters in a uniform direction $A$.
For independent $A,B$, in $x+tA+vB$ the rows at nonzero $v$ and columns
at nonzero $t$ have the tested distribution. Except with probability
$2Qp$ they all pass. The two predictions then agree by interpolating
the punctured rectangle in opposite orders. Independent predictions
therefore have a most likely value $g(x)$ with probability at least
$1-2Qp$, since collision probability is at most the largest atom.

On any fixed line $x+ty$ consider $x+ty+v(A+tB)$. For each $v\ne0$
the row in $t$ is a random tested line. At each $t$ the prediction
along $A+tB$ equals $g(x+ty)$ except with probability $2Qp$.
Since $Qp+2Q^2p<1$, some choice works everywhere. The corrected
restriction is a fixed linear combination of degree-$d$ rows. Axis
lines now give individual degrees at most $d$ in the unique reduced
interpolant, so its total degree is at most $\ell d<Q$. Lines from
zero imply each homogeneous part above $d$ vanishes on every direction
and thus identically by interpolation. This proves correction on
arbitrary shifted slices.

Also test (2) at a fresh uniform $x$, using punctured-line prediction
for every read with one uniform direction independent of $x$. If all
tables have small failure probability as above, the chance of any
prediction error is at most $O(\ell)2Q\max p$. On a no instance at
least one corrected identity is false and has residual degree
$O(d\ell h+h)<Q/10$. A nonzero polynomial of degree $D$ vanishes
with probability at most $D/Q$, by induction using the leading
coefficient in the last variable. Hence either a line test or this
identity test yields rejection probability at least $1/(100Q^3)$.
Honest tables always pass. All addresses depend only on coins and
explicit data.

Amplify with $\lceil400Q^3\rceil$ pairwise independent trials. For
$J$ trials on $R$ bits use $a+Ti$ on distinct $\lceil\log J\rceil$-bit
indices, with a uniform $R$-bit offset and independent binary Toeplitz
matrix. For nonzero difference $v$, $Tv$ is uniform by exposing one
fresh diagonal in each row using the first nonzero column. The offset
gives pairwise independence with $O(R+\log J)$ bits. The rejection
count has mean at least four and variance at most its mean. Chebyshev
bounds the probability of zero by $1/4$. The claimed weaker soundness
follows.

If a run cell can be replayed in polynomial space and $2^{O(u)}$ time,
honest proof bits can too. Evaluate bit planes by streaming Lagrange
sums. For quotient $j$ subtract the interpolation of $P$ on the first
$j$ coordinates from its interpolation on the first $j-1$, then divide
by $Z(x_j)$ off $H$. These partial remainders are tensor sums on
at most $h^\ell$ points. At a root interpolate from $d+1$ off-grid
values. Only constantly many nested exponential sums occur.

### Protecting a proof with one approximate circuit

For any Boolean proof table $T$ of address width $O(u)$, embed its
addresses by digit blocks in another grid $H^\ell$ of sufficient
dimension $O(u/\log u)$, fill unused grid values with zero, and use the
same field parameters. Interpolate its bits as above. Encode every
field symbol by its binary Hadamard word, whose entries are dot
products with the field's binary coordinate vector. This table
$E(T)$ has width $O(u)$ and is uniformly regenerable by the preceding
bounds.

Let $A$ be any circuit of polynomial binary simulation size within
error $1/1000$ of $E(T)$. Nearest-Hadamard decoding by exhaustive
search gives a symbol function wrong on at most $4/1000$ of points,
because distinct words have relative distance $1/2$. For each desired
grid point $x$, decode all nonzero parameters on a line through $x$
in a random direction. Each such point is uniform. By Markov the
chance of at least a quarter bad is at most $16/1000$.

Put $D_0=\ell(h-1)$ and $t=\lfloor(Q-1)/4\rfloor$. For the decoded
symbols $y_i$ solve $B(i)=L(i)y_i$ on $i\ne0$, with $L$ monic of degree
$t$ and $\deg B\le D_0+t$. On a good line a padded error locator
times the true polynomial gives a solution. Every solution has
$B=L P_{\rm true}$ by agreement on at least $Q-1-t>D_0+t$ points.
Divide and evaluate at zero, using a deterministic default on failure.
All work is polynomial in $u$, including the inner searches.

Let $H_*$ bound the number of Boolean reads of the amplified verifier
above. Take $\lceil1000(H_*+1)\rceil$ pairwise independent directions
by the Toeplitz procedure and majority-decode each requested bit.
For $J$ directions the failure probability at any fixed address is
at most $1/(J(1/2-16/1000)^2)$ by the variance bound. **Share one
decoder seed across the entire verifier**, independently of its old
seed. For a fixed old seed, a union bound over its reads gives failure
below $1/32$. Thus a circuit close to the honest encoding gives a
deterministic circuit $V_A$ on the combined random seed with rejection
probability below $1/32$. Conversely on a no input, fixing any decoder
seed induces one definite Boolean proof table, even for a completely
spurious $A$. Therefore rejection remains at least $1/2$. The new seed
width is $q=O(u)$ and may be padded to a fixed multiple of $u$.

For the earlier observation about Li, use independent directions and
repeat $O(u)$ times instead. The probability of majority failure is
at most $2^J(16/1000)^{J/2}$, so some set of directions works at all
$2^{O(u)}$ addresses. These directions belong only to the hypothetical
circuit. In Theorem A the judge never needs to find them.

### A single circuit for all proof-of-proximity bits

Use [Chen–Williams, Lemma 24 and Appendix A](https://drops.dagstuhl.de/storage/00lipics/lipics-vol137-ccc2019/LIPIcs.CCC.2019.19/LIPIcs.CCC.2019.19.pdf#page=38).
For Circuit-Eval at fixed proximity $1/8$, this gives logarithmic
randomness, perfect completeness, constant soundness below one,
three-literal OR tests and polynomial-time honest proof generation.
For a polynomial-size circuit $V_A$ on $q$ seed bits make a list of
$M$ three-literal clauses on fixed seed parities and auxiliary names,
where $M$ is polynomial and a power of two. If $V_A(x)=1$, all clauses
can be filled honestly. If $V_A(x)=0$, every filling fails on at
least a fixed rational fraction $\gamma>0$.

Indeed, prepend the systematic seed to the Hadamard encodings of
all evaluations of the degree-$<q$ polynomial with those bits as
coefficients over a binary field of size in $[4q,8q)$. All entries
are parities. Distinct polynomials agree on less than a quarter of the
field, and unequal symbols have distance $1/2$ in the inner code,
so the systematic encoding has distance at least $1/4$ eventually.
Apply the cited theorem to the circuit checking code membership and
$V_A$ on the systematic part. List all random strings, padding clauses
by repeated literals if necessary. A rejecting seed's word is far
from all accepted words.

For **every** seed assign honest auxiliary values on accepting seeds,
and zeros on rejecting seeds. Form the occurrence table $T_A$ on
$(x,\text{clause},\text{slot})$, with four slots giving the three
underlying unnegated bits and a duplicate of the last. Suppose a
single circuit $C$ has error $e$ on this table. Using $C$ independently
at every occurrence could let the same name have inconsistent values.
Instead order the occurrences of each auxiliary name, including duplicates.
For a name with $h'$ occurrences choose occurrence
$\lfloor h' z/2^l\rfloor$ (zero based), using **the same** uniform
$l=\lceil\log(4M)\rceil$-bit integer $z$ for every name. Each choice has
probability at most $2/h'$. Fix that address in $C$ for all occurrences
of that name. Use exact seed parities. Each name's $h'$ copies now
contribute at most twice its original expected number of wrong slots.
Summing and dividing by $M$ gives at most $8e$ wrong slots **per
clause** on average over $z$, seeds and clauses. No independence
across names is required.

On a rejecting seed the arbitrary filling may cost **all** clauses.
To make the constants work, tighten the proof decoder's rejection
bound to $\gamma/32$ by replacing $1000$ in its trial count by
$\lceil1000/\gamma\rceil$, which still gives $O(u)$ seed width.
Then some $z$ yields mean violation at most $\gamma/32+8e$ by a
union bound over slots. With $e\le\gamma/128$ this is below
$\gamma/4$. On a no instance **every** $A,C,z$ has mean violation
at least $\gamma/2$, since half the seeds reject and the assignments
are consistent at each seed. To test the strict $\gamma/4$ threshold,
sum exact violation counts from (1) for each clause separately.
There are at most three copies of $C$ per call, with address wires
fixed to constants, plus $O(q)$ gates for seed parities. The large
binary simulation of $A$ is used to **generate** the clause list
only. It is never charged to a counting call.

## 4. Attack 4 · Paying for the index, the clock and the minimization

### Universal machine and constants

Fix one of the four specifications of Theorem A, and consider the
following universal one-tape machine $U$ before fixing the program
it will interpret. Its explicit input is $(e,1^u,m,g,i)$, with a
$g$-bit index $0\le i<H=2^g$, and $m,g$ in binary. It uses the
deterministic program with code $e$ on the same parameters and a
$g$-bit witness $w$ to define $M(i;w)$, with a $2^u$ interpreted-step
deadline. A timeout cannot count as a genuine accepting or rejecting
verdict in a simulation. The machine checks
\[
    [M(0;i)\text{ actually rejects}]\ \land\
    [i=H-1\ \lor\ \exists w\ M(i+1;w)\text{ actually accepts}].      \tag{3}
\]
Use binary nondeterministic transitions to write the second witness.
Check explicit input length at most $u^8$, guard malformed parameters
before expanding, and cap all work at $2^{C_1 u}$ with a fixed large
$C_1$. A universal simulation by sequential scans and conversion to
one tape has fixed polynomial overhead in the interpreted time and
input length. So the outer cap suffices eventually for valid parameters
and any two runs within their deadlines. Hardwire the deadline checks
in $U$.

Apply §3 to this **fixed** machine. Let $q=C_0u$ be the padded seed
width, with $C_0$ sufficiently large. For clarity about dependence,
the proof width and original seed width come from the grid for $U$.
The extra seed uses the dimension of the encoding of that proof plus
$O(\log H_*)=O(\log u)$ bits for the Toeplitz columns. The number
of reads $H_*$ is fixed before seeing $A$. Circuit descriptions with
at most $m^2$ gates, the stated range caps and $m=O(u)$ have fixed
polynomial binary simulation bounds by direct addition, comparison
and table expansion. Thus the final clause and slot bits use
$O(\log u)$ bits. Choose a fixed integer $C_2>C_0$ large enough to
fit both encoded proof addresses and occurrence addresses within $m$
when $u=\lfloor m/C_2\rfloor$. Ignore unused input bits in each table.
All constants implicit in address widths of order $u$ come from $U$
and the encoding. The extra logarithmic bits fit for each fixed $C_2$.

Use integer caps with $\lfloor\sqrt{\lfloor\log m\rfloor}\rfloor$
for the numerator and, where applicable, $\lceil\log\lfloor\log m\rfloor\rceil$
for the denominator, times $\alpha m$, rounded down. Use
$\lfloor\beta m\rfloor$ for statistics. Here $0<\alpha,\beta\le1$
are small rationals. These rates have ratio tending to one to the
real rates before multiplication by their constants. Use fixed
length description slots as above and let $g$ fit the following
entire guess, including flags and pins, using the upper envelopes at
$\alpha=\beta=1$. For example take the sum of two maximum padded
description lengths, $3m$ pin/offset bits and constant tag space.
Then $g=O(D(m))=o(u^8)$ and the explicit index fits eventually.
The lengths and caps are computed by integer operations. Guards on
small or malformed inputs can return zero.

The weak program whose code will be $e$ does the following.

1. Parse its witness as two target circuits $A,C$ with model tags,
   two suffix pins and the shared occurrence selector. Validate all
   descriptions and budgets. The two models need not be the same.
2. Construct the local test for $U$ on its given explicit parameters
   and index. Use the first pinned circuit in the proof decoder.
   Generate the combined seed circuit $V_A$ and then its pointwise
   clause list. Interpret the low $l$ bits of the shared selector
   as $z$.
3. Use the second pinned circuit in the occurrence test of §3. Accept
   precisely below $\gamma/4$.

Use canonical polynomial-time algorithms throughout, including fixed
orders for irreducible search, clause generation and honest auxiliary
bits. The accepting run selected below is therefore enough to specify
all output bits. The code **builds** a verifier for $U$ by a fixed algorithm and never
runs $U$ to decide its own input. Supplying its own code as data in
(3) requires no program to find its own description. Pins in statistics
can use constant signals, parities can absorb constants, and repeated
signed constants in AND/OR can be simplified. A restricted sparse
polynomial has no more monomials. Keep the original local range
bounds. Even when many inputs are pinned, $m/q$ stays bounded.

For the row $j$ of $C$, each count has
$N\le3\alpha m a_j(m)(1+o(1))+O(m)$ and $b\le3\beta m$.
The $q$ seed inputs stay declared. Since $x/a_j(x)$ is eventually
increasing and $a_j(3\alpha m a_j(m)+O(m))/a_j(m)\to1$, the logarithm
of total weak time is bounded by
\[
                (6\beta+3A_0\alpha+o(1))m
\]
for a common constant $A_0$ in (1), including the polynomial number
of trials and all other polynomial costs. The structural bounds can
be fixed uniformly for $\alpha,\beta\le1$ once $C_2$ is fixed.
Choose $\alpha,\beta$ making this below $u/2$ eventually, then set
$e$ to the resulting code. Thus **every** valid-index run, including
on a bad witness, is within its $2^u$ deadline for large $m$.
The apparent cycle through the explicit input length was broken by
the $u^8$ envelope. Increasing the polynomial size of the verifier
does not enlarge either guessed circuit's description.

### One record

Write $P_i=[\exists w\,M(i;w)=1]$, $P_H=1$, and $d_i=M(0;i)$.
Soundness gives
\[
         P_0=\bigvee_{i<H} d_i,\qquad P_i\le (1-d_i)P_{i+1}.
\]
If $P_0=1$, induction forces all $d_i=0$, a contradiction.
Thus all $d_i=0$ and the accepted indices form a suffix, possibly
empty before the sentinel. Let $j$ be its first member including
the sentinel. Then $i=j-1$ has $P_i=0$ while (3) accepts.

Here is a single deterministic feasibility test. Records have
fixed-width fields with unambiguous padding, in this priority order.

1. $1\le j\le H$, then $w$. Require $M(j;w)=1$ for $j<H$,
   and require zero witness padding at $H$.
2. Form the run of (3) at $j-1$ using $w$ when necessary. Require
   success and regenerate its honest proof $T$. Next comes a flag
   and a padded circuit-and-pin description. Flag zero requires
   a valid first circuit $A$ with the pin giving error $\le1/1000$
   on $E(T)$. Compare by full enumeration. Flag one has only zero
   padding and is always allowed after a successful run.

For definiteness bounded simulations can declare malformed or timed-out
records infeasible, with an extra last-resort record sorted after all
ordinary ones and returning a constant table. It is never needed for
large lengths. On those lengths all $d_i=0$, so every accepted pair
in step 1 admits at least the flag-one completion. The lexicographic
minimum therefore really finds the first $j$, regardless of what
happens in the circuit search. Its $w$ fixes the entire accepting
run. All records use $O(D(m))$ bits. Enumeration of an exponential
grid, proof regeneration, circuit comparison and output evaluation
take $2^{O(u)}$ deterministic time per record. For polynomial space,
the weak program streams (1). The universal interpreter can store
only used tape intervals, including the binary clock, and simulate
the two fixed runs by sweeps. Thus for the actual code, cells are
regenerable by replay in polynomial space, as required by §3.
A fixed bounded polynomial-space guard can be used for exceptional
inputs to the record predicate.

Output $E(T)$ with ignored suffix if the minimum uses flag one.
Any approximator within $1/1000$ would have some suffix pin at least
as accurate by averaging and give an earlier record. For flag zero
output $T_A$ with ignored suffix. If any circuit of either permitted
row had error $\le\gamma/128$, pin its suffix by averaging and choose
$z$ by §3. Together with the selected $A$ this gives a valid accepting
guess for $M(i)$, contradicting $P_i=0$. Thus the error exceeds
$\eta=\min(1/1000,\gamma/128)$ in either case. Choosing slightly
smaller rational gate and budget constants absorbs integer rounding
and the original symmetric-gate convention. This holds at **each**
large $m$, with no residue class or branch chosen by advice.

A prefix-extension question guesses the remaining record bits and
runs the deterministic test. Pad the clock in unary for an ordinary
NP question or write a Cook–Levin instance of size $2^{O(m)}$.
The record length bounds the underlying guesses. The SAT encoding
itself can have exponentially many variables. Searching one bit at a time or asking
all next-block extensions gives the stated costs. For competition,
discard infeasible records and choose the smaller feasible one, with
a fixed default when necessary. The minimum dominates both ways and
is unique as a string. This proves Theorem A up to amplification.

## 5. Attack 5 · Average error, isolation and smaller clocks

### Amplification at a fixed target advantage

Use the base result on $L=\lfloor m/k\rfloor$ bits and XOR $k$
independent blocks, ignoring leftover bits. For the full model first
increase the **constant** in the local $L^4$ caps and the sparsity cap,
if needed. Equivalently, allow the base verifier to use the actual
final $m$ as its local parameter for ranges and lists. This does not
change the description orders for fixed $k$. The gap $\eta$ is fixed
by the external proximity theorem and numerical thresholds, independently
of these caps.

Use signs and uniform expectations, write $f$ for the base sign,
$\rho=\epsilon\eta/4$, $R=\lceil\rho^{-2}\rceil$, and choose $k$
large enough that $(1-\eta/2)^k\le\epsilon/2$. Suppose a circuit
has correlation at least $2\epsilon$ with the product, after fixing
the suffix favorably. Consider all single-block sections of this
circuit. Starting with $h=0$, project $f$ onto the span of the
sections chosen so far. While $|\langle f-h,g\rangle|>\rho$ for
some section $g$, add it and reproject. The squared residual drops
by more than $\rho^2$ even by optimizing along $g$ alone. At most
$R$ sections suffice.

If the sign of the final $h$ with fixed tie rule errs on more than
$\eta$, then $\|f-h\|_2^2>\eta$ and
$\mathbb E|h|\le\sqrt{1-\eta}\le1-\eta/2$ by orthogonality.
Telescope from the product of $f$'s to that of $h$'s. Condition on
all other blocks to bound each changed factor by the residual
correlation with a section. Total absolute correlation is at most
\[
       (1-\eta/2)^k+\rho\sum_{j=0}^{k-1}(1-\eta/2)^j\le\epsilon,
\]
a contradiction. Hence some Boolean function of at most $R$ sections
errs on at most $\eta$. Since $R$ is **constant**, its entire truth
table can be implemented by constantly many binary gates, regardless
of the real projection coefficients. In original U use AND/OR/NOT
for this constant circuit. Sections cost at most $R$ copies and
budgets add. Fixing input wires preserves the models, adjusting
symmetric functions for fixed arguments. Small enough final constants
put this inside the base caps since $m/L$ is bounded and
$a_j(m)/a_j(L)\to1$. All blocks use the **same** least record.
This proves the fixed-advantage claim.

### Two exact conditions on the remaining search

Let $R_m(r)$ denote feasibility with the fallback included. If on
feasible $r$ the statement
\[
                     \nexists s<r\ R_m(s)
\]
has sound and complete nondeterministic certificates checkable in
$2^{O(m)}$ time, guessing $r$ and that certificate decides both
output polarities in $\mathsf{NE}$, hence puts $F$ in
$\mathsf{NE}\cap\mathsf{coNE}$. Conversely if **all bits of the
minimum record**, addressed by $(1^m,\text{bit index})$, belong to
this intersection, concatenate their matching certificates and verify
each. The index uses $O(\log m)$ bits and the record is polynomial,
so this certifies minimality in the same clock. This equivalence is
for recovering the record. An unrelated hard language need not
recover it.

A different sufficient condition is a uniform $2^{O(m)}$-time
ranking of feasible records into $m^{O(1)}$ ordered levels, such that
**every** record on the first occupied level gives the very same
hard table (for instance the actual minimum's table). Binary search
for that level via existential threshold questions and one final
existential bit test then give $\mathsf E^{\mathsf{NP}[O(\log m)]}$.
Asking all level and level-with-bit-one tests is one polynomial
batch. Conversely polynomially many nonadaptive NP questions can
be evaluated with logarithmically many adaptive ones by first
counting yes answers via witnessing distinct yes positions, then
guessing the full set of that cardinality with witnesses and testing
the output. An exponential batch gives only an $O(m)$ answer bound
by this argument. No such polynomial-level ranking is established.

[Kanat-Alexander's site, *Faster SAT Circuits from Witness Isolation*,
Theorems 1, 2 and 8 and Proposition 7](https://mkanat.github.io/axioms/complexity/isolation/witness_isolation_and_sat_circuits.html)
considers polynomial-size randomized pruning on description length
$L$ with $n$ named inputs, allowing length advice. Its affine-promise
success $c/\log L$ or $c/(\log n)^a$ implies
$\mathsf{NP}\subseteq\mathsf P/\mathrm{poly}$. Success
$\omega(1/n)$ on all satisfiable circuits, including long descriptions,
gives nonuniform SAT size $(s+2)^{O(1)}2^{o(q)}$ on $s$-bit descriptions
with $q$ inputs. For the $1/g$ polynomial-size implication relative
to every oracle, Theorem 8 assumes nondecreasing polynomial-time
unary-computable $g\ge1$. The description-length condition is
$g(L)=O(\log(L+2))$. In witness length, assuming
$g((n+2)^2)\le(g(n)+2)^C$ for some fixed $C$, the condition is that some
fixed iterate plus two be bounded by a fixed power of
$\lfloor\log n\rfloor+2$ eventually. Proposition 7 gives an oracle
with deterministic uniform perfect pruning and $\mathsf P^A\ne
\mathsf{NP}^A$. These are comparisons only. Neither nonuniform
threshold lists nor fixed successful hash tapes can serve as advice
here. Even isolating a feasible record can select a later $j$ where
$P_{j-1}=1$. Uniqueness **within** each $j$ still leaves the boundary
problem of §6.

### Time and space controls

[Williams, Theorem 1.1 and Corollary 1.4](https://arxiv.org/pdf/2502.17779)
simulate deterministic multitape time $t\ge n$ in
$O(\sqrt{t\log t})$ space and bounded-fan-in size $s\ge n$ by
branching programs of size $2^{\sqrt s\,\operatorname{polylog}s}$.
The time-space statement alone provides no simultaneous time bound
of the needed order. The 36C checkpoint calculation (commit
`a293ed526c44`, §§1–4, 7) balances $e+r$ and $d-r$ for time and
space exponents $d\ge e$ by $r=(d-e)/2$. Its optimum $(d+e)/2$
still uses a universal segment challenge. Even granting unchanged
time, square-root space gives $3d/4$ versus $d/2$ at negligible
space exponent. Our verifier already has polynomial workspace in
$m$ at exponential time. Checkpointing a **given** record does not
supply the absence certificate above.

For fixed rational $0<b<1/2$ take instead
$L=\lfloor m/\lceil\lambda^b\rceil\rfloor$ with a dummy suffix.
Applying the base proof at $L$ with local caps set by $m$ gives
time $2^{O(L)}$ with SAT, budget $\Omega(L)$ and gate caps
$\Omega(L a_j(m))$, still superlinear. Here $m=L(\log L)^{O(1)}$,
and the full description bound $O(m^4 L\sqrt{\log L})$ still fits
the $u^8$ input envelope at scale $u=\Theta(L)$. For clarity the weak
program uses circuits on the $L$ active inputs with constants for
pins, and uses $m$ only for local caps, including sparsity. Preserve
the entire original lists with pinned constants or merge them.
The extra $m$ parameter is explicit in the interpreter. This is the
clock tradeoff of 40M with shorter records. With the same
$2^{\Theta(u)}$ accounting, polynomial time requires $u=O(\log m)$
and quasipolynomial time $u\le(\log m)^{O(1)}$. Even the unextended
gate bill $O(u a_j(u))$ then certifies only polylogarithmic size.
Padding also leaves the oracle.

[Chukhin et al., Theorems 1 and 7.1](https://arxiv.org/pdf/2611.07972)
give a disjunction with a worst-case i.o. NE arm at $2^n/(2n)$
and an arithmetic $\mathrm{VP}_{\mathbb Z}^0\ne\mathrm{VNP}_{\mathbb Z}^0$
arm. Their conditional transfer needs additional small arithmetic
circuits and a faster nondeterministic UNSAT clock even at Boolean
size $2^{\rho n}$ for a fixed positive $\rho$. Formula (1) cannot
certify that clock. [Ren–Williams, Theorem 4.5 and Corollary 4.6](https://arxiv.org/pdf/2607.09963#page=20)
give i.o. noncontainment at $2^n/n$ and separately agreement hardness
at $1/2+2^{-\delta_2 n}$ for size $2^{\delta_1 n}$ when
$\delta_1,\delta_2>0$ and $\delta_1+2\delta_2<1$, in smart
$\mathsf E^{\mathrm{prMA}}/1$. The correct advice bit ensures promise
compliance. Fixing a bit on an infinite subsequence gives no such
guarantee elsewhere. Neither result removes the oracle in Theorem A.

## 6. Attack 6 · Can a single batch find the boundary?

There is a tempting shortcut. A question could guess an accepted
index and witness, then try to establish rejection immediately to
the left. If the predecessor witness is hidden, even a very powerful
parallel question model has the following limitation.

**Theorem B (finite oracle model).** Let $H=2^g$, $g\ge1$. A hidden
threshold $j\in[1,H]$ gives $P_i=[i\ge j]$ on $0,\ldots,H$, with
a public sentinel at $H$. For each accepted $i<H$ there is exactly
one marked $g$-bit label $w_i$. A probe $(i,w)$ returns failure unless
$w=w_i$ at a marked index, in which case it returns success and
the **next** label $w_{i+1}$ (a public end marker at the last index).
There is no mark at zero. Thus $M(i;w)$ is the success bit,
$d_i=M(0;i)=0$ and the full root identity and successor implication
of §4 hold. Even extraction of an accepting successor is available.

A deterministic algorithm has private direct probes and $r$ adaptive
rounds, each with at most $q_k$ simultaneous yes/no questions. Each
question is answered by existence of an accepting path of a bounded
nondeterministic oracle computation. A path may query failures and
successes adaptively. Questions of one round are fixed before any
of their answers are seen. Suppose along any outer transcript the
number of direct probes plus the sum of **one path bound per asked
question** is strictly below $2^g$. Then computing $j\bmod 2$ on
every promised oracle requires
\[
                       \prod_{k=1}^r(q_k+1)\ \ge\ 2^g.            \tag{4}
\]
Computation away from the oracle is free. This budget covers
$2^{O(m)}$ questions times $2^{O(m)}$ path probes for $g=\omega(m)$.

**Proof.** Maintain an integer interval $[a,b]\subseteq[1,H]$ of
possible thresholds. Labels in $[b,H-1]$ are fixed. Positions below
$b$ have lists of forbidden labels, of total length at most the probe
budget spent. A completion chooses any $j\in[a,b]$ and an allowed label
at each $i\in[j,b-1]$. All earlier committed answers hold for **every**
such completion. Initially take $[1,H]$. For a direct probe in the
fixed suffix answer from it. Else return failure and forbid that
label at that position. There is always at least one allowed label,
even if every exclusion concentrates at one position.

For a batch of $q$ questions, partition the current interval from
right to left. Among questions still unresolved find the **largest**
threshold $t$ admitting any completion with a yes to any of them.
If there is none, the whole remaining interval has fixed answers.
Otherwise save the interval $[t+1,b]$ if nonempty, with its current
state and all unresolved answers no. No completion there could
witness a yes. In the remaining interval $[a,t]$ fix the labels from
$t$ through $b-1$ to a completion witnessing one yes, and keep one
accepting path of that question. At each probe of this path below
$t$ forbid the probed label, since the response there was failure.
Every success in the new fixed suffix still gives precisely the
same next label, and failures in that suffix stay failures. Hence
the entire path persists under every further completion. Mark this
question resolved yes, put $b=t$ and repeat on the unresolved ones.
Old commitments persist because each new completion was previously
allowed. If all questions are resolved save the remaining interval.
This reasoning is existential and need not efficiently compute $t$.

At most $q$ paths were frozen, each at most once. There are at most
$q+1$ disjoint saved intervals covering the original one, each with
its **own** commitments and constant answer vector. Keep a longest
one and return its answers. The choices made to explore discarded
intervals are never charged to the surviving state. Induction leaves
at least $H/\prod_k(q_k+1)$ possible consecutive thresholds. If this
exceeds one, two have opposite parity and give the same deterministic
output, a contradiction. This proves (4).

Conversely one batch can ask whether $P_i=1$ at any chosen cut
indices by guessing each label. Balanced subdivision attains
$\lceil H/\prod_k(q_k+1)\rceil$ residual possibilities after the
rounds, using one probe per path. Indeed, split a surviving interval
of length $s$ into $\min(s,q_k+1)$ almost equal nonempty pieces.
Its largest child has length $\lceil s/(q_k+1)\rceil$, and nested
integer ceiling divisions compose by multiplying denominators.
Each cut removes at least one possibility in total, so at most $H-1$
questions are asked along any transcript. This is within budget and
matches (4) for parity. In particular
$g$ sequential binary questions suffice, and $H-1$ questions suffice
in one batch. No batch of width $2^{O(m)}$ suffices in one round
for $g=\omega(m)$. With batch width at most $2^m$ one needs
$\Omega(g/m)$ rounds, matching block search on this interface.

Even a single nondeterministic acceptance test for odd parity fails
in this model with fewer than $2^g$ probes per path when $H\ge4$.
Take any accepting path at $j=3$ and extend to $j=2$ with a fresh
unprobed label at index 2. The same path accepts incorrectly. For
even parity extend from 2 to 1. In particular unique per-index
witnesses and one-way successor extraction alone do not supply
two-sided nondeterministic verification.

**Scope.** The hidden oracle can vary with the threshold, whereas §4
uses a fixed program $e$. The proof does not rule out a ranking
using that code, an algorithm computing table bits without ever
recovering $j$, an entirely different diagonal, or any uniform
class inclusion. It rules out deriving the desired reduction solely
from the root identities, short witnesses, uniqueness at accepted
indices and successor extraction in this model. The unknown step for
the actual least-record method is to exploit additional structure of
the circuit verifier to certify optimality or bypass it.

### From a finite adversary to one oracle at almost every length

**Theorem C (relativized frequency and agreement).** Fix any positive
integer function $g=g(m)$ computable in polynomial time on unary input,
polynomially bounded and $\omega(m)$. Put $h=\lfloor m/5\rfloor$.
There exist one Boolean oracle $A$ and one advice-free language $L^A$
with the following properties.

* The whole length-$m$ table is specified by $g$ adaptive
  $\mathsf{NP}^A$ answers in deterministic $2^{O(m)}$ time. It also
  has a simultaneous competition with $O(g)$ bits per player using
  deterministic oracle verification.
* For **each** deterministic $2^{O(m)}$-time machine with direct
  $A$ access and $\mathsf{NP}^A$ queries, agreement with $L^A_m$
  is **less than** $1/2+2^{-h}$ at **all sufficiently large** $m$ if it
  uses either at most $(1-\xi)g$ adaptive answers for any fixed
  $0<\xi<1$, or $o(g/m)$ rounds of up to $2^{O(m)}$ parallel questions.
  The competing machine may even receive $O(\log m)$ bits of advice.
  This includes one batch and the analogous nondeterministic and
  co-nondeterministic exponential-time machines with oracle $A$, by
  padding a clock into one question and optionally complementing.
* Simultaneously the same agreement bound holds against any fixed
  uniformly specified family of lists of ordinary circuits containing
  at most $2^{g/2}$ descriptions per length. For example take $g$ a
  sufficiently large constant times the rounded full-row $D(m)$ of
  Theorem A to cover both full rows at fixed gate and budget constants.
  These circuits have **no oracle gates**. The oracle supplies the
  information for this last counting bound.

The thresholds for “sufficiently large” may depend on the machine or
list family. This is an oracle separation for the problem of converting
the given selector **while preserving its output**. It makes no claim
that every language in the weaker relativized class has small circuits.

**Construction.** At every length independently draw uniform labels
$w_i\in\{0,1\}^g$ at $1\le i<H=2^g$ and an independent uniform
$j\in[1,H]$. Use the oracle of Theorem B. Encode a probe by a
self-delimiting length tag, index, candidate and output port for a
success flag or a bit of the successor answer, including an end flag.
All malformed probes return zero. A full reply costs polynomial time
and a single Boolean probe can be simulated by one full probe. Other
lengths may be queried without restriction apart from time.

Encode $j-1$ as a sign table $f_j$ on $m$ bits. Use its $g$ binary
digits as coefficients of a polynomial over a binary field of size
$Q=2^{\lfloor m/2\rfloor}$. Evaluate at the first $\log Q$ input
bits, take the binary inner product with the next $\log Q$ bits and
map bit $b$ to $(-1)^b$. Ignore the remaining bits. Eventually both
blocks fit, and small lengths can be assigned zero Boolean outputs.
Trial division constructs the field in $2^{O(m)}$ time, and then each
output bit takes polynomial time. For $j\ne j'$ the uniform inner
product of sign tables is the fraction of equal field evaluations
by orthogonality of binary characters. This is at most
$(g-1)/Q\le 2^{-2h}$ eventually, since $g$ is polynomially bounded.
A fixed sign predictor agrees at least $1/2+2^{-h}$ with at most
$2^{2h}$ tables. Indeed for $s>0$ such tables, Cauchy–Schwarz applied
to their sum gives $4s^2 2^{-2h}\le s+s(s-1)2^{-2h}$.

Set $L_m^A$ to the Boolean version of $f_j$. Threshold queries by label
existence recover $j$ by binary search. Alternatively take the smaller
of two valid marked-index submissions, allowing the sentinel, and
encode its index. Submitting the genuine minimum wins for either player.

**Changes along the threshold sequence.** Fix all other lengths
arbitrarily and expose the same random labels for all thresholds in
order $H,H-1,\ldots,1$. At a transition $t\to t-1$, the old oracle
and any old computation depend only on labels at positions $\ge t$
of this length. The only new success is at $(t-1,w_{t-1})$, and that
label is still uniform conditional on the old oracle. In particular
the successor pointers of old successes never change.

A deterministic computation with at most $T$ direct probes changes
its transcript across that transition with probability at most $T/H$,
by considering the old path. For a question specified using only the
old oracle, fix the first accepting path if there is one. If the same
question is asked at the next threshold, it can turn from yes to no
only if the old path hits the new mark. The unconditional probability
of this joint event is at most $T/H$ for a path bound $T$. We do
**not** condition on the question remaining unchanged, which could
bias the new label. Over all transitions the expected number of
such losses per question position is at most $T$. On any consecutive
interval where the question is fixed, gains are at most one plus
losses, by telescoping a bit. These estimates allow both polarities
of all subsidiary probes.

First treat at most $k$ adaptive answers per input. For every input
and every binary history of length at most $k$, replay the machine
using those hypothetical answers, stopping at its next question or
final output. Clock every replay, including unreachable histories.
Record the deterministic transcript and, when applicable, the true
answer to the next question. Each replay has expected at most $T$
deterministic changes and at most $1+T+2T$ expected answer changes
**within** constant-transcript intervals, by the preceding paragraph.
Here $T=2^{O(m)}$ covers one replay and one verifier path, since the
oracle is a fixed NP oracle relative to $A$ and query lengths are
singly exponential. Unite the breakpoints of fewer than
$2^{m+k+1}$ replays. The entire predicted truth table is fixed on
each resulting interval by induction on the actual history. The
expected number of intervals is at most $1+2^{k+O(m)}$.

Next consider $r$ parallel rounds. Synchronize all $2^m$ inputs,
padding halted computations with empty rounds. Let $Q_*$ bound the
total number of questions per round over all inputs, and $T$ bound
the total direct probes between rounds over all inputs as well as
any one verification path. Both are $2^{O(m)}$. Starting with one
interval, maintain a partition into runs of identical joint histories.
If the expected number after the preceding answers is $I$, the
direct computations preparing the next batch refine it to at most
$I+T$ in expectation. At a boundary between thresholds where the
preceding histories agree, a new direct divergence requires a hit
on the old direct paths. Within a run of identical query lists the
answer vector has at most $Q_*$ gains in excess of losses. The
expected sum of losses over all such runs is at most $Q_*T$, by
the old-path argument applied at each transition and position.
Thus the next expected number of intervals is at most
\[
                   (1+Q_*)(I+T)+2Q_*T .
\]
After the final direct computation add at most $T$ in expectation.
Iteration gives at most $2^{O((r+1)m)}$ expected intervals, including
when the machine accesses other lengths between rounds.

**One oracle.** Conditional on all labels and other lengths, the
actual threshold is uniform on $H$ possibilities. Every interval
of constant predicted table contributes at most $2^{2h}$ successful
thresholds by the list bound. For each fixed advice string, averaging
gives probability of agreement at least $1/2+2^{-h}$ at most
\[
     2^{2h-g}
       \begin{cases}
          1+2^{k+O(m)} & \text{for the adaptive count},\\
          2^{O((r+1)m)} & \text{for rounds}.
       \end{cases}
\]
These estimates are uniform in other lengths. For the first case
take $k=\lfloor(1-\xi)g\rfloor$ with rational $0<\xi<1$. For the
second case cap $r$ at $\lfloor c g/m\rfloor$ for a sufficiently small
positive rational $c$ depending only on the exponential clocks, so
the exponent in the second line is at most $g/2$ eventually. This
covers every $o(g/m)$ bound. Use explicit clock and resource cutoffs
on every oracle, returning a default on excess. A machine meeting
the bounds only on the final oracle still agrees with its clipped
version there eventually. For any fixed logarithmic advice cap take
a union bound over polynomially many advice strings at that length.
This handles even advice chosen after seeing the entire oracle.
All failure probabilities remain summable since $g/m\to\infty$.
A fixed list of at most $2^{g/2}$ ordinary circuits has probability
at most $2^{2h-g/2}$ by the list bound and a union bound.

For each fixed test the probability of any failure after length $n$
is bounded by the tail sum, which tends to zero. Take a countable
intersection of these probability-one events over programs, clocks,
rational cutoffs, integer advice constants and uniformly specified lists. This yields a single
oracle and proves Theorem C. No independence across the events of
failure at different lengths is needed. The random labels are
external oracle data. Removing them from this proof would be a
substantive additional step.

## Reproduction

Run in this directory on a host with CPU 3 available.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 3 python3 -W error -B probe_seam41m.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 3 python3 -O -W error -B probe_seam41m.py)
~~~

All checks use explicit failures and integer or rational arithmetic.
They cover signed counts, greedy precision, interpolation, decoder
sampling, occurrence consistency, minimization, frozen paths, threshold
changes and code inner products. They do not implement the external
tensor contractor, PCP compiler or asymptotic hard language.
