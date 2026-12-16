# Seam 22C · Proof draft for Track 106

[BRIEF.md](BRIEF.md) gives the exact Lean hypotheses. This draft describes how
to instantiate them in the models of the [frozen report](../../blueprints/seam_22c_nonquadratic_compressors_and_noncancellative_volume/SEAM_REPORT.md).
Named lemmas are in `RhoFloor.Track106` unless another track is named.
The passages from machine descriptions, graphs or asymptotic families to these
finite statements are paper arguments wherever indicated. In particular,
the complexity classes below are parametrized by admissible evaluators.
There is no hidden machine model in the kernel.

Use binary logarithms for size and information, and natural logarithms in
exponential inequalities and entropy. Write $p>1$ for the width exponent,
$r=p/(p-1)$, $a=\max(2,r)$ and $\alpha=r/a$. In each comparison the
backward energy inequality has to hold for **all** scalar child assignments,
which may vary with the history.

## 1a. Mass, support and dispersion

For any probability vector on the child sites put that vector in every
stochastic row. The pullback is constant for every child function, hence
has zero energy by `constant_pullback`. Uniform rows on at least $N/\kappa$
sites cost at most $\kappa$ mass per column. This shows the limitation of
a mass restriction alone. Another proposed operation replaces two incidences
of one variable by two separately summed variables. Even the two-bit
equality table cannot be a product of two unary functions. Its two diagonal
entries multiply to one and its off-diagonal entries multiply to zero,
contradicting the product identity in `split_equality`. Any equality wiring
needed to correct this operation must be counted.

For compositions, sum the intermediate index first in `column_product`.
For supports, the contributing indices lie in a union of supports of
intermediate columns (`support_product`). Transpose to get the row version.
Consequently an $\ell$-step history with per-step column mass $\kappa$
and row support $s$ has column mass at most $\kappa^\ell$ and row support
at most $s^\ell$. At $t=1/(2s^\ell)$, each row retains at least half
its mass after positive-part clipping, and each column has at most
$2(\kappa s)^\ell$ entries above threshold. These are `threshold_retains`
and `threshold_cap`. A direct column support bound needs no clipping.

For a row $A$, the mass at entries below $t<1$ times $-\log t$ is at most
its entropy (`entropy_tail`). Clipping at $t/2$ keeps at least half the
remaining mass (`half_threshold`). Thus for mean entropy $o(\ell)$ take
$-\log t=o(\ell)$ growing faster than that mean, for example
$\sqrt{\ell(1+\text{mean entropy})}$. Averaging the two estimates gives
a positive retained fraction and only a subexponential support penalty.
This limiting choice and the propagation through the stochastic histories
are applications on paper.

### A finite forest estimate

Write the input as $d\ge2$ permutations, one directed copy per edge,
with the Track 103 thinness property through size $M$. On a column let
$u_v=(A_v-t)_+$ have support of size at most $M$. Take $b=a/(a-1)$,
$z=(1/2)^{1/b}$ and $\gamma=(1-z)(1-z^{b-1})>0$. For $X\ge Y\ge0$,

$$
(X-Y)(X^{b-1}-Y^{b-1})\ \ge\ \gamma(X^b-2Y^b).
$$

If $Y\ge zX$ the right side is nonpositive. Otherwise bound each
difference from below at $Y=zX$. The unclipped column difference
increases the pairing with the signed power difference. Symmetrizing
gives the edge charge $\gamma(X^b+Y^b-3\min(X^b,Y^b))$.
Peel the smallest weight and apply the induced-forest count to its
support, then repeat. This proves
$\sum_{vw}\min(g_v,g_w)\le\sum_v g_v$ for $g=u^b$.
The formal chain is `weighted_forest`, `gap_charge`, `clipped_edge`
and `fractional_column`. The resulting sum of pairings is at least
$\gamma(2d-3)\sum_v u_v^b$.

Normalize the nonempty column test to $u^{b-1}/\|u\|_b^{b-1}$, using zero
for an empty column. It has $a$-norm one. Division by $2d$ and
`column_norm` give a lower bound $c M^{-1/a}\sum_v u_v$ on the simple
walk pairing with $c=\gamma(2d-3)/(2d)$. This proof uses a weaker
positive prefactor than (3) of Stage 1 and preserves the exponent.
For the remaining application, average over columns and histories and
divide by $N$. Expanding the walk gives the average of the two oriented
endpoint differences per edge. Replacing them by their absolute values
can only increase the mean. Their absolute average $s_e$ satisfies
$2^{r/a}s_e^r\le\|F(v)-F(w)\|_a^r$ by convexity. Child tests are
nonnegative of norm at most one, so their differences cost at most
$2^{r/a}$. These aggregation and backward-test inequalities are the
premises of `fractional_power`. Jensen then gives
$(c\eta)^r\le\Theta M^{r/a}$ for retained fraction $\eta$.

### A finite escape with nonconstant rows

`twoGroups` gives 52 vertices and 26 sites, split into two blocks.
Row sums are one, column masses two, column supports 26 and rows in
different blocks differ. Randomly relabel the vertices. A uniformly drawn
26-subset has inclusion marginals $1/2$ and $26\cdot25/(52\cdot51)=25/102$
for distinct positions. `group_variance` computes
the mean square of its average on centered data as the original variance
divided by 51. In the adjoint pairing each group average is repeated at
13 sites. Cauchy and duality therefore contract centered squared norm by
at least a factor of 51. The regular input edge energy is at most four
times centered variance and the independent child pair energy is twice
that variance. `sharp_factor` concludes $\Theta\le 2/51<1/8$ under these
comparisons. The sampling and adjoint interpretation are on paper. The
finite replay checks the incidence graph of two order-three planes and
the rational comparison. This concerns the backward test alone.

## 1b. Signed width duality and the two high-girth regimes

For positive masses use $w_i=m_i^{1/r}u_i$. Then
$\sum |w_i|^p/m_i^{p-1}=\sum|u_i|^p$. Apply `signed_dual` to $d$ and
`dual_attained` to $m_i^{1/r}d_i$. The unnormalized maximizer is the
signed $(r-1)$-power, with equal pairing and $p$-power cost. Divide by
the $p$-root of the cost when positive, and use zero in the degenerate
case. This gives the support function $(\sum m_i|d_i|^r)^{1/r}$.

Assume disjoint proportional slots of masses $s_{hi}$, with zero lifted
difference on erased edges. A full supply ball allows every probability
vector of width shares. `full_ball` applies Track 103 finite minimax to
the prices $(m_i/s_{hi})^{p-1}$, valued at zero on erasure. It selects
one layout law whose expected price on every edge is at most $b$.
`slot_identity`, `pull_power` and `weighted_slots` use weighted Hölder
to bound the pulled energy by the slot energy times $H b^{1/(p-1)}$.
Here $H$ must bound the prior demand-to-supply comparison on the averaged
lifts. If $H^{p-1}b=2^{-p\nu}$ the backward factor is $2^{-r\nu}$.
The supply hypothesis, summation over edges and conditional composition
are model inputs. Testing only a correlated set of feasible widths
would not establish the full-ball hypothesis.

For $r\ge2$ sum scalar estimates coordinate by coordinate
(`coordinate_lift`). For $1<r<2$ apply the same Gaussian functional to
all assignments. `gaussian_projection` evaluates the actual standard
Gaussian integral of $|Lx|^r$ as $(\|L\|^2)^{r/2}$ times the scalar
moment. `gaussian_positive` and `gaussian_lift` justify integration,
finite summation and cancellation. Thus $\alpha$ equals one in the
first case and $r/2$ in the second.

For whole fibers of size at most $M$, use their indicator vectors.
The two endpoint coordinates see separation probability, and child
differences have $a$-power at most $2M$. This supplies the test bound
in `whole_girth`. The Track 103 mean separation estimate and Jensen
give $(1-1/d)^r\le\Theta M^\alpha$. A full sequence of instances with
$M=2^{k\ell}$ and uniform positive prefactor forces
$k/\nu\ge\max(2,r)$ by `repeated_floor`. Graph availability at each
depth is a premise. A fixed-size support multiplier per step changes
$k$ by its binary logarithm, whereas sublinear log loss can be absorbed
by an arbitrarily small exponent slack.

**Correction to the requested uniqueness claim.** `minimizing_p` proves
$\max(2,p/(p-1))=2$ exactly for $p\ge2$, including $p=3$.
The self-dual crossover $p=2$ is unique and is the least minimizer.
The proposed unique minimum of the displayed floor is false.

## 1c. Two ways to analyze the forest cost

Suppose $\kappa=2^k$, $q=2^{\nu\ell}$, $B$ is comparable to $q$ and
$0<\nu<k$. For the sufficient moment estimate assume the layer recurrence
and local load comparison of Stage 1 (6). Dividing the width recurrence by
the decaying homogeneous solution gives the additive recurrence of
`moment_iteration` with a summable ratio $2^{p(\nu-k)}$. On returning to
the load units the ratio is $R=\kappa^{p-1}2^{-p\nu}$. A load above $G$
costs at most its $p$-power divided by $G^{p-1}$ by `expose_power`.
Thus the sufficient scale is
$(q^p\sum_{i=0}^{\ell}R^i)^{1/(p-1)}$. `moment_regimes` bounds the sum
between one and $1/(1-R)$ below criticality, gives $\ell+1$ at equality,
and bounds it between $R^\ell$ and $R^\ell R/(R-1)$ above criticality.
The respective orders are $q^r$, $q^r(1+\log q)^{1/(p-1)}$ and
$q^{k/\nu}$. The conversion to these asymptotic units and the postorder
conditioning algorithm are paper steps. Sufficiency alone gives no
necessity result for a truncation threshold.

### A common flattening

Assume a cubic input with at most $5|S|/4$ internal edges for every
$|S|\le M$. Each end of every edge has its own open $B$ bits. The
symbolic kernel equates opposite ends. Orient the edges by independent
fair signs. In piece $C$ the imbalance $X_C$ is a sum of $h_C$ signs
because internal edges cancel, and $h_C\ge |C|/2$. This identification
and the count of boundary edges come from the graph model.

On a sign cube `sign_moments` proves the exact moments $h$ and
$3h^2-2h$ by conditioning on the first bit. `sign_absolute` yields
$\mathbb E|X_C|\ge\sqrt{h_C/3}$. Sum over pieces of size at most $M$
to get mean at least $N/\sqrt{6M}$. A flip affects at most two pieces
and changes the sum of absolute imbalances by at most four.
`sign_mgf` proves the centered exponential bound on the finite cube
by splitting it recursively, using the two-point estimate
$\cosh(2t)\le e^{2t^2}$. `orientation_tail` optimizes Markov's bound
at deviation $u$ to give $\exp(-u^2/(8|E|))$. With $2|E|=3N$ and
$u=N/(2\sqrt{6M})$ this is $\exp(-N/(288M))$ by `cubic_tail`.
`partition_budget` and `simultaneous_flattening` give one orientation
working for all $D\le\exp(N/(600M))$ nominal partitions, even if there
are many more summands. The graph application supplies the functions,
their means and the four-unit change bound to that theorem.

### Rank and the symbolic interface

Require an identity of open tensors over a field with at most $2^U$
public terms, each factoring across its pieces after fixing at most
$Z$ additional bits. Allow $b$ exceptional old positions per partition.
Use the same flattening on every term. The full matrix is the identity
after reindexing by the edge strings. For a local tensor the log rank
is bounded by the smaller number of bits on the two sides. The product
of local tensors has rank at most the product of these ranks, by taking
products of spanning columns. This last step and the identification of
the conditioned summands supply the local rank premise to `rank_union`.

`product_cut` accounts for the lost log rank as half the total absolute
bit imbalance. Moving one bit reduces the latter by at most two. The
$3Bb$ potentially displaced bits cost at most $3Bb$ in log rank.
`add_rank` and `rank_union` prove subadditivity for actual matrices
and the identity decomposition. `symbolic_cut` removes powers of two.
Together these give $U+Z\ge B(cN/\sqrt M-3b)$ for $c=1/(4\sqrt6)$.

For a bounded-degree residual forest, mark old positions and detach
bottom-up when the remaining subtree first reaches a small fixed
fraction of $M$ marks. With bounded marks per node the detached parts
fit and there are $O(N/M)$ cuts. For connected position subtrees with
bounded overlap, a crossing position can be exceptional at a cut.
`detached_charge` records the finite cut accounting. Include shared bits,
exposed strings and multiplicity in the public cost. A deterministic
cutting rule must leave sufficiently few distinct partitions. Take
$B\asymp q$, $B^2=o(N)$ and $M$ a sufficiently small fixed multiple of
$B^2$ rounded down. With $U\le CN$, $Z\le dGN/M$, $3Bb\le N$,
$C+2\le cB/\sqrt M$ and $\delta q^2\le M$, `forest_quadratic` proves
$G\ge\delta q^2/d$. Positive fixed $\delta,d$ give the quadratic floor.
The cutting procedure and the availability of these inequalities are
model assumptions. The conclusion requires the symbolic identity before
closing the exterior legs. Arbitrary scalar evaluations need not have it.

For $K_{3,3}$ use singleton pieces and give the diagonal edges sign
$-1$ and the others $+1$. The three left imbalances are one and the
three right imbalances minus one. `cubic_witness` verifies the loss
three and $512=8\cdot64$. The verifier checks all local subsets through
size three. This example illustrates the rank calculation independently
of the asymptotic choice of $M$.

## 2a. Exact positive volume under designated advice

A path is a bit assignment to internal wires with deterministic tests,
possibly querying an oracle. Each enabled assignment contributes the
product of its chosen nonnegative entries. Equal numerical constants
may be given separate parameters at each occurrence. Unused choices
are canonically pinned to preserve path counts.

In `UPpoly`, `FewPoly` and `PositiveVolume` choose an admissible evaluator
once, then for each $n$ choose **one** allowed advice code before
quantifying over the $2^n$ ordinary inputs. The respective promises
are at most one accepting path, at most $(n+2)^c$ for one fixed $c$,
and total exactly the membership bit. No path or weight promise applies
on other advice. The admissible machine sets and code sets supply the
polynomial resource and length restrictions. A real table may be part
of the evaluator family itself. Natural-number advice codes do not
encode arbitrary reals. `finite_models` realizes the predicates on
simple constant families. Under the count-preserving trace compiler,
`unambiguous_positive` gives the first inclusion.

### Controlling unbounded real parameters

`disable_zeros` eliminates paths selecting a zero before taking any
logs. For $h$ guessed bits write each remaining path log as $b\cdot l$
with $b$ binary and $l$ the binary entry logs. Exact totals and
nonnegativity give $b\cdot l\le0$. Use the unknown $x=256l$.
For log values in $[-h-13,0]$ put the scaled sum in the closed unit
interval starting at its floor, imposing both signs of the row.
For smaller values impose only the upper bound $-256(h+13)$.
All inputs of that length use the same finite system. Its original
solution certifies feasibility, and neither its dimension nor the size
of the right sides depends on the largest individual log magnitude.

`grid_compression` starts with any feasible finite system of this form.
`minimum_point` minimizes the squared norm on a compact box containing
a feasible point and every improving point. Select an independent
spanning subset $A$ of the active rows. Orthogonality to these rows
preserves all active equalities. `active_step` supplies a common short
step for the inactive rows. With $G=AA^T$, positive determinant
(`gram_denominator`) and Cramer's rule give a candidate
$A^T G^{-1}d$. The difference from the minimizer is in the kernel of
$A$ and orthogonal to the candidate. Stepping toward the candidate
would strictly improve a distinct minimizer. This is the projection
argument in `gram_projection` and `rational_projection`.

For $m$ parameters take $H\ge\max(m,256(h+13)+1)$. Gram entries and
right sides have magnitude at most $H$. With $j\le m$ independent rows
the common positive denominator is at most $j!H^j$, and coordinate
numerators have magnitude at most $j\cdot j!H^j$. Empty active rank
gives zero with denominator one. `polynomial_bits` bounds the factorial
product by $2^{j^2+jB}$ for $H\le2^B$. The final factor $j$ and the
rescaling by 256 add only polynomially many bits. The number of
constraints may be exponential. Existence of advice suffices.

Drop reconstructed logs at or below $-h-13$, then round the others
down on the $1/256$ grid. Any dropped enabled path has true weight
at most $2^{-h-12}$. Each retained log has two errors at most $1/256$,
so `log_grid` gives multiplicative bounds $0.99$ and $1.01$.
Set $D=2^{h+24}$. `dyadic_round` floors the retained power to a
multiple of $1/D$. The total additive loss is at most
$2^{-12}+2^{-24}$. `path_rounding` proves exact zero on NO instances
and a YES total in $[0.98,1.02]$. Forming the grid rows from the
paths, classifying dropped paths and implementing rational comparisons
and the $O(h+1)$-entry power table are paper steps. The conclusion is
approximation of path weights with exact preservation of zero.

In `rounding_witness` the two identical half-weight paths both give
the row $(1,1)$ with scaled sum $-256$ at $(T,-256-T)$ for any integer
$T$. The closed strip is $-256\le a+b\le-255$. Throughout it,
$$
a^2+b^2=\tfrac12((a+b)^2+(a-b)^2)\ge 65025/2.
$$
Equality requires $a=b$ and the active upper boundary $a+b=-255$.
The Gram entry is two, so the projection is $(-255/2,-255/2)$.
Its squared norm $65025/2$ is strictly below the $32768$ at $(-128,-128)$.
The replay also tests offsets of magnitude up to $10^{90}$.

The projected log $-255/256$ is already on the grid. With $h=1$ and
$D=2^{25}$ each path gets $\lfloor D\,2^{-255/256}\rfloor=16{,}822{,}703$
tickets, certified by $16822703^{256}\le 2^{6145}<16822704^{256}$.
The two paths have dyadic total $16822703/16777216\approx 1.0027112365$,
within $[0.98,1.02]$.

### Ticket thinning and advice order

Use $D\widehat w$ tickets per path. Increase $D$ by a common power of
two if necessary. Name tickets by the path and an integer below its
ticket count. Take $k=2(n+1)$ and choose a power of two $\mu$ between
$100(n+1)$ and $200(n+1)$ with $\mu\le D$. Retain the fraction
$\rho=\mu/D$. Encode tickets injectively in a sufficiently large binary
field and use the zero-prefix test on a random polynomial of degree
less than $k$. Interpolation on distinct field points makes those
outputs independent through order $k$. A table of basis-pair products
and polynomial coefficients uses polynomial advice. This construction
and the Boolean implementation of field operations supply the finite
independence and admissibility hypotheses.

`tuple_count` counts ordered selections of distinct survivors and
`factorial_moment` sums over injections. For a YES input of survivor
count $X$,
$$
\mathbb E (X)_k\le(1.02\mu)^k,\qquad
\Pr[X>16\mu]\le(1.02\mu/(16\mu-k))^k\le10^{-k}.
$$
`upper_tail` proves both divisions from the falling-factorial estimate.
For $m=\mathbb E X\ge0.98\mu$, `pair_variance` uses the one-ticket
marginals and two-ticket bound to get $\mathbb E(X-m)^2\le m$.
`missing_tail` applies Markov to the centered square and gives at most
$1/(0.98\mu)$ probability of zero survivors.

Take $n+1$ independent trials. The probability of simultaneous misses
is bounded by the product of the individual bounds. `repeated_trials`
uses this premise and the union bound for excessive counts to control
the **sum** of the counts. The verifier guesses one trial and one ticket.
NO inputs have no tickets, and the good YES cap $16\mu(n+1)$ is
polynomial. `repetition_budget` proves
$2^n((0.98\mu)^{-(n+1)}+(n+1)10^{-2(n+1)})<1$.
`choose_advice` fixes one string for all inputs. In `positive_few`
the compiler must supply an admissible count evaluator, encoded trials,
a common polynomial cap and the per-input error estimate just derived.
The theorem performs the simultaneous selection. These are the two
inclusions $\mathrm{UP/poly}\subseteq\mathcal N\subseteq\mathrm{FewP/poly}$
at the stated compiler interfaces.

**Why the all-advice interpretation fails here.** Give every one of
$2^n$ paths weight $2^{-n}$. Their sum is one. Even taking just one
ticket per path, the all-zero polynomial makes every ticket pass.
`wrong_advice` verifies the exact count, `zero_hash_field` covers any
encoding in any field with a test accepting zero, and
`exponential_survivors` proves eventual violation of every $(n+2)^c$
cap. The larger dyadic denominator only adds tickets. This is a
counterexample to the stronger guarantee for this thinning verifier.
It does not rule out another verifier for the language.

For positive polynomial-bit rationals one may instead clear a
denominator per vertex. The resulting nonnegative path count has
values zero and a length target, with the latter supplied as advice
in the advised setting. The reference for the unadvised positive
class $\mathrm{LWPP}^+$ is
[Hemaspaandra et al., §6, Definition 6.1 (page 17)](https://arxiv.org/pdf/1711.01250#page=17).
The real-parameter argument above needs no polynomial bound on the
original entries.

### One oracle for both strict inclusions

Use two tagged row languages, each asking if a given row is nonempty.
A row has $M=2^n$ cells. A small row has size zero, one or two,
so guessing a cell gives a FewP test. A large row has size zero or
$D=2^{\lfloor n/3\rfloor}$, so weighting each occupied cell by $1/D$
gives an exact positive test. The oracle model permits deterministic,
adaptive queries on a fixed guessed path, counting lengths and
allowing queries to other rows. The next two tests hold outside
data fixed and use at most $s\ge1$ queries per path.

* Mix the three small sizes equally, uniformly within a size. A
  nonzero total on empty already fails. Otherwise each positive
  transcript on singleton $i$ must have read $i$ affirmatively.
  A good singleton has total in $[0.8,1.1]$. `transcript_loss` bounds
  the sum of its exposed path weights over possible second cells by
  $1.1s$. For a random other cell, Markov bounds the probability of
  losing more than $0.1$ by $11s/(M-1)$. In the two directions the
  combined loss probability is eventually at most $1/10$. On surviving
  transcripts the two affirmative sets are distinct, so their weights
  add. `surviving_pair` forces a pair failure. The resulting lower
  bound on pair failure is one minus twice the singleton failure rate
  minus the loss probability. `small_row` concludes mixture failure
  at least $1/20$.
* Mix empty and a uniform large row equally. Unless empty passes and
  at least half the large sets have exactly one accepting path, the
  desired bound is immediate. Take $t=\lfloor D/(4s)\rfloor$ and a
  random common core of $D-t$ cells. Independently draw two petals
  of size $t$ from the complement. Conditional on a good union, a
  uniform petal contains a specified affirmative cell and no other
  affirmative cell with probability at least
  $(t/D)(1-(s-1)(t-1)/(D-1))\ge1/(16s)$ by `petal_hit`.
  Conditional independence and `conditional_petals` give joint
  success at least $(1/(32s))^2$. Petal intersections and cross
  queries have total probability at most $(t^2+2st)/(M-D)$ by
  conditioning on one petal at a time, eventually at most
  $1/(2048s^2)$. Recombine a uniform $t$-subset of the disjoint
  petals with the core, resampling on collision. Permutation symmetry
  gives a uniform row. Both distinguished cells survive with
  probability at least $1/6$. Their two transcripts force ambiguity.
  Including the mixture factor, `large_row` proves failure at least
  $1/(32768s^2)$.

The transcript and sampling interpretations, including the disjointness,
recombination and asymptotic rarity premises, are paper steps. In both
tests use $\epsilon=1/(32768s^2)$. From $N=2^n$ independent rows
select $l=\lfloor N\epsilon/(1000s)\rfloor$ uniformly. Abort a path
before reading a different selected row. Given the outside rows and
the selected set, each restricted test uses its own independent row.
For the failure count $F$, `independent_rows` uses factorization to bound
$\mathbb E 2^{-F}$ by $(1-\epsilon/2)^l\le e^{-\epsilon l/2}$.
Markov and `restricted_rows` give
$\Pr[F\le\epsilon l/2]\le e^{-\epsilon l/8}$.

On a successful block, conditional on a selected row, a path touches
another selected row with probability at most $s(l-1)/(N-1)$.
`cross_row_loss` bounds the expected loss by $0.045\epsilon l$.
Every failed restricted test costs at least $0.18$ weight, since
$0.98-0.8=0.18$ and restriction cannot increase a positive sum.
For UP the corresponding loss is one. Thus Markov discards at most
half the successful mass. `advice_elimination` proves the full-block
bound $2\exp(-\epsilon l/8)$ from these estimates. A rounded description
has polynomially many bits even when the original real parameters
depend on the oracle. Thus eventually the product of the number of
descriptions and the probability bound is below one. `block_defeat`
then defeats all descriptions simultaneously.

Enumerate the two tags and successive polynomial size bounds. Choose
lengths beyond every frozen query, use the finite defeat on a fresh
block, and freeze through the new query bound, defaulting other cells
to empty. In Lean, `diagonal` constructs the limit oracle from a
finite-prefix extension property. `single_oracle` gives
$\mathrm{UP}^O/\mathrm{poly}\subsetneq\mathcal N^O\subsetneq
\mathrm{FewP}^O/\mathrm{poly}$ for one oracle under the inclusions,
tag membership, enumeration and fresh-extension hypotheses. One can
parameterize by bit sequences decoded into legal rows so that arbitrary
sequences always respect the promised sizes. A finite stage fixes the
whole code of each row it needs. This encoding, unrolling machines and
supplying fresh blocks to the interface remain on paper.

Unrelativized, a length-padded SAT reduction can encode an advised
verifier circuit with its witness free. Given completeness and closure
under prepending that deterministic reduction, `sat_transfer` proves
$\mathrm{SAT}\in\mathcal N\Rightarrow
\mathrm{NP/poly}\subseteq\mathrm{FewP/poly}$.
Neither the SAT hypothesis nor an ordinary separation follows here.

## 2b. Uniform signed networks

A deterministic generator prints the network, scalar encodings and
wire names from $1^n$. Use either logspace or polynomial time throughout.
`BitsOf` extracts exact bit-valued functions. `LengthGaps` requires a
GapP evaluator and an allowed nonzero integer target computed from
length. Under the respective path and tableau hypotheses the
identifications are as follows.

| Scalars | Logspace generator | Polynomial-time generator | Interface |
|---|---|---|---|
| Binary field | $\oplus\mathrm P$ | $\oplus\mathrm P$ | `parity_uniform` |
| $0,\pm1$, binary integers, Gaussian integers or a fixed integral alphabet containing $0,\pm1$ | SPP | SPP | `signed_uniform` |
| Explicit binary rationals | $\mathrm{LWPP}_{\mathrm L}$ | LWPP | `rational_uniform` |

For the forward compiler, guess the internal bits once. In the binary
field count nonzero products modulo two. In the signed case take the
integer component, split by sign and guess an index below its magnitude
to implement multiplicity. For Gaussian integers take the real component
after multiplication. For rationals use one denominator per vertex
clearing all its entries. `denominator_product` verifies the product
identity. The length target must be computable within the chosen
uniformity bound. The logspace application uses uniform iterated
multiplication as in
[Hesse, Allender and Barrington](https://people.cs.rutgers.edu/~allender/papers/division.pdf).
Conversely print the transition tableau, pin unused guesses and form
equality trees for copies. Subtract two path counts with a sign bit.
For nonzero length targets multiply by their reciprocal. These resource
and translation arguments are hypotheses of the three equalities.

For fixed finite alphabets one can represent multiplication on a
basis starting with one over a rational function field. Specialize
the finitely many matrix entries at integers avoiding the common
denominator. Use the subring generated by the entries where the
specialization is defined. A homomorphism from the entire original
field to the rationals need not exist. `matrix_specialization` proves
that for an available matrix representation into rational matrices,
scaling every factor by $d$ turns an identity with $v$ factors per
term into diagonal value $0$ or $d^v$. `alphabet_specialization`
handles the scalar case with integer numerators. Choosing the
transcendence basis, producing a specialization, clearing its
denominators and guessing intermediate basis indices are paper steps.

For a fixed algebraic-integer alphabet, monic relations bound the
necessary exponents in a spanning set of monomials. The generated
ring is finite free as a torsion-free finitely generated abelian group.
`reciprocal_obstruction` uses integral closedness to exclude $1/k$
for $k>1$. `primitive_one` transfers this to any characteristic-zero
field, so one is primitive in this lattice. Extending it to an integral
basis by the integer basis theorem gives integer multiplication
matrices. This final basis construction is a paper step. The reverse
SPP construction needs the signed unit entries in the alphabet.

## 2c. Two bounds for existential traces

Let $n$ be the input length, $m$ the witness length and $S$ the binary
gate count of the verifier. Require one deterministic trace per fixed
assignment and count equality copies and terminals.

### Integer isolation

Choose six independent uniform check sockets for each of $2j$ columns
among $j$ checks. For a kernel vector of weight $u$, every occupied
check has even positive multiplicity. `six_sockets` forces at most
$3u$ occupied checks. `socket_count` counts maps to a fixed set of
$3u$ checks. For $3u\le j$, the paper union bound over supports and
check sets is
$$
\binom{2j}u\binom j{3u}(3u/j)^{6u}
\ \le\ (54e^4(u/j)^2)^u.
$$
`socket_union` proves the normalization with $x=u/j$ and $C=e/x$.
Choose a fixed relative distance small enough that the bounds sum to
less than one. Kernel dimension is at least $j$. Keep independent
original checks and complete them by information coordinates. This
gives an invertible sparse square system with unused information
coordinates pinned to zero. `transpose_unique` proves unique solutions
both for this matrix and for its transpose. Selecting the code and
converting sparse equations to XOR and equality trees of linear size
are paper steps.

Encode the witness, pad by the same number of zeros and XOR a fixed
number of samples per preliminary bit. Apply the transpose code for
$k$ bits and a uniform shift. For distinct witnesses the padded
relative distance lies in $[\delta/2,1/2]$. With $a$ samples each
independent preliminary sign bias is at most $(1-\delta)^a$.
A nonzero output character sees at least $\delta L_k$ independent
bits. Choose $a$ so each nontrivial character bias is at most $2^{-k}$.
Given this estimate and character expansion, `character_collision`
bounds the collision probability by $2^{1-k}$. The independent shift
makes either designated image uniform even conditional on the difference.

For $s$ accepting witnesses choose $4s\le2^k\le8s$. A union bound
against competitors gives singleton probability at least
$s2^{-k}(1-(s-1)2^{1-k})\ge1/16$ by `isolate_rate`.
`list_exponents` and `trial_list` give a common list of $16(n+1)$
trials at each of the $m+1$ scales from 2 to $m+2$.
For this application only the inputs in a given scale enter its
trial lemma. An empty witness string can use a deterministic test.

`signed_or` computes $1-\prod_i(1-c_i)$ when at least one count on
YES is one and all counts on NO vanish. Active branches contribute
negative counts. Inactive branches pin the private witness to zero,
keep the unique deterministic trace and ignore its output. The outer
constant branch forces all inner branches inactive. `pinned_witness`
checks the inactive contribution one, active contribution minus two,
an integer hit alongside a count of two and the zero binary case.
The volume bound from this implementation is
$O((n+1)(m+1)(S+n+m+1))$.

### Binary functional fingerprints

Over a binary field of size $2^h\ge2m+2$, form the sum of the squarefree
monomials of the accepting witnesses. Their exponent vectors identify
the witnesses. `no_cancellation` extracts coefficient one at any chosen
witness and bounds total degree by $m$. This is formal nonvanishing
even in characteristic two. `fingerprint` applies the finite
Schwartz–Zippel theorem to bound vanishing probability by $1/2$.
A uniform binary linear functional is one on a fixed nonzero value
with probability half, by pairing functionals that differ there.
Thus a trial succeeds with probability at least $1/4$. The same list
lemma gives $4(n+1)$ tests for all YES inputs. `functional_parity`
allows summation inside the functional and `signed_or` combines the
resulting bits. There is no uniqueness requirement on the surviving
monomials.

Take $h=\lceil\log_2(2m+2)\rceil$. Reject any selected zero factor,
sum hardwired discrete logarithms modulo $2^h-1$ for the rest, and
look up the functional of the resulting power. `discrete_product`
gives the exponent identity. On paper, each modular addition costs
$O(h)$, the multiplexer costs $O(2^h)$ including copies, and the
discrete logs are nonuniform constants. This gives
$O((n+1)(S+n+(m+1)h))$. With $m+1,S+n\le C(n+1)$, `short_volumes`
bounds the two numerical bills by $32C^2(n+1)^3$ and
$8C(n+1)^2h$. The cubic and quadratic-logarithmic conclusions apply
to short verifiers under the specified gate costs.

## 3a. Which fixed-matrix bill is obstructed?

Let $H(q,T)$ be the maximum over binary $q$-square matrices of the
minimum normalized graph volume $v_t(B)/(tq)$ over $1\le t\le T$.
For complete multiplication decompositions use bases $b_i$, aspects
$K_i$, dimensions $D_i=b_i^{1+K_i}$, ranks $R_i$ and variable work
$E_i$ per fiber. Put $\rho_i=R_i/D_i$, $e_i=E_i/D_i$,
$Q=\prod b_i\ge q$, $A=\prod b_i^{K_i}$ and
$P=(Q/q)(A/\min(A,T))$. The fixed left coefficients may be
precomputed. All right encoders, output decoders, copies and diagonal
slots must be paid.

With the decoder order reversed, the number of fibers at stage $i$
is $\prod_{h<i}R_h\prod_{h>i}D_h$. Dividing by the product of dimensions
is `mixed_fiber`. Expanding the multiplication identities on matrix
units and padding on paper gives the sufficient bill
$$
\mathcal F=1+P\left(\prod_i\rho_i+
          \sum_i e_i\prod_{h<i}\rho_h\right).
$$
`geometric_bill` handles repeated bases and `swap_cost` compares two
adjacent orders. For the finite premium restrict the left factors
to multiplication by elements of a binary field of dimension $b$.
Every nonzero scalar has rank $D$ on the right array, while each
left linear functional is nonzero on at most $2^{b-1}$ such scalars.
The resulting rank-sum premise $(2^b-1)D\le R2^{b-1}$ implies
$\rho\ge3/2$ by `rank_premium`. This use of field multiplication and
the full decomposition are model inputs.

When every nonzero occurrence is billed, fix a single right matrix
unit and vary the left matrix. Its $b$ output bits are arbitrary and
are determined by the incident terms. For a single scalar output,
vary its length-$b$ dot-product coefficients. Evaluating on the
basis vectors recovers the coefficients from the incident linear
forms. In either case the information passes through the incident
bits. `occurrence` proves the injection bound from this recovery
property, and `list_charge` sums it to at least $bD$ uses.
A one-sided occurrence bill therefore has $e_i\ge b_i$.

Write $c=\log_2(3/2)$, $W=\log_2 q$ and $L=\log_2\mathcal F$.
At zero-based stage $i$ the bill includes at least $b_i(3/2)^i$.
Summing the log bounds and completing a square gives
$W\le jL-cj(j-1)/2\le(L+c/2)^2/(2c)$.
`occurrence_floor` proves the explicit lower bound
$2^{\sqrt{2cW}-c/2}$ from the padding and stage charges.
It applies in every paid order under full occurrence counting.
Specialization-dependent decompositions and shared intermediate
sums need separate analysis. This does not lower-bound $H$ itself.

For shared encoders and a repeated base with $j\ge1$, the geometric
sum and $\rho\ge3/2$ put the above bill within absolute factors of
$P\rho^j(1+E/R)$. `shared_frontier` splits its logarithm exactly.
A polynomial-in-$W$ certificate thus needs and suffices to have
$\log P+j\log\rho+\log(1+E/R)=O(\log W)$ in this model.
With an additional book charge $\rho_i\ge b_i^{1/(4K_i)}$,
`mixed_aspects` gives $\sum_i(\log b_i)/(4K_i)\ge W^2/(4\log A)$
by Cauchy. The stronger aspect restriction uses the extra charge.
Neither a fast shared encoder nor a general lower bound follows
from the rank premium alone.

## 3b. Nonlinear embeddings, windows and streaming

Work over the binary field. `Circuit` recursively exposes the first
binary AND and lets the remaining circuit use its value as a fresh
input. All affine operations are free. Use the finite-difference
degree of Track 105. In `substitute_gate` write the next function as
$g(x,0)+u\Delta_u g(x,0)$. Substitution of a product of affine forms
for $u$ raises degree by at most one because the difference has
already lowered degree. `circuit_degree` gives degree at most $s+1$
for $s$ ANDs, allowing reuse of every previous AND.

For $q>0$ the graph bit $g_B=[y=Bx]$ is a product of $q$ affine
conditions. Pin $x=0$. Exactly one $y$ is accepted, so its sum over
the $q$-cube is one and degree is at least $q$. `graph_gates` and
`exact_graph` give degree $q$ and minimum $q-1$ ANDs.
For
$$
h_B(c,x,z,y)=c+[y=Bx+z\odot x]
$$
toggling $c$ balances, and $c=z=0$ recovers $g_B$ by `balance_pin`.
Pay $q$ products for the coordinate bank and $q-1$ to conjoin the
tests. At $c=y=0$, summing first in $z$ gives $\prod_i x_i$, then
summing in $x$ gives one. `quadratic_parity` and `exact_balanced`
prove degree exactly $2q$ and the matching AND lower bound.
`balanced_gates` realizes $2q-1$ ANDs. The pin works in every copy
of a batch. In the trivalent model, realizing such pins with the
stated volume overhead is a separate recovery premise.

`window_transfer` applies Track 103 maximization once to choose one
matrix working for every batch in the given finite window. The cost
comparison transfers to any embedding satisfying recovery at that
batch. `common_window` takes a bound attained by a member at each
length and an upper witness batch for each member. It proves the
eventual small-ratio condition equivalent to absence of a fixed
positive ratio infinitely often for one member per length working
across its window. Nonempty slices and attainable extrema are
required as stated. A different witness for each polynomial window
would not meet a simultaneous all-windows requirement. The Stage 1
packing of geometrically decreasing blocks for that stronger setting
requires the extra closure and padding arguments on paper.

Finally, assume an actual chronological history ordering, including
formal intermediate inputs, with past-to-future rank at most $d$.
Represent the past contribution in a chosen basis. An independent
new column appends a coordinate (`independent_input`). A dependent
column adds its precomputed coefficients times the new bit
(`dependent_update`). `emit_row` evaluates a row and restricts the
remaining contribution. `delete_row` injects the kernel created by
deletion into one bit, so one discarded coordinate suffices. Fold
its expansion into the rest by the same dependent update. Unchanged
coordinates are wires. With precomputed bases, charged copies and a
local bound of $3\,\mathrm{rank}+3$ per event, `stream_cost` totals
at most $3\,\mathrm{events}(d+1)$. Constructing the ordering and
bases and realizing these operations and feedback as trivalent
graphs are model steps. Small cut rank is a sufficient bypass.
Triangularity or a linear AND count alone supplies no such rank bound.
