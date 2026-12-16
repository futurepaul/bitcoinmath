# Track 109 · Seam 23B proof draft

This draft accompanies [the kernel signatures](BRIEF.md) and the
[replay record](TRACK109_LEAN_STATUS.md). The frozen reference is the
[Stage 1 report](../../blueprints/seam_23b_nonneg_volume_n_closure_and_lower_bounds/SEAM_REPORT.md)
at `1cfca174e0e6071c7e617c7b6567f07ed177ae3c`. The earlier precision,
restriction and symbolic equality arguments are from **Seam 22C, Track 106,
commit `cc6eff02ec3de990d04063affabbcc6eb5c2171c`**, sections 2.1–2.2
and 1.5. The commit identifies that source independently of this checkout.

## Scope and conventions

A binary wire has two states. A table has at most three indices. Each
internal wire pairs two indices and is summed once. Each named exterior
wire ends at one table. Volume counts vertices, internal wires and exterior
wires with coefficient one each. A promise places no constraints on the
other entries. A batch allows arbitrary connections between copies.

Write $\mathcal N$ for polynomial nonnegative real volume on total Boolean
tables and $\mathcal B=\mathcal N\cap\mathrm{co}\mathcal N$. Advice means
one designated string per length. Every correctness, count and running
path guarantee concerning advice is required on that string. The
competing-prover argument explicitly treats incorrect candidate advice.
Logs for counting are binary. Lean uses natural logarithms for entropy,
so one bit has entropy $\log 2$ there.

The capstone `RhoFloor.Track109.track109_master_capstone` conjoins the
finite theorems and the indicated limit, recursion and class-transfer
theorems. There are three important interfaces.

* `Diagrams` records partitions, wire counts and restricted contraction
  witnesses. The passage from a raw list of wired tables to those data is
  given below. Lean proves the minimization over these data and evaluates
  the two explicit networks separately.
* Oracle stages use row laws, bounds on the probabilities of restricted
  computations and locality of updates. The construction of the machine
  descriptions, the coupling of rows and the choice of encodings are
  mathematical arguments here. The class predicates in `Games` are
  parameters. In particular the Lean statements do not define a universal
  oracle Turing machine.
* The two-witness lower bound takes the rectangle approximation in
  Stage 1 equation (6) as an input. Its analytic derivation, the graph
  families and the conversion of a streaming algorithm into gates are
  given on paper. The transfer to a common exterior graph uses the
  deterministic Fourier circuit bound as a comparison input.

## 1. Precision, counting and linear ambiguity

Represent a path by an enable bit and a subset of polynomially many
nonnegative weights. A Boolean computation of these selectors has a unique
trace for any given path. Summing its product of selected weights gives
the contraction. Disable any path using a zero entry. With unit weights
the YES count is one. For rational weights, clear every denominator and
multiply by the corresponding denominator on paths omitting a factor.
The resulting integer multiplicity has a unique implementation by a
fixed-width integer strictly below it. A length-dependent positive scalar
recovers the bit from a count in $\{0,D\}$, as in `rational_row`.

### Advising small numbers

Every enabled positive path has log weight $b\ell\le 0$, where $b$ is
its incidence vector. For $2^h$ candidate paths use
$H=h+\lceil\log_2(64/\eta)\rceil$ and a dyadic grid of mesh
$\eta/256\le\gamma\le\eta/128$. Require each log above $-H$ to stay in
its closed grid cell, and all others to stay below $-H$. The old vector
is feasible. A least-norm solution exists by compactness after bounding
its norm by that of the old vector. Its orthogonal component outside the
span of tight normals would allow a small norm-decreasing step since the
system is finite. For independent tight rows $A$ the answer therefore is
$A^\top(AA^\top)^{-1}d$. Empty rank gives zero. With $r$ independent rows
and $a$ parameters, determinants have at most $r!$ signed terms with
entries bounded by $a$ in the Gram matrix. Clearing the common grid
denominator in $d$ costs its bit length once in each replaced column.
This gives polynomial advice even with exponentially many constraints.

`tight_rows` checks the inverse formula on the tight system.
`log_cell` uses natural logs, for which the binary mesh scales by
$\ln 2<1$. The cutoff loses at most $2^{h-H+\gamma}$. To use
$\eta=2^{-p}$ set $\gamma=2^{-p-8}$. Round each retained reconstructed
log down to the dyadic grid of mesh $\gamma$, then write it as an integer
plus a binary fraction with $l=p+8$ bits. Store each $a_j=2^{2^{-j}}$
rounded down to $\hat a_j$ on a grid of mesh
$\delta=2^{-l-\lceil\log_2 l\rceil}$. Since $a_j\ge1$, the ratios
$w_j=\hat a_j/a_j$ lie in $[0,1]$ and satisfy $1-w_j\le\delta$.
Applying `product_loss` to these ratios over the selected bits bounds
the **relative** product loss by $1-\prod_j w_j\le l\delta\le\gamma$.
The shift and products fit the budget in `bit_schedule`. Flooring the retained
weights on a common dyadic grid loses at most one grid unit per path.
`exponential_precision` proves that last estimate for arbitrary path
weights, including zero preservation. `precision_budget` sums additive
and multiplicative errors. The tight-row selection and bit complexity
argument above are needed to obtain a succinct implementation of the
pathwise floors.

### One selection

Use accuracy $\eta/4$ and simultaneously scale all integer multiplicities
and the denominator $D$ so that $D\ge D'$. Choose $k=2(n+1)$ and a
power of two $D'$ between $1024k/\eta^2$ and $2048k/\eta^2$. One ticket
consists of a path and a smaller integer. Retain each enabled ticket with
probability $D'/D$. There is no repetition coordinate.

For independent coins `tilted_coin` and `product_mgf` bound the centered
moment generating function by $\exp(\mu u^2)$ for $|u|\le 1$.
`moment_match` expands the power over ordered indices, including repeated
ones. `even_moment` bounds the term of degree $k$ in the even part of the
exponential at $u=\sqrt{k/(2\mu)}$. As $\mu$ is within $\eta D'/4$ of
$D'$ on YES, this parameter is at most one. The estimates give
\[
 \mathbb E(X-\mu)^k\le (2e\mu k)^{k/2},\qquad
 \Pr(|X-\mu|\ge\eta D'/2)
 \le \left(\frac{8e\mu k}{\eta^2D'^2}\right)^{k/2}<2^{-k}.
\]
The strict bound is `thinning_tail`. By `one_seed` the union over
at most $2^n$ inputs has mass less than one. `linear_ambiguity` gives
a positive count within $\eta D'$ and at most $8192(n+1)/\eta^2$ on YES,
and zero on NO.

Embed the ticket names in a field of size $2^w$ with $w$ at least the
name and denominator bit lengths. Accept a fixed fraction $D'/D$ of
field values for enabled tickets. `interpolate_tickets` realizes all
translations on the distinct names in an ordered $k$-tuple. Double
averaging in `uniform_translate` gives the independent law on those
names. `uniform_coins` pushes it to the required Bernoulli law.
`designated_polynomial` then selects **one** vector of $k$ coefficients
for the entire length. `binary_coefficients` supplies the finite field
cardinality equivalence. Basis products and the vector cost at most
$w^3+kw$ bits, bounded in `polynomial_seed`.

### Counting and smart queries

For $c\le b$, guessing an increasing list of $j$ accepting names gives
$\binom cj$. For a bit predicate $g$ of the count, `choose_gap` and
`gap_bits` establish
\[
 g(c)=\sum_{j=0}^b\binom cj
       \sum_{i=0}^j(-1)^{j-i}\binom ji g(i),\qquad
 |\Delta^jg(0)|\le 2^j .
\]
A sign and a smaller integer implement these multiplicities as a gap.
This yields $\mathcal N\subseteq\mathrm{FewP/poly}\subseteq
\mathrm{Few/poly}\subseteq\mathrm{SPP/poly}$ under the indicated
machine interpretation. `smart_promise` queries sizes $b,b-1,\ldots$
and stops at the first positive result. All sizes above $c$ have zero
solutions and size $c$ has exactly one. The proof never uses answers to
queries having several solutions. `transcript_product` verifies the
unique unit contribution when both answers have complementary tests.

## 2. A matching oracle obstruction

Take lengths $n=300j$, $Q=2^j$, $M=Q^{300}$, $D=Q^{100}$,
$\delta=Q^{-25}$, $\epsilon=Q^{-12}$ and $b=3j=\lfloor n/100\rfloor$.
At arbitrarily large such lengths every fixed polynomial query budget
$s$ is at most $Q$, by `polynomial_window`. These lengths suffice for
diagonalization. The rational language recognizes a uniform $D$-set
against an empty row by giving every marked guess weight $1/D$.

If failure on this equal mixture is below $\epsilon$, the empty row
passes. An accepting transcript includes the guess and all answers, with
inconsistent traces removed. Its positive cells are nonempty. A trigger
requires just those positive cells. With probability at least
$1-2\epsilon$ some trigger occurs on a uniform $D$-set $S$.

Use a uniform ordering of the $M$ cells. Take $S$ to be the first $D$
cells and $R$ the first independent binomial number of cells with mean
$(1-\delta)D$. Each particular set of a given size has equal conditional
probability, so $R$ has independent membership bits of rate
$p=(1-\delta)D/M$. The variance is at most $D$. Outside probability
$1/(\delta^2D)$ its size lies between $(1-2\delta)D$ and $D$.
Conditional on $S$ and this size, any chosen trigger loses at most
$2s\delta$ by uniform deletion. `uniform_hiding` computes the relevant
uniform incidence bill. `deletion_ratio` and `deletion_vanishes` show
that the sum of these errors is $o(\epsilon)$, leaving miss probability
at most $3\epsilon$.

`harris` inducts on independent bits. The covariance of the two
conditional means contributes $p(1-p)$ times the product of their
increments. `trigger_partition` chooses a minimal group reaching hit
probability $1/2$. Removing one transcript changes probability by at most
$p\le1/4$, so the group's miss probability is at least $1/4$. Harris
for the complementary events bounds the remaining miss probability by
four times the previous one. `grouped_product` constructs $b+1$ disjoint
groups and applies the increasing-event inequality to the product of
their indicators. The initial slack follows from `vanishing_groups` and
`scaled_witness`, since $3\epsilon4^b=3\cdot2^{-6j}$. The simultaneous
hit probability is at least $2^{-(b+1)}$.

Choose the first trigger separately in each group. Fix its positive
cells and all random coordinates except one of its negative cells.
Earlier triggers can appear when this cell changes from zero to one.
Hence its conditional chance of being one given selection is at most
$p$. `first_trigger_cell` gives the inequality before dividing by
selection mass, so null events are harmless. `negative_union` charges
$sp$ per group after summing over its disjoint selections. We never
condition on the other groups succeeding. Conditional on $R$ with
$|R|\le D$, filling the remaining cells hits a selected negative set
with probability at most $sD/(M-D)$. Thus the probability of excess
accepting guesses on $S$ is at least
\[
 2^{-(b+1)}-\frac1{\delta^2D}-(b+1)\left(sp+\frac{sD}{M-D}\right).
\]
True transcripts for the same guess agree by determinism. The expression
exceeds $2\epsilon$ by `poison_bill` and `scaled_witness`. This
contradiction is the numerical step in `matching_order`. The final
row still has exactly $D$ marks, so the obstruction applies to rational
weights. The lower bound is linear along the defeating lengths.

## 3. A common oracle, SAT transfers and a separate sampling barrier

Use independent, separately tagged row tests at fresh lengths.

* An accepting path on empty persists with probability at least $1-sd/M$
  on a uniform $d$-set. Otherwise the emptiness verifier already fails on
  empty. Use $d=1$ to put the positive language in UP and defeat NP for
  its complement. `empty_failure` gives the local constant.
* Hide a single uniform mark in one of two equally likely banks.
  Guessing its address verifies either sign unambiguously. A deterministic
  empty transcript sees it with probability at most $s/M$, giving
  `bank_failure`.
* Mark each of two banks independently with probability one half. If
  failure is below $1/40$, empty passes, and each marked singleton passes
  with probability at least $0.9$. Its positive paths saw the mark.
  Adding the other mark loses expected mass at most $1.1s/M$. Therefore
  with probability at least $0.8-22s/M$ each good singleton retains
  at least $0.7$. The two sets of surviving transcripts are disjoint.
  `disjoint_retention` and `or_failure` contradict the allowed pair
  value of at most $1.1$.
* Include the rational bounded-ambiguity test of section 2 in the same
  schedule.

### Eliminating all descriptions

Sample $M$ independent rows. Select $\ell=\lfloor M\epsilon/(1000s)\rfloor$
rows uniformly. Abort computations immediately before a query to a
different selected row. Given the choices and the remaining data the
restricted tests are independent. `product_tail` and `restricted_rows`
apply the exponential moment at $-1$ to the number of failures and
bound its lower tail at $\epsilon\ell/2$ by $\exp(-\epsilon\ell/8)$.

In a globally successful computation each designated path is lost with
probability at most $s(\ell-1)/(M-1)$. Keep one path for an existence
test and the computation for a deterministic test. Removal preserves
an upper count bound. For rounded positive mass, the expected loss is
at most $1.02s(\ell-1)/(M-1)$ and failure needs at least $0.18$ loss.
`abort_weight` bounds each row's failure by $\epsilon/4$. Markov leaves
at least half of the subsets with few failures. Thus `global_success`
bounds success of the description by $2\exp(-\epsilon\ell/8)$.
`multirow_scale` gives $\epsilon\ell\ge Q^{275}/1000-1$, overwhelming
the number of **bits** in a description. The precision argument ensures
that rounded descriptions of real weights are also covered.

Enumerate the tests and increasing polynomial bounds repeatedly. Choose
each length beyond the previous frozen addresses. Complete all other
answers through the current query bound consistently, using the
canonical mark on mandatory rows. The bound holds for every fixed old
prefix. `advice_exponent` and `eliminate_advice` select a defeating
extension. `advice_diagonal` recursively constructs the stages and
`single_oracle` takes their common limit using locality. Here the input
to `advice_diagonal` is the per-description tail bound on a legal update,
with an arbitrary old prefix. One can ignore old answers outside the
frozen segment when generating this update.

Applying `oracle_classes` to these four tags yields
$\mathcal N^O\ne\mathrm{co}\mathcal N^O$, failure of binary OR,
failure of XOR by fixing one input to the constant one, and
$\mathrm P^O/\mathrm{poly}\subsetneq\mathcal B^O$. The OR language
itself has a two-guess verifier. These are relativized conclusions.

### Designated advice for SAT

One-sided membership of SAT gives the reverse inclusion from NP/poly
by padding the circuit constraints of the advised verifier and pulling
back the SAT representation. `one_sided_sat` uses this reduction interface
and the count inclusions to identify all three predicates. Applying the
one-selection construction at the original length gives the same smart
PromiseUP access. For distinct $m$-bit outputs, membership of a label
is itself an NP/poly predicate. At accuracy $\eta=2^{-m-p-3}$ multiply
by $1+2\eta$ and clear denominators. `lift_accuracy` gives multiplicities
between $D$ and $(1+2^{-m-p})D$ for every present label. `high_bits`
recovers the number of labels by integer division and preserves zero.
`hashing_window` and `isolation_sampler` record the accuracy and
isolation inequalities for the additional promise-oracle simulation.

For two-sided membership, complementary verifiers put coNP in NP/poly.
For $\exists u\,\forall v\,\exists w\,R(x,u,v,w)$ let $A(d,u,v,z)$
verify the absence of $w$ using one designated $d$ for all $u,v$.
The first player sends $u$, the other only $d$. The two parallel NP
questions are
\[
  \exists u',v,z,w\ A(d,u',v,z)\land R(x,u',v,w),
  \qquad \exists v,z\ A(d,u,v,z).
\]
The second player wins exactly on NO, YES. On true inputs the winning
$u$ makes a YES to the second imply a YES to the first for **every**
proposed $d$. On false inputs the designated string wins against every
$u$. `competing_provers` proves both statements. `finite_competition`
uses $R=(u=v\lor x)\land(w=v)$ and
$A=(z=0)\land(d\lor(u\ne v\land\neg x))$, with $d=0$ designated.
Both outcomes and a wrong advice string are evaluated.

`game_flip` exchanges the players. With arbitrary final Boolean
postprocessing the two answers can be guessed, witnessing positives and
universally checking negatives. This puts the referee in both second
levels and the game in both third levels by merging like quantifiers.
`uniform_hierarchy` formalizes the induction given those simulation,
complement and merge properties. This uniform PH consequence uses only
the designated-advice guarantee. One-sided SAT membership alone gives
no such conclusion here.

### Separate oracle for sampling

Give every free row one uniform address and a fair label. Encode each
existential oracle circuit in a longer tagged row with an independent
address and its correct answer as label. The row length exceeds the
description and every query length it can make, so the labels are
defined inductively. `two_sided_row` verifies the uniqueness property
on both sides. Consider all $M=2^n$ inputs to one deterministic circuit
with $T=Ms$ queries. Record times and labels of first address hits of
distinct long rows, even on a wrong proposed label. Replaying the
record determines the output vector and all recorded addresses.

Up to $k=\lfloor M/n\rfloor$ hits, the possible output vectors number at
most $\sum_{i\le k}\binom Ti2^i$. With at least $k$ hits the first $k$
records fix independent addresses with success at most $2^{-nk}$.
`sampler_barrier` combines the two bounds after division by $2^M$ and
$2^{nk}$ respectively. `sampler_example` checks a finite instance.
Since $\binom Tk\le(eT/k)^k$, the record length is $o(M)$ for any
fixed polynomial $s$. Union over descriptions and summation over
lengths exclude eventual deterministic success. Coin fixing would turn
a constant-success verified sampler on nonempty inputs into such a
circuit. This oracle is separate from the common non-closure oracle.

## 4. Unrestricted trivalent volume

Take the truth table with ones at
$0,3,5,7,8,9,10,12$, indexing $a,b,c,d$ from most to least significant.
The integer mask is `0x17A9`. The common matrix, in $ab$ rows and $cd$
columns, has rows `1001`, `0101`, `1110`, `1000`.

### Attainment by explicit networks

`signed_witness` contracts
$\sum_{i,j}(A_aB_b)_{ij}(C_cD_d)_{ij}$. Write matrix entries in
row-major order.

| Site | Bit zero | Bit one |
|---|---|---|
| $A$ | $(1,0,0,1)$ | $(0,-1,1,-1)$ |
| $B$ | $(1,0,0,1)$ | $(-1,-1,-1,0)$ |
| $C$ | $(1,0,0,0)$ | $(0,1,1/2,-1)$ |
| $D$ | $(1,-1,0,-1/2)$ | $(0,-1,1/2,-1)$ |

The four internal bits and four exterior bits give cost $4+4+4=12$.
The entries are rational and hence embed into $\mathbb C$.

For `positive_witness` encode a binary matrix by
$\sum_{ij}2^{2i+j}M_{ij}$. The six pairs of masks are
$(9,4),(9,2),(12,1),(2,9),(3,9),(6,8)$. With the selector bit
written as a subscript, the summand is
\[
 A_a(i,u) B_b(u,j) C_i(k,v) D_j(v,l) E_d(k,w) F_c(w,l).
\]
The last two selectors occur in **$d,c$ order**. Summing over all seven
internal bits gives cost $6+7+4=17$. The kernel checks all sixteen
entries of each construction and the binary range of `switch`. In
particular the sum on a positive input has exactly one contributing
internal assignment. `tensor_witness` multiplies the constructions for
any number of copies.

### Forbidden cycle

Nonnegative contraction is positive exactly when all four factors are
positive for some choice of internal bits. `support_of_cycle` proves this
over real weights, including zeros. Use the order $A,B,C,D$ around
the cycle, with boundary indices $i,j$ at the endpoints of the path
through the first three sites. For fixed supports $A,B,C$, let
\[
 T_{abcij}=\bigvee_{u,v} A_a(i,u)B_b(u,v)C_c(v,j).
\]
A zero entry forces $D_d(j,i)=0$ wherever $T_{abcij}$ holds. Set all
other entries of $D$ to one. This largest legal choice dominates every
feasible fourth support. It suffices to disprove it on one required one
for each triple.

`Cycle` encodes every triple in parallel. At bit position $r<2^{24}$
the 24 bits of $r$ are precisely the three local supports. The lemmas
for `stripe` establish the bit interpretation by induction. `cycle_check`
transfers any putative realization to a surviving bit. `forbidden_cycle`
reduces the three surviving masks to zero in the kernel. `cycle_rotation`,
`cycle_reversal` and `all_orders` cover all labelings since cycles on four
distinct labels have three orders modulo rotations and reversals. The
independent Python check also verifies the 24 permutations. The frozen
probe uses a different search by two-site images.

### From wiring to the cut interface

For a block of sites let $e$ count its exterior legs and $d$ count
them together with all wires leaving the block. Wires internal to the
block, including loops, are summed inside it. Let $w(P,Q)$ count the
wires between distinct blocks, with diagonal zero. The empty block has
degree zero. A `Fits` partition covers all sites, has disjoint blocks
and has $d\le3$ on every block. For every such partition the following
facts supply `Diagrams`.

1. Each exterior leg is counted once. Each between-block wire is counted
   twice in the row sums, and the number of these wires is at most the
   original internal count. Merging two blocks reduces the sum of their
   degrees by $2w(P,Q)$.
2. Reindex a full internal assignment by cut bits and the remaining bits
   on each side. With the cut fixed the product splits. `cut_product`
   proves the resulting matrix factorization given this reindexing.
   Pinning exterior bits and taking submatrices retains the factorization.
   Swapping sides transposes the two factors. Unused binary indices can
   be padded by forcing zero.
3. A singleton leg exposes the selected two-by-two minor in `singleView`.
   For three legs on one block, a $3$ versus $1$ split can be transposed.
   If the three span copies, some copy contributes just one leg.
   Pin every other copy to `0000`, whose value is one. Two legs from
   one copy expose one of the three pair matrices, up to transpose
   and order. Two from different copies expose a product of singleton
   minors. Two one-leg blocks together have at most $4-2w(P,Q)$
   remaining internal ports.
4. For a path of three one-leg blocks there are at most two remaining
   ports. If the three legs span copies, they give either a pair and a
   singleton or three singletons. The restricted matrix contains the
   corresponding Kronecker minor in `MixedCut`. Otherwise contract the
   complement into a fourth nonnegative site, leaving the fourth bit
   of this copy free. In other copies leave one bit free and pin the
   other three to zero. This is `Pin`. A direct edge closing the three
   blocks can be opened by inserting an equality in the fourth table.
   Missing ports use a zero pin. `pin_fourth` specializes all other
   copies to `0000` and contradicts `all_orders`.

These are necessary local factorization data. The interface is a relaxation
of raw networks. It imposes no consistency between different factorizations
beyond the listed conditions. A lower bound for the relaxation applies
to the raw model via the preceding construction. The Lean lower bound
starts with this interface. In particular no hypothesis specifies the
rank of a cut, the number of exterior sites, the shape of a minimal
graph or the desired lower bound.

### Minimization and the batch ratio

The singleton minors have nonzero determinant. `pair_entries` and
`pair_ranks` give ranks $4,4,3$ in characteristic zero. `mixed_ranks`
uses Kronecker determinants to give ranks $4$ for two singletons, $6$
for a three-by-three pair minor times a singleton, and $8$ for three
singletons. A $k$-wire factorization has rank at most $2^k$ by
`cut_rank`. Consequently a bridge cannot implement a pair versus a
pair, a block cannot have two or three legs, and a mixed triple cannot
pass through two wires. These deductions are `bridge_exclusion`,
`leg_limit` and `mixed_exclusion`.

Choose a partition with the fewest trivalent-or-smaller blocks.
`coarsen` merges two blocks whenever their union fits. A block of degree
at most two with a neighbour can therefore be merged. A block with a
leg needs an internal port by singleton rank. An isolated scalar can
be absorbed, and the positive number of legs excludes a lone scalar.
Every remaining block has degree three.

There are exactly $4t$ one-leg blocks. If one had only one-leg
neighbours, two parallel wires to the same neighbour would contradict
the pair cut. Distinct neighbours would give a prohibited triple by
the preceding cases. Thus each one-leg block consumes a port of a
zero-leg block. `chain_count` sums this charge even for arbitrary
connections across copies. The degree sum forces an even number $2s$
of zero-leg blocks, hence $4t\le6s$ in the nonnegative case. There
are $4t+3s$ remaining internal wires. The price is at least
\[
 (4t+2s)+(4t+3s)+4t=12t+5s .
\]
Without positivity the same reduction gives $s\ge0$. `reduce_diagram`,
`volume_bounds` and `positive_volume` prove the inequalities for
arbitrary initial vertex and wire counts.

`batch_layout` exhibits feasible data by taking disjoint copies of
the square and the six-site graph. For these examples the interface
only needs the singleton partition, so its degree test assigns four
to the excluded blocks. The direct contractions above witness actual
realizability independently. `attained` proves existence of minima in
the cut model and the rational ratio, and `exact_minima` specializes
the first two positive minima. Together with the wiring argument they
give, for every $t\ge1$,
\[
 v_{\mathbb C}(t)=12t,\qquad
 12t+5\lceil 2t/3\rceil\le v_+(t)\le17t,\qquad
 v_+(t)/v_{\mathbb C}(t)\ge23/18.
\]
`residue_cases` gives $46k,46k+17,46k+34$ at $3k,3k+1,3k+2$.
In particular every nonnegative real realization at cost at most 16
is excluded for one copy. The upper witness uses only zero and one.

### Trees

At a sibling edge of a binary tree the complex flattening has a
two-term factorization. For an entrywise nonnegative matrix, divide
each nonzero row by its sum. These rows lie on an affine line or at
one point. `positive_edge` chooses the two extremes in a varying
coordinate, proves the two-term identity by cross multiplication and
restores row sums. Zero rows and the constant case are treated
separately. The residual tensor consists of two pinned rows, so each
remaining complex cut still has a two-term factorization. `Peel`
records this recursive cut property, and `tree_conversion` produces
nonnegative three-index sites along the peeling recursion.

## 5. Communication, two witnesses and width

The cut formula for a $k$-wire partition has at most $2^k$ products.
For nonnegative factors every positive product supports a rectangle
avoiding promised zeros. `positive_completion` extracts that cover from
a real factorization for unique disjointness. `unique_rectangle` splits
on the first bits. The projected rectangles
$(A_0\cup A_1)\times B_0$ and $A_0\times(B_0\cup B_1)$ still avoid
unique intersections. The overlaps of the $00$ part cannot both occur
on the same disjoint pair since $A_1\times B_1$ contains none.
Induction bounds a rectangle by $2^m$ disjoint pairs. Covering all
$3^m$ forces $3^m\le r2^m$ even with arbitrary other entries.

For a positive OR computation, a singleton transcript saw its mark.
At depth $q$ it survives at least $m-q$ choices of a second mark.
`query_payment` sums the real path weights and `singleton_depth` uses
the disjoint pair charges to get $m(m-q)\le\binom m2$ and
$q\ge\lceil(m+1)/2\rceil$. For two banks the corresponding payment is
$2m(m+1-q)\le m^2$, giving $1+\lceil m/2\rceil$. Uniform tests of
$q-1$ other cells attain the singleton payments. `pair_filler` shows
the remaining pair deficit is nonnegative, so it can be filled with
two-positive-cell tests.

### From products to bounded rectangle mass

For two banks require zero on zero hits and one on either one or two
hits, at most one per bank. On each promised input every positive
product $uv$ is at most one. Omit its zero rows and columns. Put
$i=\lfloor\log_{1.01}u\rfloor$ and $j=\lfloor\log_{1.01}v\rfloor$.
On the promise $l=-i-j\ge0$. Color the finite set of used integer
names independently and uniformly with $K=10^5r$ colors. At shift $t$
compare the colors of $i$ and $-j-t$ and award $(100/101)^t$.

`color_rectangles` writes the comparison as $K$ rectangles. Averaging
over colorings preserves their total coefficient mass. `color_mass`
bounds that mass by $101Kr=10100000r^2$ since the series sums to 101.
The shift $l$ always succeeds if retained. All other shifts have
probability $1/K$. Truncate at $T$ with $(100/101)^T\le1/(1000r)$.
`bucket_bounds` and `color_rounding` give a total between
$G/1.01^2-0.001$ and $G+0.00101$ for a sum $G$ of the products.
A specified zero remains zero exactly. No maximum over off-promise
values was used.

### Rectangle estimate and retention

Use $d=2h$ blocks of $q=h^{12}$ positions and
$L=\lfloor h\log_2 h/4\rfloor$. One player chooses one position in
each block and the other supplies a table of bits. The selected bits
form a uniform mask under independent inputs. For a rectangle write
$A_R(z)$ for its probability given the mask. The estimate used here is
\[
 0.999J_R(z)\le A_R(z)\le 1.001J_R(z)+2^{d+1-L},
\]
where $J_R$ is a nonnegative sum of functions each reading at most
$h/10$ coordinates, for sufficiently large $h$.

For clarity, the analytic input follows by repeatedly removing a slice
of maximal coordinate count $s$ with conditional mass at least
$q^{-s/2}$ while the remaining row density is at least $2^{-L}$.
Since this mass is at most $2^Lq^{-s}$, one gets $s\le2L/\log_2 q$.
Maximality bounds each atom on any $a$ free coordinates by $q^{-a/2}$.
Refine the columns by the $s$ fixed table bits and discard conditional
densities below $2^{-L}$. The discarded rows and columns cost at most
$2^{d+1-L}$ after conditioning. For a nonempty set of $a$ free coordinates
the corresponding sign polynomial has coefficients given by the row
atom probabilities. Its $2k$ norm is at most $(2k)^{a/2}q^{-a/4}$.
For one group only even multiplicities survive, and summing over
pairings bounds its $2k$-th moment by $(2k)^k$ times the $k$-th power
of the squared coefficient norm. Iterating by the triangle inequality
in $L^k$ gives the stated norm. Hölder on the retained columns with
$k=L$ bounds the total bias by
$\sqrt2((1+\sqrt{2L}q^{-1/4})^d-1)=o(1)$. Expanding the free mask
indicators proves the estimate. The retained fixed-pattern functions
are weighted by piece probability times $2^s$.

Lean uses this estimate at the singleton and doubleton averages.
`aggregate_error` and `rectangle_sum` bound the weighted additive
loss by $0.001$ if $r^4\le2^L$, once
$(10100000\cdot2^{d+1-L})^2 2^L\le0.001^2$. Each retained function
is zero on the all-zero mask because the lower estimate at zero and
nonnegativity force it. A positive singleton value requires reading
its mark. Adding a random mark in the other bank preserves that value
with probability at least $0.9$. The two directions cannot both receive
the same retained charge. `retain_term` proves the finite sum inequality
and `junta_contradiction` compares $2(0.9)(0.96)$ with $1.02$.
Equivalently the doubleton average is at least $1.8$ times the uniform
singleton average. `two_witness_bound` combines the weighted rectangle
estimates and this retention inequality to force $2^L<r^4$. Taking
maximal $h$ with $2h^{13}\le m$ gives the claimed
$\Omega(m^{1/13}\log m)$ lower bound on $\log r$.

### Exposing the cut

Attach equality leaves for the terminals and assign each to a bag
containing it. `centroid` minimizes total distance to the assigned
bags. A branch carrying more than half the leaves would decrease the
sum on moving toward it. Connectedness of bags containing any fixed
vertex ensures that surviving graph components lie in single branches.
Unless the bag is already large, `balance` groups components with
between $N/4$ and $N/2$ leaves. `separator_wires` charges at most
$3(w+1)$ crossing bits to the bag.

Use a bounded-degree graph having many crossings for every such
partition. For the 16-permutation family the failure probability for
a set of size $s\le N/2$ after the union over sets is at most
$(16e^2(s/N)^{14})^s$. The sum is below one. For a uniform family
use the binary shift graph. Appending destination bits routes each
ordered pair, with at most $N$ pairs per directed step edge and step.
This gives $\Omega(N/\log N)$ balanced crossings. Greedily removing
conflicting edges and their neighbours costs a bounded number per
choice. `greedy_matching` records a conservative constant. Pin all
unmatched bits to zero. The induced matching realizes the intersection
promise. Two relabeled banks can be made disjoint by deleting the
bounded overlap of a minimizing relabeling and then choosing both
matchings in the union.

`exponential_transfer` gives $m\le6(w+1)$ for unique disjointness.
`two_witness_transfer` gives $L<12(w+1)$ and `gadget_scale` makes
the packing exponent explicit. Under $w+1\le C\log_2(2+V)$,
`log_width_barrier` converts these into exponential and superpolynomial
volume lower bounds respectively. The signed streams use $1-c$ and
$c-\binom c2$ for hit count $c$ under the corresponding promises.
`signed_stream` and `two_unique` check these expressions. Guess an edge
or increasing pair and scan the endpoint and input lists. `scan_lookup`
and `streaming_bill` give lookup correctness and the logarithmic storage
and near-linear step counts. Consecutive layers of the gate computation
give logarithmic pathwidth. This comparison requires the width condition.

## 6. Probability laws, separators and exterior prices

### How much independence follows from a cut

For a fixed YES input all internal assignments have nonnegative weights
summing to one. There is no corresponding conditional law at a zero
entry. For random exterior bits, multiply by the prior before normalizing,
with positive normalizing constant and support on the promise when a
Boolean interpretation is desired. At a fixed boundary of positive
probability the contraction splits into the two side factors. A prior
$a(x)b(y)$ preserves this split. `cut_independence` gives the
cross-multiplied independence identity, valid even at zero mass.

**Joint independence after removing a cut requires a prior that factors
over every resulting residual component for this argument.**
`joint_components` takes an explicit hypothesis
$\pi(x)=\prod_i a_i(x_i)$ with nonnegative factors. For each boundary,
multiply each component weight by its own prior factor. The total is
the product of the component normalizers. If it is positive, each
component normalizes separately, yielding the asserted product law.

For the minimal counterexample use a path $A-B-C$ with both internal
wires fixed to zero. Draw a fair bit for $A=C$ and an independent fair
$B$. The prior is
$\tfrac12{\bf1}_{a=c}\cdot\tfrac12$, so it factors across
$\{A,C\}\mid\{B\}$. Cutting both wires leaves three singletons.
`three_bit_counterexample` checks the constant wires, the specified
two-side factorization, total probability one and all three fair
marginals. It also evaluates
\[
 \Pr[A=B=C=0]=1/4\ne 1/8
   =\Pr[A=0]\Pr[B=0]\Pr[C=0].
\]
Exposing the wires did nothing to the correlation of $A$ and $C$.

### Information and normalization

`log_sum` and `kl_processing` prove contraction of relative entropy
through a common stochastic kernel on covered supports. At an uncovered
positive atom the extended divergence is infinite. `infinite_wire`
exhibits the missing coverage for one deterministic wire.
`cut_information` requires the mixture $q$ to cover every conditional
row $p_x$ for the KL comparisons. In `info_bound` alone, the mixture
identity $q(z)=\sum_x w_xp_x(z)$ ensures coverage whenever $w_x>0$.
A zero-weight row can be uncovered. It contributes zero to the
real-valued weighted sum and may be discarded or replaced by $q$
without changing the mixture or the sum. With all rows covered,
`cut_information` and `wire_entropy` yield
\[
 I(X;Y)\le I(X;Z)\le H(Z)\le\sum_eH(Z_e)\le k\log 2
\]
for the mixture law through the boundary channel. This is no upper
bound on pairwise KL divergence.

For the two-bank example, draw a uniform singleton mask and condition
gadget inputs on it. Mix the resulting internal laws. A set of at most
$2^{L/4}$ boundary atoms contributes a partial sum $G$ with mean $p$
on singletons and values at most one on doubletons. Repeating the
coloring estimate for just that sum gives approximating averages
$a,b$ with
$p/1.01^2-0.002\le1.001a$, $0.999b\le1.00101$ and $1.8a\le b$.
`normalization_gap` forces $p\le0.6$. At most $2^{\lfloor L/4\rfloor}$
atoms exceed the reciprocal threshold. The remaining mass at least
$0.4$ gives `normalized_boundary` via `small_sets_entropy`.
This uses normalization on pairs even though the sampling law is on
singletons. It does not require product structure of that sampling law.

### Limits of separate tests

A cluster for a degree-32 permutation graph has 33 sockets including
one terminal. Give each socket a tree of connections to all others,
joining paired leaves. Any disjoint pairing of sockets uses edge-disjoint
paths. A cut therefore pays at least the number of minority roots in
each cluster. Rounding each cluster to its majority can increase the
number of crossing links by at most this amount. With $a$ terminals
and $s$ rounded clusters on one side, expansion and terminal mismatch
then cost at least $\min(s,n-s)+|s-a|\ge\min(a,n-a)$.
`cluster_payment` and `separate_tests` prove the accounting. This
linear-size construction meets every separate numerical demand bounded
by the smaller side. Compatibility of the hidden laws is additional
information.

### Simultaneous separators

Let $P$ be uniform on $2^m$ valid bit-pair equality assignments.
Allow each product of a nonnegative mixture to use its own partition.
For exact equality, each positive component is supported on valid
assignments. On each split pair its two independent endpoints must be
constant by `split_constant`. A component splitting $h_j$ bits injects
its support into the remaining $m-h_j$ bits. `mass_cap` and
`exact_separator` give
\[
 q_j\le2^{-h_j},\qquad 1\le\sum_j2^{-h_j},\qquad
 H(J)\ge(\log 2)\sum_j q_jh_j .
\]

For an approximate normalized mixture $Q$, evaluate component square
roots on the common cube of valid labels. Each bit is read by at most
two factors. An internal equality contributes one local coordinate, a
split equality two, so the local counts sum to $m+h_j$. The mean square
of each local square root is at most $2^{-d_i}$ by summing its marginal
over the locally valid patterns. `two_readers` applies Cauchy to the
two affected factors. `read_twice` iterates this calculation and
`split_fidelity` gives a component bound of $2^{-h_j/2}$. Subadditivity
of square roots and Cauchy over the component index give
`robust_separator`,
\[
 1-\|P-Q\|_{\rm TV}\le F(P,Q)
 \le\sum_j\sqrt{q_j}\,2^{-h_j/2}
 \le\sqrt{\sum_j2^{-h_j}}.
\]
The normalization and the absence of subtraction both matter.
`signed_cancellation` checks all sixteen inputs of the identity
\[
 \delta_{ac}\delta_{bd}=\delta_{ad}\delta_{bc}+(b-a)(d-c).
\]
The first term has pieces $ad,bc$, the second $ab,cd$. Both split both
target pairs. Their proposed charge is $2^{-2}+2^{-2}=1/2<1$.

For cubic graphs with at most $5|S|/4$ edges inside each $S$ of size
at most $M=\Theta(N)$, `sparse_boundary` gives at least $|S|/2$
boundary edges. Summing and
charging each crossing twice gives $N/4$ splits. Moving $b_0$ old
positions can spoil at most $3b_0$ of them. For $B$ bits per edge,
`forest_charge` and `forest_robust` imply
\[
 (1-\epsilon)^2 2^{B(N/4-3b_0)}\le 2^{U+Z}.
\]
After each public choice assume a forest of bounded degree $\Delta\ge2$
with at most $G$ bits per edge, one mark per old position and boundedly
many marks per node. Each position's half-strings lie in a connected
subtree containing its mark, with bounded overlap on each edge.
Root each tree and detach subtrees at the first bottom-up crossing of
$\lfloor M/(2\Delta)\rfloor$ remaining marks. Each child contributes
less than this threshold, so the node's bounded mark count keeps the
detached total at most $M$ for large $N$. Each cut removes $\Omega(M)$
marks and disrupts only boundedly many position subtrees. Thus $O(N/M)$
cuts give $Z=O(G)$ and $b_0=O(1)$.

For $N,B\to\infty$, $U=O(N)$ and fixed $\epsilon<1$, we have
$U=o(BN)$. Taking binary logs gives
$Z\ge BN/4-3Bb_0-U+2\log_2(1-\epsilon)=BN/4-o(BN)$,
so $G=\Omega(BN)$. `forest_floor` uses the explicit bounds $16U\le BN$,
$16c\le N$ and $Z\le8G$ when $B(N/4-c)\le U+Z$.
This statement concerns the symbolic equality kernel before inserting
arbitrary local tables.

### Exterior prices

The comparison input is a fixed graph for the deterministic Fourier
translation circuits of Seam 21B, Track 103. Every deterministic gate
can be replaced by a binary consistency table. `trace_realization`
uses the unique trace to evaluate the positive sum exactly, and
`translation_example` checks a two-element instance. For the common
translation topology each destination is traversed once per input over
all translations. Averaging gives a graph length at least the mean of
the output-star costs. One star therefore fits. `fourier_price`
passes the trace equations to `Track103.exterior_ceiling` and permits
any subset of inputs and any price satisfying the stated movement
inequality. With $n\le r<9n$ and the deterministic comparison bound
$O_\tau(r(1+\log r)^{1/2+\tau})$ this retains the exterior-price
ceiling for positive realizations. The common deterministic topology
and the metric price hypotheses are essential.
