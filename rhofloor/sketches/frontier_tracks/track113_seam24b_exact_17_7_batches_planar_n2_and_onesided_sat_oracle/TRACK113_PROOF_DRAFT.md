# Track 113 proof draft

[Seam 24B](../../blueprints/seam_24b_unrestricted_nonneg_volume_amplification_and_sat/SEAM_REPORT.md) supplies the mathematical argument.
The [ordered theorem statements](TRACK113_BRIEF.md) specify exactly what Lean proves.
The [verification record](TRACK113_LEAN_STATUS.md) separates the remaining construction steps.
All module names below omit the prefix `RhoFloor.Frontier.Track113`.
Use the immutable Seam 23B source from the repository root with

```sh
git show 1cfca174e0e6071c7e617c7b6567f07ed177ae3c:rhofloor/sketches/blueprints/seam_23b_nonneg_volume_n_closure_and_lower_bounds/SEAM_REPORT.md
```

This identifies the earlier paper independently of the checkout. Several local proofs
adapt Track 109 at `8d56a75af77d1b68d1321ab21d589c82e6cd4b3e`.
The projection argument uses the approach of Track 106 Gram. The hierarchy calculus
comes from the imported Track 104. The audit adapts the checks of Tracks 103, 108 and 111.

## 1. Exact batches

### Witnesses and tests

Read the four bits most significant first as the index into each mask. For
$f=\mathtt{0x17A9}$ the cycle in `Tables` multiplies the two pairs of matrices
and takes their entrywise inner product over the rationals. For $g=\mathtt{0x1EE7}$
with index 15 unspecified the two signed sites give the dot product
$((1,1),(1,0),(1,0),(0,1))_{ab}\cdot((0,1),(1,0),(1,0),(1,-1))_{cd}$.
The value at 15 is $-1$. Six binary tables paired as three matrix products give
positive witnesses with the hole set to zero. The final block uses order $dc$
for $f$ and $cd$ for $g$. The graphs with $(v,m)$ equal to $(4,4),(2,1),(6,7)$
have volumes $v+m+4$ of $12,7,17$. Theorems `tensor_witness` and `batch_g`
multiply the witnesses over `Fin t`. They impose no restriction on competing
implementations outside the Cartesian promise.

* `Ranks` proves the singleton minor, the three pair ranks $4,4,3$ in
  characteristic zero and the requisite mixed ranks. A cut through $k$ bits
  factors through a space of dimension $2^k$.
* `Slices` represents a hole by 2. In a joint cell either undefined factor
  forces 2, even in the presence of a zero. The packed certificates give the
  actual row and column choices. Checking their diagonal ones and crossed
  specified zeros proves 24 triples and $2\cdot12^2\cdot4=1152$ five-cell
  obstructions. The restriction $b'=\phi(a')$ leaves rows $(a',c',d')$.
  The fully defined identities in `identity_product` can be tensored in
  because they never obscure a crossed zero.
* `Cycle` packs the first three ternary support tables in 24 bits. For each
  fourth-table entry keep it exactly when no specified zero can be reached.
  Monotonicity makes this maximal choice complete. Binary stripes evaluate
  the simultaneous constraints. `cycle_check` relates each set bit to a
  candidate. Rotation and reflection of three orders handle all permutations,
  separately for the two support fillings. The Python replay instead builds
  the possible half cycles and inverts their column masks.

### Returning chains and the referee correction P2-1

The objection at lines 132–133 of the frozen report is necessary. Take
$P(x,i,j)=[x=i=j]$ and $Q(i,j,z)=[i=j=z]$. The sum over $i,j$ is
$[x=z]$, since the sole possible summand has $i=j=x=z$. The two parallel
edges form the one-site return and the remaining leg $z$ is one binary wire.
Thus the singleton identity fits its capacity. `return_counterexample` checks
all four entries. In a minimum graph trace a loop and contract both parallel
edges together. These operations decrease the cost and preserve nonnegativity.
Consequently a returning chain of length zero is already excluded by simplicity,
and so is a return of length one. For length two the two sites and the center
put **two** exterior bits behind one wire. A same-copy triple needs three
rectangles and the distinct-copy identity product needs four. One wire supplies
two. `no_return` proves these cases with `ReturnEvidence`.

### Arms and centers

The relay matrix uses near row $c$ and far column $w$. An empty column leaves
one rectangular support, permitting the split into unary factors. Otherwise
pin the other copy to enforce zero. Fix $i,j,d$ and choose an outside witness
$w$. The forbidden output at one kills at least one near value because the
column of $M_1$ is nonempty. Every eligible inside witness therefore uses
the same near value. `eliminate_relay` proves both directions of the resulting
factorization with the promise predicate on the inside witness. No value at
the hole enters the argument. Closing the resulting chain gives a forbidden
cycle in the graph argument.

Private columns exhaust a four-by-four relation, yielding a permutation
from $(a',b')$ to $(s,z)$. Equal middle-wire choices permit crossing the two
selected cells. The kernel enumerates the 24 permutations and keeps 12.
Fixing either value of $z$ now forces $b'=\phi(a')$. The two remaining wires
offer four rectangles, contradicting the five-cell test. A mixed boundary with
three or more colors needs at least $3\cdot4>8$ rectangles. This gives the
rule $b=c=e$ or $(a=b,\ c=e)$ for a prefix $(a,b,c,e)$.

Three consecutive sites would give a forbidden cycle or need at least six
rectangles through two wires. Sort the three arm lengths at a center. A sum
above four requires prefixes $(a,b),(c,d),e$. Applying the rule in the two
orders forces five equal colors although each copy has four sites.
`center_limit` and `center_account` yield $8t\le4b$ since each site is charged
twice. At a trivalent quotient the handshake count gives $12t+5b/2\ge17t$.

`reduce_diagram` minimizes over partitions with degrees at most three. A
small-degree vertex can merge with a neighbor and a parallel pair can merge,
contradicting minimality. The leg evidence excludes two or three exterior
legs on a block. With no center requirement the same count gives $12t$.
For signed $g$ the component inequalities $v\le m+c$, $2m+4t\le3v$, $c\le t$
give $7t$. A split copy would produce a product with a forbidden cross.

`tiled_witnesses` builds a four-cycle and a six-cycle with an antipodal
chord in every tile. `diagram_minima` proves actual least elements of the
component and diagram price sets for every positive $t$. `exact_direct_sums`
includes $17t/(7t)=17/7$ and $17t/(12t)=17/12$. The graph-to-cut extraction
is an interface. In particular `Diagrams` takes the partition identities,
`LegEvidence` and the incidence data on simple trivalent quotients.
`PrefixCuts` takes the local reductions, including the closure after a
foreign tip. A formal derivation of this interface for arbitrary raw
multigraph contractions remains open here.

## 2. Width and planarization

A deterministic circuit has one consistent trace per input. Use equality
trees for fanout, unary ones for unused inputs and a pin for acceptance.
`trace_count` and `gate_cost` give the trace identity and a $10(S+n)$ bill
from the gate and wire counts. Attach terminal leaves to bags, duplicate
bags to binarize, and suppress unary steps. A separator bag meets at most
$3(\max(w,1)+1)$ wires, so `terminal_rank` bounds the flattening rank by
$R=2^{3(\max(w,1)+1)}$ given this factorization.

Select a nonsingular rank minor with Boolean entries. Cramer's rule uses one
nonzero integer determinant and numerators of absolute value at most $r!$.
The minor bits and cofactor arithmetic depend only on $r$, even if the
original complex scalars have unbounded height. `recover_column` works over
any commutative ring. After casting $Au=db$ to $\mathbb Q$ or $\mathbb C$,
it gives $(v^T A)u=d(v^T b)$ for every coefficient vector $v$ in that
field. For example, the Boolean minor with rows $(1,1,0),(1,0,1),(0,1,1)$
has determinant $-2$. The row $(1,1,1)$ uses coefficients
$(1/2,1/2,1/2)$. `bilinear_update` expands one child,
then the other, with the product denominator. With a polynomial gate
bill per node and at most $2n$ nodes, `total_width` gives
$n\,2^{1+3(\max(w,1)+1)c}$. Finding the terminal tree and compiling the
integer operations to gates are paper steps. Totality supplies actual bits
for the minors.

Three alternating controlled XOR relations swap two tracks. `undirected_swap`
sums over both intermediate pairs and verifies all 16 boundary entries.
Drawing edges in generic position costs at most one crossing per pair.
`planarize` charges up to 18 per crossing and obtains $10V^2$.
`planar_barrier` composes the quadratic drawing bound and the proposed linear
planar simulation with polynomial signed realizations of NP languages.
The resulting circuit bound is quadratic in signed volume and entails
NP in P/poly for the indicated model. The simulation is hypothetical.

## 3. Adaptive information, planar bounds and fidelity

In `Laws` information uses natural logarithms. Applied to the joint law and
its product comparison, data processing through a stochastic kernel gives
$I(W;M)\le I_{10}$ for a Markov channel. Processing again to the bad event
of masses $p,q$ with $q\le 2^{-cn}$ gives $(cnp-1)\ln2$ in nats.
`adaptive_event` includes the support conditions for zero masses.
Exponential tilting of a fair bit proves
$1-H_2(p)\ge(2p-1)^2/(2\ln2)$, including the endpoints. Weighted
Cauchy–Schwarz yields `bias_cost`.

Write $L=(2A+B+C)/4$ and $T=|B-A|+|C-A|$.
From $AD=BC$ and nonnegativity one gets $D\ge A-T$ by considering the
signs of $B-A,C-A$ and treating $A=0$ separately. Thus
$\max(0,L-5T/4)\le\min(A,D)$. Splicing two positive patterns on different
pieces would create a forbidden zero. In the exact case the two charges
are disjoint and summation gives (9). For pointwise error, swap the piece
of the first endpoint. The other split edge contributes zero, one or the
other of its endpoints to this piece. There are three groups. In each
$AA'=XY$ with total $X\le\varepsilon$ and total $Y\le1$, so
$\sum\min(A,A')\le3\sqrt\varepsilon$. `robust_charge` derives the double
sum inequality from both pivots and the swap equations.
`robust_margin` gives $8/5-4\varepsilon-3\sqrt\varepsilon>1+1/12$ at
$\varepsilon\le1/50$. `adaptive_linear` converts the normalized event, bias
and charge estimates into a linear lower bound. Constructing these estimates
from one common adaptive matching experiment remains a paper step.

`Planar` proves the zig-zag size recursion $5k-4$ and the induction for
$\lambda^2+2/1000+10^{-6}\le1/100$ under the spectral step. Layer increments
one and two modulo five give disjoint banks. The mixing charge is at most
$0.015$ and retaining half the mass makes the greedy rate at most $0.03$,
giving $(5e\cdot0.03)^k<1$. The signed selector identity is $a+b-ab$.
Four selector trees cost at most $48Cn$ because
$\sum_{j\ge0}(j+1)^2 2^{-j}=12$. On the surface side the tree and dual
leave $2g$ edges and the radius calculation costs at most
$13\sqrt{(g+1)v}$. Summing the recursive budget yields the separator
estimate. The genus and planar rate theorems combine their input bounds
to give the $n+n^2/(g+1)$ scale and the linear versus quadratic rates.
The expander construction, embedding and separation arguments that supply
the bounds require additional formalization.

The five-cycle result is independent of these estimates.
`conditional_independence_five` uses the uniform twelve-word marginal
and the multiplicative conditional independence identities for singleton
and adjacent-pair cuts. No legal word has a legal one-bit flip. At each
site its two incident wires therefore force its output. For an adjacent
pair, agreement on the outside wires permits exchanging the internal
wire and both outputs. Pack all five local truth tables into 20 bits.
Every covering map has forced preimages whose required flip is illegal.
Lean checks all $2^{20}$ lists by bit operations. Python independently
checks all $14^5=537824$ nonconstant lists, of which 2624 cover and none
survive. Constants already fail coverage.

For (11), `read_twice` implements repeated Cauchy–Schwarz for tied positions.
The movement bound accounts for ties in cyclic hosts. For untied positions
take $k=\lfloor n/4\rfloor$. A dense union of small pieces has size between
$n/16$ and $3n/32$ and carries at least $k/16$ information coordinates.
Distance above $n/8$ makes the complementary projection injective. Disjoint
row supports and the row norm bound give `code_fidelity`. For real $h_i$,
`robust_separator` proves
$1-\mathrm{TV}(p,q)\le F(p,q)\le\sum_i\sqrt{w_i2^{-h_i}}
\le\sqrt{\sum_i2^{-h_i}}$.
The code parameters, placement, and component estimates are hypotheses.

## 4. Exact scalars

`path_form` disables paths containing a zero before replacing zero entries
by a positive dummy. The surviving product selects one local row per site,
giving (12). `path_compile` adds a unique trace. In (13), `exact_chain`
takes the deterministic language class `det` independently of the available
counts. The `realize` hypothesis supplies the indicator count for each
$L\in\mathrm{det}$. That count is at most one and is positive exactly on
$L$, proving the first inclusion. No converse is assumed. The remaining
steps use the given unit-weight, closure, specialization and thinning
hypotheses. Real-to-algebraic specialization by real closed fields is a
separate paper argument.

`contributions` embeds each of the seven boxes in the actual eight by eight
table, transposing C and F. `all_cells` checks the complete list of 22
occupied cells with eight double hits. Inactive lines are private ones.
Their rank-one minors make each active line constant. Starting at
$x=A_{01}$, the overlaps force $A_{10}=x$ and $A_{11}=1-x$.
Then $x^2=1-x$ at the private corner $A_{00}=1$. The positive solution
$(\sqrt5-1)/2$ is irrational. `union_forces_root` uses separate rank-one
panels. `all_golden_cells` verifies the converse assignment. Rational
independent factors cannot have this product. The argument applies to the
specified support and leaves the lookup function free to change networks.

In a ladder each occurrence has two independent link values with three
successive unit sums. Elimination gives the complement of the variable-line
value $s_i$. Two paths from the pin meet in a unit cell, forcing $2s_j=1$.
`ladder_equations` proves necessity and sufficiency of the resulting
equations $t_{i+1}=t_i^2$ with $t_i=1-s_i$. The layout costs $8k+5$ boxes
and $9k+5$ overlaps. Pinning the last value puts a root of $X^{2^k}-2$
in the joint field by inversion. Eisenstein at two and the minimal polynomial
bound prove degree at least $2^k$. Pinning the first gives reduced denominator
$2^{2^k}$ over the rationals. The kernel treats the abstract link layout.
Python additionally checks fresh coordinates for both pins through $k=12$.

The three changes of network have distinct prerequisites.

1. On a chosen independent incidence minor, Cramer's rule recovers common
   rational type weights with size controlled by the determinant bound.
2. In a rational coordinate space with first vector one, minimize squared
   norm under linear inequalities. Orthogonal motion preserving the tight
   rows would improve a minimizer. `gram_functional` gives
   $A^T(AA^T)^{-1}d$ for spanning tight rows with invertible Gram matrix.
   A normalized positive functional sends the total unit vector to one.
3. For rational products of unbounded height an invertible projected binary
   minor supplies $d\mathbb Z^r$ with $1\le d\le r!$. The least positive
   pivot divides every available coordinate and is at most $d$. A reduced
   triangular basis gives polynomial-bit coordinates. `character_lift`
   evaluates the integral combination by products and inverses.

Lean covers these algebraic steps. Extracting minimal support, constructing
the full reduced basis recursively, selecting the active rows, proving all
bit costs and compiling the new networks are separate obligations.
`independent_products` proves the $2^n$ independence test for algebraically
independent parameters by lifting a rational relation to a multivariate
polynomial and evaluating it at Boolean corners.

## 5. One-sided SAT and the oracle

`Moments` compares the centered even moment under limited independence
with the full product law. At $k=2(m+1)$ the tail at $\eta D/2$ is at most
$(8e\mu k/(\eta D)^2)^{k/2}<2^{-k}$. `linear_ambiguity` uses one seed for
all inputs of the length. The mean tolerance is $\eta D/4$ and NO counts
remain exactly zero. The construction of an efficient ticket experiment from
arbitrary real path data, including the log grid and finite-field generator,
is outside the current formalization.

`certified_iff` identifies the two threshold blocks, indexed from zero.
For $c$ positive answers and output bit $b$ they have lengths $c$ and
$c+b$. With $q$ padded questions the sum runs over $2q+1$ indices. Take
$\eta=1/(10(2q+1))$. `sampler_to_census` chooses one seed simultaneously
for all pairs of input and index at each length. The sum divided by $D$
is within $1/10<1/2$ of $2c+b$. Rounding and parity recover $b$ from a
single count. `sat_parallel` and `sat_membership` give the two lines of
(14) with explicit resource and reduction interfaces.

Finite differences realize every predicate of a bounded count as an integer
combination of binomial coefficients bounded in magnitude by $2^j$ at
order $j$. The descending promise census asks only queries with zero or
one accepting list. `ph_gap` and `ph_cost` reuse the Track 104 isolation
calculus independently of SAT membership. `uniform_third` verifies the
candidate/advice quantifier step. The uniform simulation still needs the
prefix decider, the NP transcript predicates and their quantifier placement.

### Referee clarification P3-1

[Fortnow's survey, problem 6.1](https://lance.fortnow.com/papers/files/open-oracle-survey.pdf#page=4)
asks for NP equal to UP with an infinite PH relative to an oracle. The
stronger path condition discussed there asks that the **unique accepting
path encode an accepting path of the original machine**. In contrast,
[Hemaspaandra, Naik, Ogihara and Selman](https://doi.org/10.1137/S0097539794268315)
consider a single-valued refinement. Multiple accepting paths can all
print the same satisfying assignment. Even this unique-output condition
has a [PH-collapse consequence](https://eccc.weizmann.ac.il/report/1996/027/).
A hidden address encodes a yes answer without supplying an original
satisfying assignment. Equation (15) makes no claim of infinite PH.

### The two exposures

Queries have free length $2n+1$ and code length $5l+1$. `code_stable`
and `code_answer` justify recursion by trimming longer queries.
`unique_address` is the unambiguous yes certificate. The total cost
of recursively expanded positive proofs is bounded by $5s/4<2s$.

First expose the free data and actual table. `inactive_fiber` proves
that only active addresses are constrained, even by later answers.
For $r=s^2$ distinct inactive rows, `uniform_matches` evaluates the
product-law coincidence sum. A union over selected slots and descriptions
gives $2^{s+1}(2sM)^r2^{-4(2n+1)r}$. Second, fix raw addresses and all
other free blocks independently of the tested block. Enumerate exception
lists without conditioning on first-stage success. A matched unlisted
query needs a recursive proof or the branch aborts. Soundness uses
inactive listed rows and completeness uses coverage of the selected
negative matches.

Select $k=\lfloor M/(1000q)\rfloor$ rows without replacement, $q=2s$.
A path on empty survives every mark outside the read set. Thus the row
risk is at least $1/3$. Given a selected row the chance of reading some
other selected row is at most $q(k-1)/(M-1)\le1/16$. On global success
Markov gives at least half the selections with $F\le k/8$. In the other
conditioning the moment of $2^{-F}$ is at most $(5/6)^k$.
`suppression_transfer` joins the two orders of expectation and bounds
success by $2e^{-k/24}$. `exposure_bounds` and `two_exposures` produce a
summable $2\cdot 2^{-n}$ bound for each polynomial resource index.
Borel–Cantelli and countable intersection yield a single outcome.

`oracle_separation` proves (15) for supplied encodings, countable success
events and finite exposure experiments. Instantiating these premises with
the actual oracle circuit model and product probability space remains
necessary for an unconditional oracle construction.
