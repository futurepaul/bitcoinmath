# Track 117 proof draft

This is a partial formalization of [Seam 25B](../../blueprints/seam_25b_unrestricted_nonneg_volume_5cycle_lift_and_sat_ph/SEAM_REPORT.md).
The [brief](TRACK117_BRIEF.md) prints the kernel types of the components of
[the master](../../../RhoFloor/Frontier/Track117.lean). The
[status](TRACK117_LEAN_STATUS.md) records the acceptance procedure. Earlier
tracks supply the packed Boolean operations, moment estimates, recursive
address model and almost-sure failure lemma. The pinned probe supplies
separate finite evidence.

## 1. Support counting and simultaneous independence

### Codes at even length

Use a matrix indexed by its $m$ columns, with each column in
$V=(\mathbb Z/2)^m$. A message is a subset of the columns and its image
is their sum. The set of coordinates where a vector is nonzero determines
it. In [Codes](../../../RhoFloor/Frontier/Track117Codes.lean), choose a
pivot in any nonempty message. For a fixed output $y$, add an arbitrary
$v\in V$ to the pivot column of a matrix in the fiber over $y$. The
resulting matrix determines $v$ by subtracting $y$ from its message image,
and then determines the original matrix. Thus each such fiber has size
at most $2^{m^2-m}$.

For $n=2m$, let $B$ count subsets of at most $n/16$ of the $n$ positions.
Weighting the terms of the binomial expansion of $(1+15)^n$ gives
$B15^{n-\lfloor n/16\rfloor}\le16^n$. The integer comparison
$16^{16}<2^6 15^{15}$ implies $B^{16}\le2^{6n}$. Hence $2B<2^m$ for
$m\ge5$. Taking the union over the low-weight message and output pairs
loses less than half the matrices. The predicate `good` expresses minimum
nonzero word weight, the linear-code distance at even length.

A support test on each basis message and every output identifies at most
one matrix. The short-description estimate leaves room to avoid all such
tests and the distance failures simultaneously. [Support](../../../RhoFloor/Frontier/Track117Support.lean)
uses a relaxation with $s$ ternary slots and $3s$ internal bit names.
Repeated names and unused slots are allowed. Each port selects a name, a
terminal, or zero. Every real gate with nonnegative entries induces its
Boolean support by a strict comparison with zero. A sum of products is
positive exactly when some assignment uses only positive entries. No
height assumption occurs in `unrestricted_support_lower`.

For a literal graph, assign different names to the internal wires and pad
vacant slots with ones. Unused names may multiply the value by a positive
integer. Only support matters here. This graph-to-slot conversion is a
paper step. The Lean prefix theorem gives the existential, universal,
existential quantifier pattern. A universal challenge names a message,
a description and a list of claimed positive paths. The response points to
a failed list entry or a false positive. The prefix machine, lexicographic
search, fallback and complexity-class implementation remain informal.

The upper calculation uses all subset XORs in each block of
$k=\lfloor\log_2 m\rfloor$ positions. Deleting a member produces a
smaller subset. The block sum identity gives the row value, and
`block_cost` bounds $k$ times the gate budget by $5m^2$. Constructing the
fanout, equality and XOR graph and transferring the resulting asymptotic
bound to a formal graph minimum remain open in Lean.

**Odd-length correction.** Ignoring the last bit preserves a membership
test. Both the empty subset and the singleton final coordinate are then
accepted. Their symmetric difference has size one by `odd_distance_one`.
The good-distance claim is confined to the $2m$ coordinates.

### One graph for all laws

[Joint](../../../RhoFloor/Frontier/Track117Joint.lean) counts misses for
each pair of large sets by embedding the miss class in the functions into
the complement of their Cartesian product. The union bound gives a single
list of position pairs. A pair joining two disjoint supports yields a
shared XOR wire. The input to this argument is a linear-distance code with
a linear-size unique trace, together with the numerical room for the pair
test. The sparse parity-check construction of that code is still a paper
obligation.

After fixing exposed answers, compare each trace to a base trace in the
fiber. Trimming two differences to different unexposed components would
give two disjoint nonzero traces. The trimming property follows on paper
from local homogeneity, since a vertex sees its whole difference tuple or
zero. The formal `common_component` uses this property to show that only
one component can vary. For any normalized mass, the expectation of the
product of component observables factors by pulling out all the constant
terms. This works for any reweighting within the fiber. The statements are
conditional on the trace and trimming premises. They do not assert that
local constraints implement a specified subset of the traces.

## 2. The five-terminal promise

[Five](../../../RhoFloor/Frontier/Track117Five.lean) uses input number
$a+2b+4c+8d+16e$. The one mask is `0x9EE1E996` and the hole mask is
`0x60001`. The signed contraction gives minus one on the holes and the unit
contraction gives zero there. The verifier independently sums the eleven
unit-wire indices and checks both ranges before comparing the exact entries.
In particular a value of two on both contractions at input three violates
the first local assertion.

A rectangle containing two conflicting specified ones also contains a
specified zero. The five singleton cuts therefore exclude a nontrivial
product, and the ten pair cuts exclude two rectangles by the three
witnesses. A connected trivalent graph has $v\le e+1$ and $2e+q\le3v$,
so its price is at least $3q-5$. For separate terminal sites and cubic
vertices, price below 25 permits only zero or two centers. Simplicity
forces two sites on each returning arm, so at least one is a two-site
bridge. In a three-arm diagram, lengths sorted increasingly leave a long
chain, a three-site chain with a four-cycle outside or lengths $(1,2,2)$.

### Packed finite exclusions

The packing argument uses one bit per assignment to a fixed collection
of truth tables. AND imposes all requirements and OR allows a witness.
Track 113 proves the bit identities for the stripe masks. Arbitrary support
tables have an index by the packing theorem. All mask computations here
use kernel reduction.

* [Arms](../../../RhoFloor/Frontier/Track117Arms.lean) packs three sites
  into $2^{24}$ lanes. A boundary cell can be open if it contributes no
  specified zero for its outside setting. Each specified one must have
  some open cell. For cells claimed mandatory, deleting that cell must
  destroy coverage. This sandwiches the actual outside relation. The
  thirty orders use increasing endpoints and increasing untouched sites.
  [Chains](../../../RhoFloor/Frontier/Track117Chains.lean) proves that
  the three indices must sum to nine, excluding two overlapping triples
  with different sums. The eight allowed masks include endpoint flips.
  For each one the three cyclic orders fail the Track 113 support test.
  Rotation and reversal give the full list of orders.
* [Theta](../../../RhoFloor/Frontier/Track117Theta.lean) handles
  $(1,2,2)$ using $2^{16}$ lanes in two different ways. First the lanes
  describe the two tables of a two-site arm. A required cell must have a
  boundary position absent from every forbidden row in its column.
  The `sideCheck` computations prove coverage by the supplied lists up to
  two endpoint flips. No faith in the generator of these lists is needed.
  Then a lane describes the two center tables. For fixed arm masks and
  fixed singleton input, enable every singleton entry consistent with
  all zeros. This is the largest possible choice. Failure to cover a one
  there excludes every subset. The same lane is used on both slices.
  [Centers](../../../RhoFloor/Frontier/Track117Centers.lean) proves this
  reduction, transports the flips to the centers and eliminates all thirty
  orders. The mask tests ignore the holes directly. The frozen probe uses
  a distinct method with eight fillings and common rectangle generators.

[Minimum](../../../RhoFloor/Frontier/Track117Minimum.lean) combines these
exclusions for the reduced diagram predicates. Its least prices are 10
and 25. The ratio is $5/2>17/7$. The exact-price theorem for sets of
network prices has explicit assumptions about the two witnesses and the
extraction of those predicates. In particular the passage from arbitrary
multigraphs through absorption, loop removal, parallel-edge contraction,
site suppression and canonical ordering remains informal. The model
charges each binary wire, including each exterior leg. With four-state
internal indices, two pair encoders and one ternary table implement any
five-bit target at price ten as `larger_bonds` shows. There is no assertion
about a growing separation or tensor powers.

## 3. Four bits and changes of scalars

### Census and weighted exclusions

[Four](../../../RhoFloor/Frontier/Track117Four.lean) computes the split
and tree masks over all $2^{16}$ tables. A split has one nonzero row type
at most. For a rank-two Boolean matrix, restrict rows to a pair of
independent columns. If all three nonzero types occur, the row of type
11 is the disjoint sum of the other two, leaving at most two nonzero
column types. With fewer row types use the rows themselves. This argument
connecting rank and the mask predicates is informal.

[Orbits](../../../RhoFloor/Frontier/Track117Orbits.lean) expands 87
representatives by exchanging truth-table positions under flips and
adjacent transpositions. It computes the four packed counts and verifies
disjointness of the exceptional set from the cheap masks. The independent
Python partition visits the least remaining table and its whole orbit,
tests all split rectangles, disjoint tree rectangles and unit-cycle half
paths, and compares the 87 failed representatives with the Lean list.
It then visits all 65,536 table keys in order. The two special upper
witnesses use ordinary path counts, including unused multiple paths in
the `0x6BBD` construction.

For nonnegative real cycles the frozen probe enumerates all half supports
and all necessary rectangle decompositions. It rules out 3,762 cases
by singleton propagation. At the next level 1,032 decompositions fail
the log test, 278 fail short shifted equations and 16 fail the extended
equations. The units of the first count differ from the other counts.
The real identities behind the tests are proved in Lean. The full weighted
elimination and the upper witnesses for the remaining orbits run in
Python. Thus `coincidence` takes the upper and exclusion implications as
hypotheses. The packed counts alone do not establish those implications.

### A constructive positive basis

[Cone](../../../RhoFloor/Frontier/Track117Cone.lean) gives a shear
construction. Write a positive vector as $x=a+\sum b_i x_i$ in a
rational basis beginning with 1. Choose an integer $r$ large enough
that $x_i+rx>0$ for every coordinate of every vector of interest.
Approximate each $b_i$ from below by a rational $q_i$. Set $d_i=b_i-q_i$
and $d_0=1-r\sum d_i$, with the distinguished coordinate indexed
separately. Then $s=a+\sum q_i x_i$ and all $x_i+rs$ are positive
for sufficiently close simultaneous approximations. The identity is
$x=sd_0+\sum (x_i+rs)d_i$.

[Transition](../../../RhoFloor/Frontier/Track117Transition.lean) applies
this result to both selector values at every step. The state count stays
at the dimension of the supplied independent spanning family. At the end
a rational approximation on the finitely many current states sends them
to positive values and preserves all rational totals by uniqueness of
the coordinates. Induction gives an actual rational matrix chain for
Boolean totals with no denominator restriction. Constructing a trivalent
graph for the chain and proving the compiler size are separate steps.

**Cone correction.** Positivity is relative to the constructed final
basis cone. In the independent basis $(\sqrt2-1,2-\sqrt2)$ the coordinates
of $10/7-\sqrt2$ are $(-4/7,3/7)$. The average functional fixes 1 and
is nonnegative on the cone. It takes this strictly positive real element
to $-1/14$. Both independence and the counterexample are kernel-checked.

The quadratic product identity collects even and odd coefficients in
$u^2$. A projection linear over the suffix field that fixes one preserves
a Boolean total. These are the local tower steps. The polynomial bound on
all carried spans and the full varying-field chain construction remain
paper arguments.

## 4. Two distinct oracle constructions

### Adaptive computations

[Adaptive](../../../RhoFloor/Frontier/Track117Adaptive.lean) uses the
length recursion of Track 113. A row at length $5l+1$ depends only on
answers of length at most $l$. A marked address is unique. On the fiber
of the actual table all inactive raw addresses may vary freely. At
parameter $n$, $M=2^n$, the free block length is $3n+1$. Expanding
affirmative questions geometrically gives at most $2Ms^2$ queries over
the runs. The union estimate counts distinct inactive rows.

Restart with raw addresses fixed and the block fresh. An inactive
exception returns zero, and every unlisted match needs a successful
proof. Failure aborts the path. The path lemma uses soundness of the
list and preservation of a selected proof. Equality on each actual
prefix suffices for equality of histories. All descriptions, exception
lists, inputs and answer histories fit in $2^{7s^3}$ choices for
$n\le s$. The DNF theorem takes completeness, soundness and the width
of the transcript representation as premises.

[Switching](../../../RhoFloor/Frontier/Track117Switching.lean) uses
records with a literal position, old address index, occupancy and end
flag. A subset of size $w+1$ has room for a negative-only term of
width $w$. Earlier false terms remain false under narrowing. For each
length $q$ the decoding left inverse and probability ratio imply the
bound $(4w(w+1)p/(1-p))^q$. Summing whole batches covers $t$ through
$t+w-1$. This is a compression bound given the decoder laws. Building
the full canonical decision tree and proving those laws from arbitrary
DNFs remain outside Lean.

The transcript product identity separates constraints on the world
coordinates even with cross-input adaptive probes. The moment, probe
budget and union over subsets of query times address the hidden row
argument. [Separation](../../../RhoFloor/Frontier/Track117Separation.lean)
adds the two exposure risks without conditioning the second on absence
of the first. It proves polynomial clocks fit $2^{\lfloor n/100\rfloor}$
eventually and derives a summable tail from `stageBound`. The almost-sure
lemma gives one oracle in the supplied probability model.
`adaptive_separation` assumes the machine encodings, membership of the
empty-row language, the common probability space and stage estimates.
The unconditional oracle existence result still needs those constructions,
including the live-row and adaptive hit bounds. A decision witness here
does not recover a satisfying assignment of the original circuit.
Fortnow Problem 6.1 concerning infinite PH remains open here.

### Side prediction and advice

[Prediction](../../../RhoFloor/Frontier/Track117Prediction.lean) scales
the moment estimate by an upper envelope, including zero-mean sides.
A single seed suffices for all the tests under the stated moment and
mass hypotheses. Two errors of size $\gamma D/16$ leave the strict
threshold $(1/2+\gamma/2)D$ valid on mixed pairs and prevent two winners.
The short-list proof chooses an outdegree below half and recurses on
the outneighbors. The empty satisfiable set is included. Advice of at
most $n+1$ vertices suffices to test the complement by giving all the
listed wins. The reverse disjoint-branch rule is checked. Turning the
ticket and verifier descriptions into resource-bounded machines and
establishing the uniform hierarchy collapse are still informal.

[Books](../../../RhoFloor/Frontier/Track117Books.lean) uses a different
oracle. A signed transcript sum over any commutative ring loses one
toggle variable in each summand if fewer than all the blocks were
inspected. Pair the subsets differing in that variable. The alternating
sum vanishes even in characteristic two. Therefore vanishing on every
nonempty edit forces vanishing at the empty edit. Apply this first
to patches installing correct books in decreasing order of lengths,
then to the target cells. The proof supplies a failing valid completion
under the causal and transcript locality hypotheses. It applies to
rational gaps and parity. Unrolling machines into these summands and
freezing the sequence of stages to form the second infinite oracle
remain paper steps.
