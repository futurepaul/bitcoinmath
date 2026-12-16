# Track 107 · Short lists, charged screening and reuse across blocks

[Stage 1](../../blueprints/seam_22b_explicit_short_list_enp_charged_screening/SEAM_REPORT.md)
is frozen at `91b79b9a7fc393378fa187d0b7212c5652b6fe2f`. This draft records
the Stage 2 arguments and corrections. [BRIEF.md](BRIEF.md) gives all kernel
statements in their capstone order.

## Scope of the formalization

The Lean results concern finite machines represented by their maps and
clock bounds, explicit gate banks, tables, ordered path descriptions,
polynomial evaluations, and changes to an oracle. The proofs below also
explain how to implement the maps, charge the running times, and assemble
the lengthwise results. These implementation and asymptotic arguments
are distinguished from the exact hypotheses of the exported theorems.

The central positive result is a deterministic singleton against restricted
circuits whose specialized gates have limited reuse. The ordered-cover
bounds explain why this method does not yield the analogous unrestricted
claim. Short lists for the ordinary unrestricted evaluator remain open both
at the exact linear budget and at the power budget.

## 1. Lengths, sharing and image cardinality

Use binary logarithms and put
\[
 a=\lceil\log(s+N+2)\rceil,\quad b=(2s+1)a+4s,\quad
 d=\lceil\log(2b)\rceil,\quad M=2^d.
\]
`Code` has two pointers and one of the sixteen Boolean binary maps per
gate and a final pointer. `evaluateCode` checks all pointers against the
earlier slots before a left-to-right fold. It rejects malformed strings
to the all-zero table. Valid records give circuits of the indicated size.
Conversely, for $d\le N$, assign consecutive IDs in topological order,
use free input and constant IDs, and pad to $s$ slots with unused gates.
This translation between numbered records and the semantic wire banks
is a paper step. The kernel checks the code count, the decoder, an XOR
instance and the bounds
$2b\le M<4b$ and $4as<M$. The probability that a uniform trial
lies in the image $B_N$ is at most $2^{b-M}$.

### The lookup construction

`build S n T` is a derivation with exactly $n$ binary gate additions.
Each gate may read any earlier wire and keeps the whole old bank.
`batch` implements a layer and `append_build` composes derivations.
Splitting off one address bit, extend every previously computed minterm
by either polarity of that bit. Arbitrary binary gates implement the
extension in a single step. The resulting recurrence gives at most
$2\cdot2^r-2$ gates for an $r$-bit minterm family.

Take $R=2^{r+t}$ and $L=2^t$. The high and low minterm banks cost at
most $2(R/L+L)+r+t$. In `mask_bank`, remove a largest remaining subset,
compute its parent first and add one new OR. Zero and the singletons
are free. The exact number of these additions is $2^L-L-1$ by
`subset_ors`. For each high address gate its selected low mask and OR it
into the accumulator. The result is the given table pointwise.
`elementary_lookup` proves both the sharpened price and the convenient
upper bound
\[
 2(R/L+L)+(r+t)+L2^L+2(R/L).
\]
For asymptotics choose $L$ dyadic in $[(r+t)/4,(r+t)/2]$. The price
is $O(R/\log R)$. The explicit choice in `payload_scale` instead starts
from $u=\lfloor\log s\rfloor\ge32$, chooses $r=u-4$ and
$t=\lfloor\log\lfloor u/2\rfloor\rfloor$. The price fits and
$128R\ge s\lfloor\log s\rfloor$. `actual_payload` counts the entire
function space obtained on those wires. Projecting an address onto
those wires and then restricting back distinguishes every pair.
This fits because $R\le su$ and $M>4as$ with $a\ge u$.

On the stated polynomial ladder $\log s=\Theta(\log N)$, so
$b=O(s\log s)$. The payload and `test_one` give the cardinality
transition. If $b=\omega(N)$, $2^{O(N)}$ trials cannot outnumber the
distinct easy words. For $b=O(N)$ one may mark all descriptions, or
halve description counts for $b+1$ steps. No time lower bound for
individual hole finding follows.

### Transfer

Image membership has a witness of $b$ bits checked by evaluating all
$M$ rows. For $2^{O(N)}$ trials this still gives a total exponential
clock by `exponential_screen`. Use the first rejected trial, with zero
on failure. `screening_transfer` makes one language using the first
$d$ bits of its input, with a size lower bound at each successful length.
The size argument needs the displayed completeness and pinning hypotheses.
For ordinary gates, replace unused inputs by constants. For oracle gates
the same arity cap must survive. Track 104 supplies the screening,
pinning and real-power inequalities used here.

A full-width lower bound alone need not yield such a hard restriction.
The [October 2026 manuscript, quantitative circuit corollary, lines 183–191](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/main_full_version.tex#L183-L191)
reports a language in $\mathrm E^{\mathrm{NP}}$ of size
$>cN\sqrt{\log N}$ infinitely often at width $N$. This is contextual
information. The proof uses no claim from that manuscript.

## 2. Buying the entire table with few answers

`prefixOK U f L k` asks for preimages of all entries before $k$, with
$k\le L$. `prefix_np` packages the descriptions into a vector of
length $k$. The question includes the prefix, so checking the vector
is polynomial in the padded question length. It is antitone even on
the answer pattern yes, no, yes. The endpoints $0,L+1$ are respectively
true and false. `bisect_spec` preserves the bracket with gap at most
$2^{\text{remaining depth}}$. `sentinel` therefore returns the first
miss or $L$ in at most $\lceil\log(L+1)\rceil$ queries. An implementation
stops as soon as the endpoints are adjacent.

The uniform family in `four_way` has a single replay algorithm taking
the length and a padded $cN$-bit index. The predicate `clock` selects
the algorithms running within the deterministic exponential clock
on every index. The predicate `questions` selects legal families of
questions. The closure premise is exactly that the lower-half questions
for an allowed replay are permitted. `lower_half_certificate` supplies
their witness arrays. The complexity interpretation uses the actual
candidate strings as part of the query. This abstracts machine syntax.

* A list can be padded and indexed by rerunning its printer. A prefix
  of answer bits identifies an interval. Ask whether its lower half is
  entirely easy. `first_hole` proves that the lexicographically least
  successful tape is consistent with all the answers.
* In reverse replay every answer tape with the cutoff enforced even
  after a wrong guess. `enumerate_answers` includes the actual output
  and `transcript_clock` charges $2^q(T+M+q)$. Malformed outputs can
  be replaced by a fixed default.
* The same deterministic replay interprets the tape as a conditional
  program given $1^N$, or as a seed hitting the single coNP predicate
  of hardness. Variable-length programs can be indexed in length order
  with one extra bit. Enumeration in the other direction retains every
  successful length. The seed must work for all positions together.

For symmetric selection, reject submissions without valid yes witnesses
before comparing tapes. At the earliest differing bit a spurious yes
could not have a witness. `transcript_order` proves the true tape wins
against any different valid submission, preferring yes. Both players
can force the same output by presenting the true tape.

**Corrected prefix example.** In $\{000,001,010\}$ take prefix $0$.
Both $00$ and $01$ have preimages. The former is full and $011$ is
missing from the latter. In the frozen example $\{000,001,100\}$ the
$01$ child was empty. `prefix_obstruction` checks both statements.

### Inverting the doubling tree

`chainOut` saves each extra bit, newest first. A surjective one-bit
stretch map permits inverting the saved bits in reverse order.
`invert_chain` makes this precise. The resulting pair map is `doubling`.
If every sibling pair is invertible, `invert_tree` reconstructs a root
realizing every prescribed leaf. At a leaf place the hard table bit
in coordinate zero and fill the other $u-1$ entries with zero, for $u>0$.
A path uses $d$ copies of the $ug$-gate map and $ud$ three-gate selectors.
`reverse_korten` uses the resulting no-root premise when $du(g+3)\le s$.
The paper algorithm asks one existence question and then at most $u$
prefix questions per inversion. The tree has $M-1$ internal nodes.
After a failed pair, undo at most $u$ chain steps, unavoidably encountering
a missing one-bit extension. The bound is $(M-1+u)(u+1)$ queries beyond
table generation. This reduction retains the exponential clock in $N$.

## 3. The two sparse dictionaries

Split into $M/L$ rows of length $L$. Construct all row and column
minterms, or construct all squarefree monomials by extending products.
All nonempty column masks of size at most $h$ cost
$\sum_{j=1}^h(j-1)\binom Lj$. Within each row recursively remove $h$
entries until at most $h$ remain. `split_groups` constructs the actual
list of subsets and proves equality of every sum, including over the
binary field. `ceil_groups` and `floors` bound the number of groups by
$M/L+\lfloor t/h\rfloor$. Each group needs one product and one addition.
Thus `sparse_synthesis` has the exact ledger
\[
 F(d,M,t,L,h)=2(M/L+L)+d+\sum_{j=1}^h(j-1)\binom Lj+
              2(M/L+\lfloor t/h\rfloor). \tag{1}
\]
For truth tables, minterms are disjoint so XOR agrees with OR.
For ANF the tensor factors are the high and low monomials. The kernel
identity allows either dictionary without a uniformity assumption on
the support. The compilation of these two dictionary choices into
numbered records uses the same fan-in-two gates as the lookup proof.

### A quantitative rank obstruction

For $d\ge128$ take $1024d\le L\le2048d$ dyadic and $h=\lfloor d/128\rfloor$.
Weight the binomial expansion by $A^{-j}$ for $A=2^{16}$.
`weighted_masks` and `mask_bound` bound the library by
$h A^h(1+1/A)^L\le d 2^{\lfloor d/2\rfloor}$.
The induction in `half_margin` pays the remaining lower-order terms.
`joint_fraction` proves, for $2^{20}t\le P2^d$,
\[
 64d\left(PF(d,2^d,0,L,h)+2\lfloor t/h\rfloor+3P\right)\le P2^d .
\]
For one block at $s=5N$ the scale bound gives $2^d\le64ds$.
`linear_syndrome` chooses independent pivot columns spanning the column
space and solves every right side on weight at most the rank. The result
has a fitting bill for each rank through $\lfloor M/2^{20}\rfloor$.
The same final system realizes a consistent adaptive transcript by
replaying the deterministic next query. At rank $b+1$ counting gives
a missing syndrome by `missing_syndrome`. This proves the order of the
obstructing rank. For general fixed polynomial growth, enlarge the
constant in the choice of $L$ first, decrease $h/d$ next, then decrease
the allowed weight fraction. The integer constants in Lean are sufficient
under the displayed factor 64.

### Fixed-seed candidate costs

| Family | Computation after hardwiring the seed |
| --- | --- |
| Reed–Muller | Sum the allowed degree layers as in `rm_terms`. Any $O(N)$ active ANF coefficients fit the sparse bound as $M/N$ grows. |
| Genus-zero evaluation | Use Horner on $k$ coefficients with the polynomial-basis ledger below and a final linear output. |
| Affine subspace masks | For each of $k$ masks, compute at most $d$ binary dot products, combine by AND and XOR the results. `ag_subspace` covers both prices when $kd^3\le N$. |
| NW | Different polynomials intersect in at most their degree by `design_intersection`. The $d$ banks each cost an ordinary lookup. At $q=\Theta(N/d)$ this gives $O(N/\log N)$ plus address arithmetic and the predicate. The latter must also fit. |
| Power small bias | `bias_multiplier` selects the fixed multipliers $v^{2^i}$ by address bits. Each binary linear map and its multiplexers cost $r^2+3r$, followed by the dot product. `bias_kill` verifies $d(r^2+3r)+r$ and the $164220$ example. |
| Margulis–Gabber–Galil labels | `shear` and `shear_inverse` implement the eight signed coordinate choices. Their bit cost is linear in the vertex width. `checkpoint_replay` recovers any requested vertex. |

For the walk take dyadic $M/N\le L<2M/N$ and $k=2^{\lfloor\log N/4\rfloor}$.
Each of $R=M/(Lk)$ groups stores the initial vertex and $3k$ direction
bits. By `walk_storage` their total length is at most $M/k+3N$.
Separate lookups and replay give
$O((M/k+N)/\log N)+O(k(L+\log k)+L)$.
At $5N$ we have $L=O(\log N)$ and at the power price
$L=O(N^{1/10}\log N)$. Both terms are $o(s)$.
`walk_limit` combines the two smallness estimates. These candidate
results are per-seed upper bounds under the indicated implementations.
They do not apply to arbitrary predicates, codes or walk encodings.

## 4. Limited reuse and a singleton

Partition the table into $P=M/Q$ blocks. An order is a permutation of
these positions. On each block keep a cone for the output in the original
topological order. A wire may be replaced by a constant when its original
value is constant on that block. A gate is live across every cut from
first to last use, including intervening gaps. The class $\mathcal C(s,Q,w,H)$
uses at most $s$ binary gates and at most $w$ live records across each cut
in at least one of the $H$ allowed orders.

### What is carried

A record contains the ID, two source IDs and four truth bits. The state
also retains the cumulative number of births. Each block has a mode bit,
an $a$-bit birth count $g$ and an $a$-bit output field. With $v$ old records
the paid payload is $cg+6v$, where $c=3a+10$.

* Ordinary mode sends all new records. Old and new records each receive
  activity, retention, and two two-bit operand controls. Read unmodified
  sources from active earlier IDs or public wires. Substitute a justified
  constant at a stopped wire. `retained_gate` proves preservation of the
  gate value for both inputs and every binary operation. Induction over
  the topological order gives the block output. A retained record can
  still point at an old private parent if that operand is overridden when
  the record is next active.
* Raw mode sends $r$ retained births, one retention flag per old ID and
  $Q$ literal bits. Put $r$ in the output field. Indeed $r\le g\le s<2^a$
  by `raw_field`. For $g>w+\lceil Q/c\rceil$ and $r\le w$,
  `raw_capacity` gives $c(g-r)+6r+5v-Q\ge c$, which pays the raw cost.
  The decoder still charges all births. Unused padding is fixed to zero.

In an honest simulation the carried IDs are exactly the intervals
crossing the next cut. The decoder may also allow extra paths, for
example when a dead ID is reused. The count uses the actual graph paths
with their multiplicities. Transitions use canonical sorted tables and
are indexed by their unpadded fields. This convention prevents distinct
paths with the same order and identical frames. The first state is
empty, the final cut retains nothing, and the sum of incoming counts is
at most $w(P-1)$.

### Decoding, counting and the clock

The frame header and incoming state determine the full paid length.
`parse_unique` compares equal padded streams by taking equal headers,
then equal complete frames, and finally applying induction with the new
state. `fixed_pad` and `path_count` count the resulting codes. The
order index needs $\lceil\log H\rceil$ bits. `payload_total` gives
\[
 D=(3a+10)s+6w(P-1)+(2a+1)P+\lceil\log H\rceil . \tag{2}
\]
For any candidate prefix in original order, filter each transition
on the fixed positions in its block. The recurrence `paths` sums the
successor counts over the transition list. It retains duplicate
successors. `dp_split` checks additivity and `path_split` proves the
actual survivor partition on every proper prefix. Choose a smaller child.
By induction on remaining length, fewer than $2^M$ initial paths leave
an empty fiber at a full word. `reuse_escape` combines (2), framing,
multiplicity and this argument. Its parameters are a finite type of
accepting paths and the framing and charging invariants above. Its proof
does not require counting distinct words.

For the explicit implementation, enumerate ordinary payloads only through
the stated threshold. Larger private cones are raw transitions, for which
only the retained records, flags, header and literals are enumerated.
Both the state and the transition index therefore have $O(wa+Q+a)$ bits.
The graph and the dynamic program fit $2^{O(N)}$ when $wa,Q,\log H=O(N)$
and orders are enumerable within that clock. Counts use polynomially many
bits. The generation of this graph from the cone rules and the runtime
analysis are the paper implementation of the finite theorem.

### Eventual scale and the three tests

Set $Q=2^{\lfloor\log N\rfloor}$ and $w=\lfloor CN/a\rfloor$.
For $s\ge cN$ polynomial we have $a=\Theta(\log N)$, $Q>N/2$,
$aw\le2CQ$, $2a+1=o(Q)$ and $\log H=o(M)$ for the affine family.
`limited_ratio` gives $4kD\le(3k+1)M$ eventually for every fixed $k$.
This is $D/M\le3/4+o(1)$. The finite input bounds to that theorem
are separately visible in `ratio_bound`. The lower envelope is checked
for $5N,\lceil N^{11/10}\rceil,N^4$ in `ladder`.

Join private cones by a complete selector on the high bits. The full gate
cost is $3(P-1)$. Only the path of the chosen block needs to be active
after specialization. At each depth, an interval crossing the cut contains
the same final leaf on the left. `mux_width` injects the crossing gates
into depth and one of three roles, proving width at most $3\log P$.

1. Replicate an arbitrary lookup on $R=\Theta(Q)$ positions within each
   private block. Taking a sufficiently small fixed fraction makes
   $P\,O(R/\log R)+3(P-1)\le s$. `private_tables` counts $2^{PR}$ distinct
   choices, hence $2^{\Omega(M)}$.
2. For block weights $w_i$ with total at most $t$, `block_price` proves
   \[
   \sum_i F(\log Q,Q,w_i,L,h)+3(P-1)
     \le PF(\log Q,Q,0,L,h)+2\lfloor t/h\rfloor+3(P-1). \tag{3}
   \]
   The explicit `private_fraction` applies if $P Q\le64s\log Q$.
   More generally the ratio is bounded for a fixed polynomial scale.
   Rescale the dictionary constants as in §3. Pivot positions need no
   dispersion hypothesis.
3. A word returned by the path search beats every qualifying circuit
   at this charge. Section 5 shows why an unrestricted small circuit can
   nevertheless produce a word outside the graph.

### Formula scale

There are at most $4^s$ balanced-parenthesis shapes, $16^s$ operator
assignments, and $(d+2)^{s+1}$ leaf assignments. Sum through $s$ using
a factor $s+1$. In `formula_enumeration` take
$t=\lceil\log(d+2)\rceil$. The logarithm of this bound is $O(N)$ when
$s=O(N/\log\log N)$, giving another enumeration singleton.
At $5N$ take $r=\lfloor\log(\lfloor5N/3\rfloor+1)\rfloor$ and $R=2^r$.
Use a balanced selector with each leaf choosing one of the remaining
$d-r$ variables. Different choices disagree at a suitable address and
assignment by `formula_distinct`. `formula_failure` proves the mux price
fits and $(d-r)^R>2^{CN}$ eventually for every fixed $C$. This is an
obstruction even to enumerating distinct formula outputs.

## 5. Ordered-cover obstructions

An order cuts the $M=qT$ bits into $T$ chunks of $q$ bits. For each
endpoint pair, include every available intervening label in the
corresponding set. For a fixed accepting skeleton, choices in different
chunks can be concatenated freely. `rectangle_bound` gives the product
bound from this splicing property. `Covers` is the resulting interface
for a family of candidate words. It permits different skeletons for
different seeds. No bound on the number of skeletons is needed.

Suppose each exact chunk label has mass at most $1/R$ when sampling the
seed uniformly. There are $N_0=HT2^{2W}$ boundary keys. A label set of
size below $R/N_0$ occurs with probability strictly below $1/N_0$.
`avoid_rare` avoids these events simultaneously. In any covering graph
the resulting seed uses a skeleton with no such small set.
Consequently $R^T\le N_0^T B$ by `boundary_union`, where $B$ bounds
the number of words per graph. This form works without rounding
$B^{1/T}$ or assuming independence across chunks.

### One projected polynomial

Identify positions with the $2^d$ elements of the binary extension
field and project onto $r$ binary coordinates, $K=2^r$. Lean allows
any finite field and surjective additive projection. `interpolation`
uses the degree-limited polynomial space and the Lagrange formula on
distinct positions. Translating fibers gives exact uniform probabilities
on every selection of at most $2l$ positions.

Write $u=\lfloor\eta q/8\rfloor$. If the hash deficit is at least
$4u$, `pack_pairs` finds $2u$ disjoint colliding pairs. Each deletion
can lose at most two units of deficit. Ordered choices of $l\le u$
pairs number at least $(u+1)^l$ by the descending factorial.
`many_pairs` also counts both orientations. Thus unordered pairs in
ordered sequences contribute at least $(\eta q/8)^l$. On the expectation
side, at most $q^{2l}$ oriented lists are possible, and a prescribed
disjoint list has probability $K^{-l}$ by `collision_probability`.
Removing the orientation factor gives $(q^2/(2K))^l$.
`moments` double-counts the incidence relation. Under
\[
 l\le\eta q/8,\qquad HT(4q/(\eta K))^l<1,\qquad
 HT2^{2W-\eta q/2}<1, \tag{4}
\]
`good_hash` supplies one polynomial common to all chunks. The
$u+1$ estimate handles the fractional rounding loss.

For this polynomial sample a $K$-bit array $z$ and emit $z_{h(x)}$.
The projection onto distinct buckets is onto. `lookup_flat` bounds
the mass of every specified chunk. Its exponent is at least $q-4u$.
The rectangle inequality contradicts $B\le2^{(1-\eta)qT}$ by
`real_fraction_gap`. This proves `fractional_general`. The integral
specialization is `fractional_cover`. The seed has $2ld+K$ bits. Field
evaluation and the lookup use $O(ld^2+K/\log K)$ gates for $K\ge2$.

### Two hashes and additive saving

Draw two independent polynomials of degree below $l^2$. Edge $x$
joins the two projected values in disjoint vertex banks. For a
prescribed list of distinct edges, a set of disjoint endpoint matches
has probability $K^{-t}$ for $t$ matches. `endpoint_matches` interpolates
separately in the two banks. Its difference map is surjective by setting
one endpoint of each match to zero and the other to the desired
difference. Equal realized vertices do not identify the underlying
random coordinate variables.

For a trail of $l$ distinct edges choose a starting bank and an ordered
edge list. The $l-1$ successive matches use disjoint endpoint slots,
proved by `port_injective`. Invalid lists have empty events. The union
bound in `trail_union` is $2q^l/K^{l-1}=2K(q/K)^l$.
For a closed trail the last edge also matches the first. A two-edge
cycle of parallel edges is included. For $l$ edge-disjoint short cycles
encode their lengths $j_i$ by subtracting two. The union contains at
most $l(l-1)$ distinct edges. `loop_port_inj` proves disjointness
for the dependent collection of slots. `closed_lists` pays two starting
sides and $q^{j_i}$ ordered names per cycle. For $4q\le K$ the bound is
\[
 \left(2\sum_{j=2}^{l-1}(q/K)^j\right)^l\le (1/6)^l,
 \qquad 2\sum_{j=2}^{\infty}4^{-j}=1/6 .
\]
The finite product and infinite series are checked by `packing_union`,
`cycle_product` and `cycle_geometric`. With $8KHT\le2^l$ the two
probabilities together, multiplied by $HT$, are below one.

Here is the graph step underlying those events. If an edge subset
has no private endpoint, follow alternating exits until the first
repeated edge. For an even gap take the intervening cycle. For an odd
gap remove the repeated edge and close the remaining even sequence at
the common endpoint. `cycle_extract` constructs the injective sequence
and proves closure. `short_cycles` takes the initial $l$ edges of any
long cycle. `few_cycles` encodes an arbitrary hypothetical packing of
$l$ short cycles into the sigma-indexed lists counted above.
`delete_cycles` maximizes the number of disjoint cycles, deletes their
edges, and proves the remainder has a private endpoint in every nonempty
subset. At most $l^2$ edges have been lost.

A leaf endpoint can be assigned last to realize any required edge
value without disturbing the other edges. `forest_onto` proves this
for all targets. Over the binary field this is independence of the
incidence forms. `forest_flat` gives the mass bound for the XOR lookup
$z_{h_1(x)}+z'_{h_2(x)}$. Therefore $R=2^{q-l^2}$ suffices. Applying the
boundary inequality to $B=2^{qT-\Delta}$ gives
\[
 \Delta\le T(2W+l^2+\lceil\log(HT)\rceil). \tag{6}
\]
`two_hash_obstruction` instantiates all graph and probability hypotheses.
Its remaining covering premise asks that every pair of polynomial seeds
and both lookup arrays be covered. This follows for a cover of the
budget class when the candidate price fits. Rounding $\log(HT)$ up is
the sole integer-log relaxation in that statement. Before rounding,
`boundary_union` gives the stronger multiplicative inequality directly.

One Horner step uses $d^2$ pair products, $d^2-(2d-1)$ convolution XORs,
at most $d(2d-2)$ reduction XORs and $d$ coefficient additions.
`horner` proves $4d^2-3d+1\le4d^2$. A sufficient bill is
$8l^2d^2+1+2\,\mathrm{lookupPrice}(K,L,r)$.

### Boundary restriction and the bottom of the ladder

For **both** asymptotic applications require $Q=o(M)$. In particular
this follows from $s\ge cN$ for fixed $c>0$ and $Q=O(N)$ by
`scale_separation`. The dyadic condition matters. If $M\le Cq$
and both $q,Q$ are powers of two, then eventually $Q\mid q$ by
`boundary_exists`. Coarsening to $q$ is then legal. The same condition
is used when taking a sufficiently large fixed multiple $q$ of $Q$
for the short one-array list.

For a fixed fractional saving take $K$ just below a sufficiently small
constant times $M$, dyadic $q$ just below $\eta K/16$ and
$l=\lceil\log(2HT)\rceil$. With $\log H\le\mathrm{poly}(d)$ the field
charge is polynomial in $d$, and the lookup fits by the small choice
of constant. The first two inequalities of (4) hold. Hence a cover
forces $2W+\log(HT)\ge\eta q/2$. Rescale by a fixed integer constant
and apply `fractional_width` to obtain $W=\Omega(M)$.

For $0<\eta\le1/2$ the matching upper bound stores a $b$-bit description
and emits its table in a fixed order. This uses $O(M)$ state bits and
at most $2^b\le2^{M/2}\le2^{(1-\eta)M}$ paths. This argument guarantees
the requested saving only for $\eta\le1/2$.

For savings sufficiently close to one, no width suffices. On the ladder
$s=\Omega(N/\log N)$ we have $a=u+O(\log\log N)$ for
$u=\lfloor\log s\rfloor$, so $M<4b<16su$ eventually. The lookup
payload from §1 gives $R\ge su/128>M/2048$. At $\eta=4095/4096$,
even the union of all $H$ graphs contains at most $H2^{M/4096}<2^R\le |B_N|$ words
eventually, since $\log H\le\mathrm{poly}(d)=o(M)$.

For the short-list regime take $W=O(N)$, $Q=\Theta(N)$ and $s\ge cN$.
With $q$ a large fixed multiple of $Q$, $K$ dyadic just above $16q/\eta$,
the resulting seed has $O(N)$ bits and the candidate cost is $o(s)$.

For additive saving choose $K$ as a smaller fixed fraction of $M$,
$q=K/4$, $l=\lceil\log(8KHT)\rceil$. Under **the same separation**
$Q=o(M)$ these boundaries exist eventually. Here $T$ stays bounded,
$l^2\le q$ eventually and $l^2+\lceil\log(HT)\rceil$ is polynomial
in $d$. The lookup constants can be made small enough to pay twice.
Equation (6) and `additive_saving` give
\[
                    \Delta=O(W+\mathrm{poly}(d)). \tag{5}
\]

At $N=256,s=4$ the kernel computes $a=9,b=97,d=8,M=256$.
Take $Q=M$, $H=T=1$ and $W=0$. Use a single start and end state
and one transition per distinct word of the actual evaluator image.
`bottom_counterexample` constructs that label set. Its size is at most
$2^{97}\le2^{128}$, so the saving is at least $128=M/2$ with zero
state bits. The finite instance illustrates the problem with dropping
the boundary assumption. More generally for $s=\Theta(N/\log N)$ we
have $M=\Theta(N)$, so the same $Q=M$ construction is allowed at every
length. There is no interior boundary for a smaller chunk. This also
explains why the finite example by itself need not refute an eventual
assertion.

## 6. Oracle models and forcing

### Record price

Reserve repeated-pointer XOR, whose ordinary value is zero, and recode
any displaced zero gate by the constant Boolean operation. A marker
contains the first operand twice. Each following record carries an operand
and a continuation bit. `mixed_encoding` checks recovery of the operand
sequence, price equal to its length and distinctness of continuation
records from the marker. Use the final slot as the only readable output.
A unary oracle at a fixed oracle is a Boolean unary operation and takes
one ordinary record. Check caps and the unreadable slots before evaluation.
Pad with ordinary records to $s$ slots. The resulting record space is
still `Code`, of size exactly $2^b$. This argument charges each oracle
operand, including repetitions and constants.

### Stability and extensions

At an existential question choose any completion with a yes witness,
if one exists. Fix its queried evaluations on that path. Every remaining
completion then answers yes. In the other case all completions already
answer no. `force_one` and `force_adaptive` give stable transcripts
for questions depending on earlier answers, with a $qt$ upper bound
for $q$ questions of path cost at most $t$. Direct Boolean queries
fit the same forcing calculation. The quadratic safe clock takes
$q,t$ at most the outer normalized time.

Use multilinear literal products as the interpolation basis of the cube.
For each field the fixed evaluations define a linear map on the basis
coefficients. Let $S$ be the coordinates zero on its kernel.
A vector supported on $S$ is determined by its constrained evaluations.
The injective restriction count in `exceptional_cells` gives
$|S|\le R_F$. Outside $S$ choose a kernel vector and normalize its
coordinate to one. Multiply its multilinear interpolant by that
coordinate's literal product. The result is of degree at most two
in each variable. It is zero at all fixed evaluation points and
the Kronecker delta on the Boolean cube. `simultaneous_toggle` sums
these factored corrections for arbitrary changes off $S$.
`union_exceptions` pays for the union of the exceptional coordinates
over the finitely many constrained fields.

### Stages

For $J$ tasks of address length $p$, the sufficient room condition is
\[
                       2^{r-p}>R+J . \tag{7}
\]
At most $R$ prefixes touch an exceptional cell. `fresh_keys` embeds the
tasks in the complement and `storage_stage` extends their payloads.
`algebraic_stage` combines storage with a multiquadratic correction,
giving a polynomial change that vanishes on every fixed field point.
For multiple fields first avoid the union of their exceptional cells,
then apply the simultaneous toggles independently to the same Boolean
change. Seal every slice through the increasing storage length.
`seal_limit` gives the diagonal oracle for a compatible sequence of
sealed slices. The selection of machines and this infinite recursion
are the following paper application of the finite results.

For a normalized machine of exponent $j$, forcing all $2^N$ inputs
costs at most $2^{N+2jN}$ in the quadratic model. `power_room` gives
eventual room for every fixed $j$ at $r=\lceil N^{11/10}\rceil$ and
$p=N$. Dovetail by handling the first
$\min(N,\lfloor\sqrt{r/N}\rfloor)$ indices, padding the enumeration
so that machine $i$ has exponent at most $i$. Even the cumulative bill
$O(N^2)2^{N+2\sqrt{Nr}}$ is $2^{o(r)}$. Every fixed machine is eventually
included. The uniform computation may query the extension, while a
single cost-$r$ Boolean gate with a nonuniform key reads the answer.
This gives the wire-priced relativizing and Aaronson–Wigderson
algebrizing barriers at the power price. No mandated multilinear
extension is assumed.

For the linear comparison, a fixed normalized exponent permits choosing
a storage constant above $2+2j$. A universal padded simulation with one
fixed exponent yields one oracle and constants depending on the language
after restriction. `fixed_constant` separates these quantifiers. Even
the strict inequality $5>1+2j$ fails at $j=2$. In the erased-tape unary
model the coefficient condition $j<5$ is enough. Nothing here establishes
an exact $5N$ collapse for all clocks. With a linear arity cap an
exponential-clock constructor can read every accessible cell.

### Parallel recovery

Run the deterministic Boolean-query list printers for the current stage,
answer new queries by zero and freeze them. The cumulative number of
printed tables and queried cells is $2^{o(s)}$ by the same scheduling
calculation. Use leading tag zero and length $s$ for storage, leaving
$d$ address bits. Assign each printed word a fresh key. Seal the
accessible slice and choose a missing table by counting. In the longer
slice of length $1+d+2s$, use tag one and a fresh witness of length $2s$
to record a one exactly on each desired row. `store_and_hide` proves
this finite construction for every evaluator that can read a stored
table through one gate. `hidden_example` and `forcing_example` are
concrete finite witnesses.

Subsequent storage never writes a one into an old message fiber.
Fresh direct answers stay zero. The strictly increasing message lengths
and disjoint tags preserve all old rows. Ask all $M$ existential
questions in parallel, one per row. The answers recover the missing
table. Each fixed deterministic list printer eventually sees exactly
the transcript used at construction and prints only easy tables.
Enumerating short answer tapes as in §2 therefore rules out even
adaptive $O(N)$-answer constructors at these relativized lengths.
This separation concerns directly Boolean-querying list printers.
No extension-access lower bound for the hidden-message split is used.

## Reproduction and limits

[TRACK107_LEAN_STATUS.md](TRACK107_LEAN_STATUS.md) contains the precise
commands and scanner contract. The finite experimental checks complement
the kernel results. They include the small exact circuit images, replay
of 4,096 specialized blocks, incidence ranks and simultaneous toggles.
They do not supply an implementation of arbitrary complexity classes or
an experimental proof of any asymptotic limit.
