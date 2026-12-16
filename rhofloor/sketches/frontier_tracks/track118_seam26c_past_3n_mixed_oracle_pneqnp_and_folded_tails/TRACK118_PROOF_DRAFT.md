# Track 118 · Proof draft for Seam 26C

This is a companion to the frozen [report](../../blueprints/seam_26c_mixed_oracle_past_3n_once_paid_cuts_and_rare_folded_counting/SEAM_REPORT.md).
The [ordered signatures](TRACK118_BRIEF.md) give the exact hypotheses of
the 166 leaves of `track118_master_capstone`. Below, a field of a Lean
structure is a hypothesis for its users. A complexity assertion about an
implementation requires the construction described here. All logarithms
in bit budgets are binary. Lean's `Real.log` is natural.

## 1. A uniform diagonal above three

`past_three` constructs `diagonal D` before quantifying the threshold,
oracle, and price. Integer division gives the floor of $Dn/L$. Strict
inequality against this floor is equivalent to strict inequality against
the real price for integer costs. The result applies to every natural
$D$, including zero. It has no common clock for all $D$.

**Presentation of a circuit.** Use Track 116's `Pruned` ledger, postfix
pieces, and actual oracle throughout. Prune the output cone. Keep
branch points and output, assigning each other gate to the first piece
reached on its unique outgoing wire. Raw branches have one-leaf pieces.
Count outgoing occurrences individually, even when their heads agree.
A binary gate consumes two pins for one unit. Each query consumes its
arity in pins and price. The nonbranch wires, constants, and all used
raw inputs therefore give Track 116's `pruned_identity`. The number of
pieces owning reads is at most the number of used inputs plus one.
At price at most $4n$ the postfix tape fits $32n+1$ positions. Indeed
there are at most $4n$ gates, $8n$ pins, $4n$ unary query arity tokens,
$n$ raw branch leaves and at most $5n+1$ separators. Forward numbering
of owners gives the order condition. The ledger permits extra shapes.
The gate-to-piece translation and this packing argument are on paper.
The Lean proof starts with an arbitrary such ledger and does not assume
the existence of a light cut or a successful intervention.

**Read owners and incidence.** If the deficit in distinct owners is
at least $3L$, Track 116's `repeated_reads` selects $3L$ extra reads
and at most as many representatives. Otherwise take all distinct owners
except the output as $B$. A representative suffices at each selected
owner since the other reads are fixed. This bypasses the preliminary
merger tests. Let $G$ be all branches, $T=(G\setminus B)\cup\{o\}$,
$S=\{v\in B:f(v)=2\}$, $m=|S|$, $v=|T|$. The nonnegative residue of
a branch is $f-2-[v\in B\setminus S]$, with sum $F$. Summing the
pointwise identity in `branch_bill` and adding the pin identity gives

$$m+s_0+2=v+2|B|+F+c+g+n.$$

Here $n$ is the number of used inputs in the exact identity. Selection
uses only the weaker bound with the distinct-owner count, so unused
variables cause no problem. The additive form avoids truncated subtraction.

**Paying for a suffix.** Lean uses
$a=\lfloor Dn/L\rfloor+4\lfloor n/L\rfloor$. Its $R$ excludes the
output. When $F\ge a$ take the empty branch set. Otherwise take the
last $\min(a-1,|G\setminus B|)$ branches in the induced order. Repeated
removal of the maximum proves upward closure. Only heads in
$B\cup R\cup\{o\}$ can be reached directly from $R$. Their sources
consume at most $2|R|+F\le3a$ occurrences in the low-residue case.

When $F+|R|+1\ge a$, contract $B\cup R\cup\{o\}$ to one dummy vertex
in the two-head graph. Its used vertex count $w$ satisfies
$w+4L+\lfloor n/L\rfloor+1\le m$. Track 116's `accumulate` applies
with growth denominator $L$, exponent $L$ and target $4L$.
Indeed $(L+1)(w+4L)<Lm$ and $m\le n\le2^L<2^LL$.
The ball proof counts edge IDs, so loops and parallel edges survive.
At each contraction the extra dummy costs at most one vertex. Lifting
adds no more fresh vertices than the contracted endpoint count.
The resulting $U$ costs at most $4L(4(L+1)L+2)$ edges, eventually
at most $a$ by `eventual_room`. In the remaining case all unmarked
branches are in $R$. Choose any $4L$ owners in $B$. They cost at most
$12L+F\le4a$ occurrences and there are no remaining unmarked heads.

`exposed_heads` takes $Y$ to be new marked heads and $Z$ the remaining
unmarked heads. Lifting yields $|Z|+4L\le |U|$. Free representatives
of $U\cup Y$ and record $Y\cup Z$ and the output. The surplus is at
least $4L-1\ge3L$. The outgoing bill of $U\cup R$ is at most $7a$.
In particular the free reads, retained roots, boundary and occurrences
fit the $20a$ allowance of the selection argument. A suffix feeding a
selected owner is legal. The piece order, independently of which set
owns a vertex, is topological.

**Splitting.** Track 116's `menu_recovery` uses a heaviest fiber. The
frozen bits replace outgoing signals while their own equations are
checked. Both inclusions in the fiber equality follow by induction on
the piece order. Thus a cell of at least $2^{3L}$ rows would be
monochromatic. `menu_bits` bounds the number of possible cells by
$2^{(400+1000(D+4))n}$ using two name fields of $O(L)$ bits per
named occurrence, plus linear tape and mask costs. The global
conditional-expectation assignment `splitAll` splits every such cell
at once. This dispenses with allocation of disjoint cubes.

The operation count uses a topological evaluation per row and menu,
with one actual query per query node. For malformed lists, discard or
evaluate strictly forward references only. In the set-theoretic menu
the checks quantify a bank of $32n+1$ bits. Even enumerating that bank
costs only $2^{O(n)}$. Recomputing the integer weights at each of $2^n$
rows uses $O(2^n+O_D(n))$ bits per sum. Multiplying these loop bounds
gives a direct $2^{O_D(n)}$ implementation. This is a paper runtime
analysis of the Lean finite function.

## 2. The ordinary decision consequence

`containment_separates` binds the machine predicate, mixed class,
ordinary language and compiler explicitly. Its premise fixes one oracle
and one common price constant before the language-dependent eventual
threshold. `InP poly ≠ NP` concerns these supplied predicates. Applying
it to ordinary complexity classes requires the following instantiation.

* Encode a price-$Cn$ netlist by a topological record stream including
  pointers, binary tables, query arities and the output. Pad descriptions
  to $h=O_C(n\log(n+2))$ bits and define the invalid output to be zero.
  Read the first $h+1$ rows. `slice_hardwire` and `slice_size` give
  exact access through $Cn$ at a cost of $2^{Cn+1}-1$ oracle bits.
  The resulting fixed-data evaluator is ordinary. A clock-$t$ machine
  can be unrolled with $t$ configurations on $O(t)$ cells and polynomial
  cost per transition. Equality tests and multiplexers select the
  hardwired answers.
* For $T=2^{Bn}$ take the inner circuit on $h$ bits testing agreement
  with a guessed $h+1$ bit string. For fixed large $B$, `cap_fit`
  puts both input counts below the stated cap. Pad the inner instance
  to $T$. Unroll its generator and the candidate polynomial decider
  inside the prefix circuit, asking for **rejection** on a completion.
  Pad to $T^j$ for a sufficiently large fixed integer $j$. For both
  lengths use a self-delimiting circuit encoding with trailing zeros.
  The second cap is at least the first by monotonicity. All gates and
  strings can be printed in $2^{O(n)}$ time.
* `missing_word` proves the cardinality gap. `search_correct` proves
  the zero-first prefix invariant, including the unassigned suffix.
  `nested_search` finds a missing word whenever both levels answer
  correctly. `finite_slices` instantiates both searches with an actual
  oracle bit, two descriptions and four possible outputs. Extend the
  selected prefix by zero on every other row. The compiler's `writes`
  and `clock` fields give this one direct language, including behavior
  on erroneous answers.
* `two_lengths` rules out eventual simultaneous correctness.
  `dense_spacing` chooses the least padded length above $t$ and bounds
  it by $t^2$ eventually, hence the outer length by $t^{2j}$.
  `valid_failures` strips malformed inputs after a polynomial syntax
  check with rejection on those inputs. The bounded-input language
  lies in NP by guessing the assignment and checking its circuit.
  All these machine and syntax instantiations remain explicit obligations.
* At a common padded length, guess the advice once per run of the
  witness self-reduction. Hardwire each restricted input in place,
  using padding to preserve that length. Accept only checked witnesses.
  `remove_advice` proves correctness with one good advice string,
  regardless of the others. `advice_size` bounds the count by $T^c$
  for $c\lfloor\log T\rfloor$ bits. Increase $c$ for rounding and
  polynomial padding.

No all-clocks containment or unconditional ordinary separation is asserted.

## 3. Static price, linear prescriptions, and singleton

**Discovery.** Prune a binary DAG, start from its output and number
each gate on its first depth-first encounter. Of the $2j$ ordered
pins exactly $j-1$ discover new gates by the image and injectivity
conditions of `discovery_pins`. The other $j+1$ pins name a gate, raw
input or constant. The Lean encoder uses the equivalent
postorder convention. `record_gate` enters each new signal by recursively
recording its two arguments, then appends its code. Repeated signals
use their pointer in the list of completed signals. A gate equal to an
earlier signal can use the earlier derivation. The proof preserves a
list without duplicates and gives a replay equation for every initial
stack. The enlarged list contains only old entries or signals in the
program. `distinct_bound` therefore limits new entries to the paid
gate count, even when the input bank has duplicate columns.

Each new gate uses one code and joins two transcripts. Induction gives
$2j+1$ tokens including $j+1$ references, all strictly below $j+d+2$.
For $j>0$ the last token is the root gate. Of the remaining $2j$ tokens
exactly $j-1$ are codes. `tape_mem` and `tape_bound` count these words
by Pascal's identity. `dfs_encode` proves that the finite archive decodes
to every bank output and `binary_image` derives the image bound.
`unrestricted_kill` applies this bound directly to all binary programs
and to an arbitrary bare subclass at either price. Index zero in `descriptions` counts
the $d+2$ direct outputs. The sum is

$$U=\sum_{j=0}^s 16^j {2j\choose j-1}(j+d+2)^{j+1}$$

with natural subtraction at zero. `dfs_bound` and `static_width` give
$\log U\le sa+10s\le sd+10s$. For any precision $R$, `quarter_image`
gives $4R(sa+10s)\le(R+1)M$ for $N\ge2^{10R+16}$.
`power_rounding` characterizes the least $s$ with $N^{11}\le s^{10}$.
The strict gap applies simultaneously to the unrestricted image and
any bare subclass, including once-paid cuts at either price. Applying
`coordinate_obstruction` to a projection gives the upper obstruction
on consistent measurements through $sa+10s+1$ coordinates.

**Simultaneous synthesis.** Row-reduce to $t$ independent equations.
Partition columns into packets of $B=2^{\lceil4\log d\rceil}$ positions.
The map from a packet to its image modulo prior columns is surjective
onto dimension $g_i$. These dimensions telescope to $t$. Omit packets
of gain zero and use the identity library when $g_i+2d\ge B$.
For every other packet, `test_projection` counts the zero tuples of
a nonzero projected functional on the first $g_i+2d$ masks.
`packet_failure` uses the annihilator of a proper span. The union bound
in `simultaneous_masks` chooses **one** library for every packet.
`lift_packet` restores the equal span after adjoining prior columns.
Solving for the syndrome gives an XOR of the designated masks in each
packet. Only prescribed equations are imposed. Unspecified coordinates
remain free, and the transcript of a consistent adaptive path replays
inductively.

Implement the high selectors as prefix trees. Make each low bank
privately per block, mask by the selector, then XOR across blocks.
Make both libraries and all group subset sums using affine gates.
Select one result per group per high row, mask by the row minterm
and XOR. Off-block zeros are valid stops. Every retained nonlinear
gate is private to a block, exactly the premise used by `routed_width`.
Balanced XOR trees and selector trees give six stages of depth at most
$d+2$. `routed_depth` sums these allowances. With
$L=d-\lceil16\log d\rceil$, `overhead` is the non-rank part of (5).
`library_price` absorbs rounding and the $2d$ extra masks per packet
when $L\cdot\mathrm{overhead}+2dA\le s$ and $t\le s(L-1)$.
The layout, the bounds for each stage and the limit justifying that
slack are on paper. In particular $A=M/B$, $P=O(N^{1/10}\log N)$,
$2^L\le M/d^{16}$, and $M=O(sd)$ make the slack eventual at both
prices. This gives the matching $(1+o(1))sd$ threshold between
complete linear coverage and the first missing coordinate system.

**Rank restriction.** Apply `annihilator_count` to the map from left
coefficients to the row sum. Rank-nullity and the finite-field count
of independent tuples give at least
$J(e,z)=\prod_{i<z}(2^e-2^i)\ge2^{z(e-1)}$ tuples on a bad matrix.
Independent vectors give a surjection from a column to $z$ bits.
`independent_columns` proves the exact fraction $2^{-zk}$ even after
an arbitrary bijective reshaping. Affinity is needed for counting
after a prefix. `affine_prefix` gives zero or two to the nullity.
Those facts justify the `Transform` record of tuple counts, prefix
splits and rank loss. The concrete enumeration and assignment of each
record from a matrix are on paper.

Use integer weight $2^{M-z(e-1)}$ for each annihilator. This replaces
division by $J$ with a weaker dyadic denominator sufficient for (6).
A bad output costs at least $2^M$. The total initial weight is below
$2^{2M}$ by `weight_bounds`. `descent_bound` halves the weight per
bit, and `avoid_ranks` excludes every forbidden result. The quantifier
in `fixed_enumerator` fixes the enumeration **before** the printer.
At most $2^{cN}$ maps and $zm=O(N)$ permit the tuple scans. Prefix
counts use polynomial-size binary elimination. Recomputing them at
each bit is within $2^{O(N)}$ for each fixed uniformly enumerable
family. No promise about every family simultaneously, or about all
bare circuits, follows.

**P2-2.** Across 1,198 realizations, **571 realizations** exhibited
affine reuse, involving **1,697 crossing affine gate IDs** in total.
There were zero nonlinear crossings. The separate observer in the
verifier records every successful return from the frozen realization
routine and checks the nonlinear count before aggregating.

## 4. Natural folds

**Background.** Allocate the reachable DAG by increasing depth. At a
layer of width $w_i$ any permutation of its interval is legal under
both folds when $2^a\ge s+d+2$. Matching fixed fields give the same
root and recursively the same ordered children. Reachability recovers
every placement, even with duplicate subfunctions. `recover_placement`
proves this propagation and `placement_count` counts injectively encoded
permutations with all other fields free. These two facts are used with
the above interpretation of the fields.

There is a short alternative to Stirling's estimate. The exponential
series gives $x^n\le 2^{2x}n!$. Choose $x=2^r$ within a factor two
below $s/$depth. Multiplying across layers gives
$2^{rg}\le 2^{2s}\prod_i w_i!$ for $g=\sum w_i$.
`background_mass` consequently gives $\pi\ge2^{-t-\mathrm{loss}}$
provided $a+(2a+4)g+2s\le t+\mathrm{loss}+rg$.
Here $a-r=O(\log d)$ and the synthesis estimate gives
$dg\le t+O(s\log d)$. This proves (7), with that final asymptotic
substitution on paper. A direct output fixes only the output field.
In the rare interval $M/128\le l\le M/64$, $M<4b$ puts every
prescription within the rank allowance eventually.

`routing_obstruction` applies to any deleted mass bounded by
$2^{-l-\mathrm{loss}-\mathrm{gap}}$. The deleted fraction is at most
$2^{-\mathrm{gap}}$. With gap at least three the old count remains
within $8/7$ of the reduced count, enough even for one-sided relative
slack on a single bit. A union of $2^v$ cylinders each fixing $k$
bits has the required small mass for $k-v\ge l+\epsilon M$ eventually.
This rules out decoding that uses only the relative effect of such a
signal. It leaves exact low bits and arbitrary reductions open.

### 4.1 Finite support and counters

**P2-1.** All direct-name arguments for finite support and for the
fallback histogram require **$2^a\ge s+d+2$**. This corrects the
unqualified finite statement of Theorem 7. `available_ID` proves that
the reachable indices under either fold are exactly those below the
smaller of the name space and current pool length.

A bank is a list of columns restricted to the queried rows, including
constants and raw columns. `Built` appends arbitrary binary functions
of two available columns. `Easy` is existence through a given size.
Using these same codes on full columns extends the table. `History`
charges both-nonconstant pairs for fallback, including dead slots.
For modular support, keep only the essential cone, in topological
order, substituting zero for inessential pins. Every retained gate
costs one. Direct names encode the compressed list, and unused slots
can project zero on two zero pointers. For fallback that padding is
free. For modular it lies outside the selected cone. The existential
history model allows shorter lists for this reason. A witness whose
essential cone shrinks further still meets the cutoff.

The invariant in `compress_history` represents each available column
by a unary map of a simulated column. An uncharged gate has a constant
argument, so the unary map can be composed. A charged gate absorbs
the maps of its two arguments in a new binary code. `unary_output`
absorbs the final unary map in the generating gate, or uses one gate
for a raw output. This is why $H\ge1$ matters. `direct_history` proves
the converse. `exact_support` is the equivalence for both modes in
this representation. The projection between raw strings and these
histories, and the identification of a positive integer count with
a retained history, are representation arguments as above.

`finite_counterexample` checks $N=6$, power price $8$, $a=4$, $d=8$,
$D_0=16$ and $H=7$. The eight-input parity XOR chain costs seven.
Comparing all-zero input to each single-bit change, a raw column
responds to at most one flip. Backward substitution of a needed gate
adds at most one needed column. `cone_pins` therefore forces at least
seven gates. Only indices $0,\ldots,15$ can be named. Two constants
and eight raw inputs leave six accessible gates. `visible_prefix`
proves this bound for arbitrary histories, and both folds miss parity.

For the weighted count, `fallback_histogram` and `charged_dp` sum
over ordered draws with replacement, adding exactly the invalid
surplus to zero at each step. The state includes remaining credit.
There are at most $2+2d+2H$ columns since a new complement pair
requires a charge. Earlier signed references, truth codes, a presence
mask and multiplicities take $O((d+H)\log(s+d+2))=O(N)$ bits for
$H=\lfloor N/a\rfloor$. For the modular fold `cone_sum` specializes
Track 116's first-visit identity on the empty cylinder. A completed
local test is insensitive to all unread fields. The actual cone test
has this property by backward induction. Recording at most $H$
complete records and the output costs at most $a+(2a+4)H$ bits.
These are enumeration bounds, with polynomial handling of the actual
columns per key. They do not address arbitrary estimators.

### 4.2 Fallback error

Let $X$ count nonconstant IDs. Conditional on the past it grows by
at most one with probability at most $2X/D_0$. `rising_step` uses
$x(x+1)^{\overline j}=(x+j)x^{\overline j}$ including the case
$x=0$. `rise_iterate` and `rise_tail` bound the chance of reaching
$T$ by $2^{-j}$ when $32(d+j)\le T$. Before reaching $T$ a given
charge costs probability at most $(T/D_0)^2$. Multiplying conditional
bounds on any fixed $H$ slots and taking the union gives the input to
`charge_union`. No independence between successive charges is assumed.

Take $L=\lfloor\log(s/H)\rfloor$, $T=HL$, $j=\lfloor T/64\rfloor$
and $r=\lfloor L/2\rfloor$. Eventually $4L^2 2^r\le 2^L$ and
$j\le rH$. `fallback_upper` combines the moments and charge bound.
`dyadic_fallback` compares $HL$ with $E_f=H\log(s/H)$.
For a lower bound force $k=H+1$ projections, each drawing two live
names and adding one live name. Point the output directly to zero.
There are at least $(k!)^2$ such sequences of pointer pairs, checked
by `projection_histories`. The cost is $D_0\,16^kD_0^{2k}$ before
multiplicity. `fallback_zero` bounds the negative binary log of this
discarded zero event by $a+(8+2r')k$ when $D_0\le k2^{r'}$.
Choosing the least such $r'$ gives $O(E_f)$ at either scale.

### 4.3 Modular error

**Upper bound.** The formal essential-pin law is $(2,4,10)/16$,
even on repeated or controlling inputs. Attach fresh independent
subtrees at repeated visits while charging a memoized ID only once.
The original first visits embed in this unfolding. The modulo CDF
lies above the uniform CDF by `downward_quantile`, so common quantiles
couple each pointer downward. Start the larger uniform tree at
$S=s+d+2$ and ignore nodes below $h=\lfloor H/2\rfloor$, losing at
most $h$ distinct IDs. The embedding and joint construction of these
random variables are on paper. `independent_product` and
`independent_unfolding` give the required finite product and polynomial.

Write $u=\sqrt{h/S}/1024$, $x_m=\sqrt{m/S}/1024$.
For the mean excess $y_m$ of the earlier generating functions,
$f_m=(1+u)(1+3y_m/2+5y_m^2/8)$ and
$y_{m+1}=y_m+(f_m-1-y_m)/(m+1)$.
Instead of summing the propagated errors, `modular_bootstrap` maintains

$$0\le y_m\le4x_m-2u+128x_m^2.$$

This implies $y_m\le5x_m$. `drift` bounds the numerator by
$2x_m+128x_m^2$. The barrier grows by at least that amount divided
by $m+1$ by `barrier_step`. Consequently $f_S<2$.
`modular_markov` applies on a finite coupled sample space. Rewriting
the power by the exponential and using `modular_upper` bounds error
by $2\exp(-H\sqrt{H/S}/8192)$. Since $S=\Theta(s)$ the exponent is
of order $E_m=H\sqrt{H/s}$.

**Lower bound.** Now set $S=\lfloor(s+d+2)/2\rfloor$, $h=\lceil C_0H\rceil$
and choose a power of two $K$ between $\delta h\sqrt{h/S}/2$ and
$\delta h\sqrt{h/S}$. An AND with a direct zero still explores both
formal pins. Force a binary tree with $K$ projecting leaves above
$S$, reserving descending disjoint intervals of size
$\lfloor uS/(4K)\rfloor$ on levels of size $u$. `forced_interval`
bounds unused names and `forced_levels` sums the logarithmic cost.
Top pointers cost $O(\log s)$, leaf draws into $[0,S)$ cost $O(K)$
and the records below $S$ remain independent.

Keep the complete residue cycles of the modulo map. `thinning` checks
the retained range and gives $\alpha_m\ge1-m/D_0$. Reveal pending
targets in descending order. Conditional on the prior misses they
are independent uniform draws on the remaining range. With $u$ such
draws, $p=1/(m+1)$, hits $B$ are binomial. The new frontier is
$u-B+[B>0]J$, $0\le J\le2$, $\mathbb E J=3\alpha_m/2$.
Use the two Bonferroni bounds for a hit in `collision_drift`.
`collision_square` and `second_drift` use the binomial second moment.

Here is the normalization connecting these steps to the envelope lemmas.
The upper mean product is at most $\sqrt{S/m}$ by squaring each
$1+1/(2(m+1))$. Write $v_m=\mathbb E U_m^2$.
`second_scale` gives $mv_m\le(m+1)v_{m+1}+\mathbb E U_{m+1}$.
Since $1/\sqrt{m+1}\le2(\sqrt{m+1}-\sqrt m)$,
`second_envelope` yields $v_m\le3K^2 S/m$. Put
$w_m=\sqrt{m+1}\,\mathbb E U_m$ and $\epsilon=3/(2D_0)$.
`scaled_factor` bounds the multiplier below by $1-\epsilon$ in this
normalization. The collision loss is at most
$3K^2S/(m+1)^{5/2}$, bounded by
$(3K^2S/\sqrt h)(1/m-1/(m+1))$. Apply `first_envelope` with
$A=K\sqrt S$ and $B=3K^2S/\sqrt h$. Since $\epsilon S\le3/4$,
dividing by $\sqrt{h+1}$ gives a positive constant times
$K\sqrt{S/h}$ less $O(K^2S/h^2)$.

First take $\delta$ small, then $C_0$ large. The mean is at least
$4H$ and the second moment at most a fixed multiple of $H^2$.
`visit_probability` uses the Cauchy–Schwarz bound on the part above
$2H$, and `forced_visits` converts this to more than $H$ distinct hits.
Thus a constant conditional fraction of the forced zero event is lost.
`modular_zero` combines the event and moment bounds. The exponent is
$O(E_m)$ since $K=\Theta(E_m)$ and $\log s=o(K)$. The probabilistic
instantiation of the recurrences, these substitutions and eventual
choices of constants remain on paper. Neither tail argument assumes
early semantic pruning of a controlling zero.

**Relative accuracy.** A discarded mass at most $2^{-2\lambda E}$
gives relative error at most $2^{-\lambda E}$ for mass at least
$2^{-\lambda E}$. A zero prefix has the direct-name floor $1/D_0$.
A lexicographic prefix of length $r$ can be padded and repeated on
its low address bits. Choose a low minterm bank of size between
$(\log r)/4$ and $(\log r)/2$, precompute every mask and select
one per high row. This costs $O(r/\log r)$ gates, hence $O(r)+a$
bits at $r=\lfloor\lambda' E\rfloor$. Small fixed $\lambda'$ suffices
and shorter prefixes inherit the floor. This lookup argument is on
paper. The lower bounds on discarded zero also apply to relative error
because total mass is at most one.

### 4.4 Rare parents

For $2^q$ children compare the chosen estimate with every other one
and sum. `minimum_step` charges the upper factor once and any lower
factor once. `accuracy_bits` clears hundredths, giving $51q$ or $2q$
bits in the hundredth-power inequality. `walk_decay` telescopes those
inequalities. Fixing $g$ direct slots and the output costs
$a+(2a+4)g$ bits. On every occupied parent `witness_price` gives

$$100(a+(2a+4)g)\ge rl,\qquad r\in\{51,2\}.$$

Thus $g\ge(0.51l-a)/(2a+4)$ for one-sided estimates and the same
formula with $0.02$ for symmetric estimates. In the specified interval
`linear_floor` gives $s\le1600+9600g$ even in the weaker case.
Since $H=o(s)$, the strict cutoff condition in `rare_parent` holds
eventually. The two retained integer estimates are **exactly zero**,
independently of tie breaking. Background mass guarantees occupancy.
This conclusion is specific to the stated truncations.

## 5. Conditional approximate counting

`toe_onto` solves successive Toeplitz constraints by the last nonzero
coordinate in reversed indexing. Each new diagonal leaves earlier
equations unchanged. `pair_uniform` proves exact pair uniformity
after translation. There is also a direct initial-cover proof.
For $K=2^k$ and $C=|S|$, `few_collisions` chooses a seed with
$K\sum_y |S_y|^2\le C(K+C)$. `collision_image` gives
$C^2\le|\mathrm{image}|\sum_y|S_y|^2$. At $C\ge8K$ this covers
at least $8/9$ of the range, sufficient for `initial_cover`.

At round $i$ let $a_i=1+2^{i+1}$, $D=2^{a_i}$ and $K=2^k$.
Write $A$ for the uncovered set. `holes_fourier` uses Track 105's
character orthogonality to count pairs $x,y\in A$ with $x=y+v$.
The sum of squared unnormalized character coefficients, each weighted by
its sign at $v$, is $K$ times the new uncovered count. At zero this gives
`energy_sum`, namely $K|A|$. Suppose every nonzero character has mean
at most $1/D$ over the seeds. The trivial character contributes $|A|^2$.
For $|A|D\le K$ the mean uncovered count is at most
$|A|^2/K+|A|/D\le2|A|/D$. In `improving_shift` the minimum over seeds
attains this bound. Multiplication by $D^2/2=2^{a_{i+1}}$ proves the
next invariant. `covering_shifts` iterates until $a_r>k$. The finset
recursion `translates` adds precisely the subset sums and its size is
at most $C2^r$.

Use $w$ the least power of two at least $a_i+\lceil\log k\rceil$.
For two field seeds $u,v$ take bits $\ell(vu^j)$. A nonzero character
gives a nonzero polynomial of degree at most $k-1$. For nonroots
multiplication permutes $v$ and the coordinate is balanced.
`character_indices` identifies the nonempty subset of monomials,
`field_bias` applies the root count and `short_bias` calculates the
character bound. `shift_supply` uses Mathlib's field of order $2^w$
and a nonzero binary linear functional. `small_menus` supplies the
bounded sets of shifts. `tower_start` and `tower_step` prove the
Artin–Schreier obstruction and preservation of the next excluded
coefficient $cz$. Implementing the quadratic extensions, coordinate
functional and polynomial-time arithmetic by circuits is on paper.
`shift_seeds` bounds the sum of seed lengths by $48(k+1)$.
`quantified_bits` bounds all three blocks together by $54(b+1)$.

`quantified_cover` proves both implications for the finite cover test
under the shift-choice interface. At zero use exact nonemptiness.
`count_by_covers` and `estimate_factor` prove the estimate is zero
exactly for the empty set and lies in $[C,16(b+1)C]$. The maximum
accepted index is used. No monotonicity of answers is required.
`counting_family` instantiates the shift hypothesis, chooses the least
round count, and supplies a single family for every dimension and
every set. Only the correctness of the supplied answers is assumed
for the approximation guarantee.

Instantiate $S$ by the satisfying raw strings for the folded prefix.
The verifier is polynomial in the explicit data. The inner SAT call
tests a preimage and subset bits, the middle looks for a counterexample
target, and the outer guesses the Toeplitz and shift seeds.
`three_calls` proves the polarities at $T,T^j,T^{j^2}$ under the
three compilation equivalences. With $T=2^{BN}$, the linear cap
$\lceil\log T\rceil\lceil\log\log T\rceil$ or power cap
$\lceil\lceil\log T\rceil^{11/10}\rceil\lceil\log\log T\rceil$
covers all blocks by increasing $B$. Unroll the solver and generators
as in section 2. `conditional_count` records the corresponding
solver interface and `dense_three` transfers simultaneous failure
to dense ordinary scales. For $X=16(b+1)$, `long_increment` requires
$q\ge\lceil 3\log_2 X\rceil=\lceil\log_2(X^3)\rceil$.
Thus $X^3\le 2^q$ and $X^{100}\le (X^3)^{49}\le 2^{49q}$,
giving the step factor $2^{0.49q}$. `one_sided_singleton` gives
the final integer zero. Merge a short remainder
into the last step, trying every child. This produces a singleton for
the unrestricted price and hence every bare class at that price.
The ordinary solver is a hypothesis. This argument gives no unconditional
algorithm for rare-prefix relative counts.

## Reproduction notes

**P3-1.** The independent comparison uses scale $2^{96}$. Its initial
perturbation numerator is the **ceiling** of
$2^{86}\sqrt{h/S}$. Compute the integer square root of the floor of
$2^{172}h/S$, then increment unless the squared result times $S$
already equals the undivided numerator. Check both bounding inequalities,
including the exact-square case. Every polynomial update is rounded
upward too. The grid of all $1\le h<S\le50$, plus $(S,h)$ equal
to $(64,16),(1024,32),(4096,64)$, gives $20,825+48+992+4,032$
or **25,897 transitions**. This is an independently specified grid
matching the referee's transition total. The frozen probe is replayed
unchanged and its initial square-root computation rounds down.
