# Track 110 · Counting translated products by exposing only needed differences

The [frozen Seam 23A report](../../blueprints/seam_23a_paired_mc_past_1n_toward_3n/SEAM_REPORT.md)
supplies equation numbers and the program model. The [signature record](BRIEF.md)
gives every premise of the [capstone](../../../RhoFloor/Frontier/Track110.lean).
In the table, the cost is the exponent of two, up to polynomial factors.

| Problem | Exponent | Principal Lean results |
|---|---|---|
| Single affine readout | $2321s/2837$ | `system_walsh`, `merged_exceptions`, `frequency_dimension`, `dispatch` |
| Cyclic equations | $1139u/1250$ | `split_drop`, `cyclic_terminal`, `cyclic_tree` |
| One raw operand | $20000s/20973$ | `reverse_masks`, `symbolic_count`, `choose_raw` |
| Translated pair | $2106480000s/2106926607$ | `valid_moment`, `traversal`, `low_charge`, `paired_work` |

Here $s$ counts products in one original program. The cyclic problem has $u$
equations. All four estimates allow affine restrictions on raw inputs.
Signs and costs use ordinary arithmetic. Wire values use the field of two elements.

**Scope.** Lean proves finite sum identities, rank and support results, tree
and cost bounds, a conditional hierarchy implication, and finite obstructions.
Each algorithm uses the indicated interfaces. Examples include the pivot
coordinate equivalence in `symbolic_count`, the actual split tree of a scan,
and the tested-history distribution in `valid_moment`. The code does not
extract a machine implementation from Lean or certify the resource usage
of the Python program. Gaussian elimination, the production of the tree
data from arbitrary circuit descriptions, polynomial bit accounting, the
PCP construction and the simulation of machine models are mathematical
steps explained here. The verifier replays finite instances separately.

The immutable baseline for Seam 22A is revision
`36810bcc3ff791da828eeaf4a3894f0b7593167f`, path
`rhofloor/sketches/blueprints/seam_22a_dual_fourier_past_1p185_and_paired_3n/SEAM_REPORT.md`.
Track 108 at `6229f9517d30fcd25788ccebc650be88d78e2fd8` provides the
earlier Fourier, reverse, trace, routing and audit arguments adapted here.
The branch imports Track 105 for the common bit, character, rank and
triangular trace lemmas. The source checks also use the path controls of
Track 108 at `8186d584d43a54be0199a94d345bcb2fdd750f06`, and the scanner
and integrity checks of Tracks 106 and 107.

## 1. Single output

For a port $t=(l,a,b)$, `graph_table` sums the character on the four graph
points and obtains $2F(t)$. Dividing by eight gives $F/4$.
`gate_expansion` inverts the table. `affine_expansion` multiplies the
identities on the same input, so no independence is assumed. Summing over
the inputs and applying orthogonality gives (1) with $4^s$ cleared, even
when $v<2s$. The system of frequencies is empty or a translate of a kernel
of dimension $3s-D$. In a circuit the trace coordinates give $D=s+r$
by `joint_rank`. Triangularity supplies exactly one trace. Cancellation
outside the raw row span and counting the $2^r$ raw images give the other
branch of (3). `output_count` recovers the unsigned count from the bias.

For $j=2,3$, `merged_exceptions` checks all 32 five-bit inputs, with the
parity bit included in every cross term of $Q$. The two constant words
share the same all-equal restriction and the sign of their common bit.
The three resulting calls each consume four weights. With at most four
of either ratio left, pin at most eight arguments. `cross_term` gives the
two-variable Gaussian elimination identity.

`all_images` evaluates XOR closure after translation for all 256 masks and
checks the reductions on all 51 nonempty affine images. The low bit is
the output. The test for a two-coordinate chart checks injectivity on
the plane. Constant first bits, an absent zero triple, and full rank give
the forced and split cases. `line_return`, `plane_return` and `absorb`
express the surviving unsigned factors with linear signs on their support.
`second_pass` implements the reverse transform with the two arguments of
the binary coefficient exchanged. The simultaneous nullspace of the two
lists of quadratic operands has codimension at most $2f_*$. Translation
on it forces the character equality of `frequency_test`. Rank-nullity
then bounds the surviving frequency dimension by $d-t+2f_*$.
`support_choice` takes the least of the current, image and return dimensions.

The potential is $(837k+308(m+f_*)+339m)/2000$. The binary drops in units
of $1/2000$ are $339+1145$ and $339+2·1145$. The triple drops are
$339+837$ and $339+2·837+1145$. `rounding`, `powers` and the two
price lemmas use integer powers with denominator $10^8$ throughout.
The test $3^{855}<2^{1356}$ gives `unary_convex`. The induction
`paid_tree` allows unequal depths, dead calls and a single forced child.
The root potential is $(3158s-837D)/2000$. The circuit crossing is
$\min(r,(2321s-837r)/2000)\le2321s/2837$. The strict single-output
window is $c<2837/2321$. `tight_dispatch` constructs chains meeting
the two lines, and `dispatch` compares both earlier exponents exactly.

## 2. Cyclic equations

The empty system has rank zero and all assignments survive. On a
rank-three port the two branches fix $A=Z=0$ or $A=1,Z=B$. Each imposes
two independent pins before projection. `split_drop` accounts for the
possible further loss on projection. A plane with three survivors has
one forbidden point. `plane_exclusion` complements the chart to give
$ab=0$. Zero, one, two and four survivors need only failure, affine
restriction or deletion.

The Fibonacci split costs $434d/625$ by the bracket for $61796628/10^8$.
The indicator table in `forbidden_walsh` leaves $2t-d$ frequencies.
Replacing $434/625$ by $25/36$ for comparison gives the crossing
$d=72t/61$ with $(11d+28t)/50$. Every full split consumes at least
$(2·11+28)/50=1$. Summing $2^{-|p|}$ over prefix-free leaves in
`cyclic_tree` handles unequal depths. At $D=399u/250$ the primal and
dual charges are respectively $0.91112u$ and $0.911074u$. Both are
strictly below $1139u/1250$ for positive $u$.

## 3. Reverse scan

For (4), guessing the two reverse coefficient vectors requires two
translates of the row space. `guess_count` counts $2^{2r}$ choices.
The test map preserves ternary affine combinations. The fixed point is
unique by descending substitution. `guess_phase` cancels the trace terms.

Alternatively scan the combined mask in descending order. For fixed
$p_i$ the three tests in `three_rows` and their propagated expressions
are affine. When $\alpha_i=0$, syntax (4) forces a zero row and zero
second flip. The local omitted value contributes nothing in
`reverse_step`. Summing and transposing gives `reverse_phase`.
`reverse_masks` proves necessity, sufficiency and unique continuation
on a fixed input. Reject inconsistent children as they arise.

For counting masks only, release the raw $A_i$ to independent bits.
A nonconstant affine test bisects its current fiber. A forced test
preserves that fiber. `MaskTree` records these sizes and the counts of
zero $t_i$, forced edges and skips. `scan_dimension` derives the final
cardinality $2^f$ from the root $2^s$. At $t_i=p_i=0$ the propagated
expression vanishes. `skip_free` permits simultaneous arbitrary changes
to those coordinates. The injection in `formal_fiber` gives $u_0≤f$.

With $φ=161804/100000$ and $ρ=φ/2$, the normalized weights on a free
$t_i=1$ fork sum to one. A forced edge costs at most $φ/(2ρ)$ and the
other fork costs $(1+1/φ)/(2ρ)$. `scan_weight` proves (5) by induction.
Only at leaves do we discard $φ^{f-u_0}$. Under uniform unrestricted
masks, extend the independent pivot coordinates of $t$ to a bijection
with $r$ independent bits and a remaining coordinate. `rank_moment`
sums that product before restricting to feasible masks.
`golden_powers` checks $ρ^7<(47628/100000)^2$ and
$147628^{20000}2^{8757}<200000^{20000}$. Hölder with weights $7/9,2/9$
gives $|P|≤2^{s-973r/10000}$. `choose_raw` takes the smaller cost at
$20973r=10000s$. No prefix or suffix split enters this estimate.

## 4. Arbitrary depth

`cell_exact` gives the affine replacement of both products when the
difference is active and retains one product otherwise. `pair_sum` uses
both triangular uniqueness statements to count the unique pair. Under
the valid law, every active step tosses a fair bit and every inactive
step writes zero. `prefix_mass` and `full_mass` prove the resulting
multiplicity identity, including $\sum_{valid}2^u=2^s$.

For comparison, `holder_cost` proves (6) for every $a>0$.
`divergence d q` is $2^{D_2(q\Vert1/d)-q}$. `clear_divergence` clears
the endpoint denominators by raising to 10000. The intermediate value
argument gives roots strictly between $1017/10000$ and $1018/10000$
for $p=1/4$, and $2270/10000$ and $2271/10000$ for $p=1/2$.
`optimal_holder` proves the global bound by weighted AM-GM and exhibits
equality at $t=q(d-1)/(1-q)=2^{-a_*}$. Taking binary logarithms gives
$G_p(a)≤q$. The equality condition in AM-GM fixes $t$.

For the improved bound condition only on tested rows and inactive
positions. `condition_uniform` restricts the common point mass on the
current fiber. `append_uniform` extends it by a fair bit or a forced zero.
`fair_row` uses the double annihilator and translation to pair opposite
answers on any affine fiber. The shear and swap identities orient a
dependent row first when the two rows are dependent modulo $W$.
`Revealed` tracks both spans through fresh, dependent and inactive steps.
The inactive unit is independent by triangularity. Hence
$\dim K=f+b$, $\dim W=f+u$ and $b≤u$.

Write $λ=459/100000$, $δ=111/1250$, $B=2^{3λ}$ and $Z=2^{-(δ-λ)}$.
The `Exposure` recursion allows different future trees for every answer.
At rank two it stops early with probability one half and otherwise
reads a second bit. Its multiplier at unit continuation is
$B/2+B^2(1+Z)/4$. At rank one the nontrivial case gives $B(1+Z)/2$.
The integer checks at power 100000 put $B<1009591/10^6$ and
$Z<943301/10^6$. Both multipliers are strictly below one.
`moment_induction` and `valid_moment` yield (8) for each prefix tree.

High leaves use the cyclic clock. The current prefix can still reach
the cutoff only if $C_i+6(s-i)≥T$. Applying `high_work` at that relaxed
threshold and bounding each surviving charge below by one gives
$N_i≤2^{i-λT+6λ(s-i)}≤2^{s-λT}$ in `traversal`. At most two children
are tried per retained node.

Low leaves branch only on fresh answers. Substitute $y$ and $y+w$ for
the common rows on the two sides. The two inactive products coincide
even before the checks. The induction `omit_checks` uses precisely the
span of earlier tests and inactive units, so the fresh difference
checks imply all remaining checks. `shared_substitution` gives unique
$y=Kz^0$ and consistency for every linear combination. The triangular
substitution lemma recovers the original run. `low_characters` sums
over $y$ **inside** the character expansion. Only $q+f$ equations receive
characters. With $q=f+b$, the charge is
$2^{q+f}=2^{-f}2^{3f+b}$, and Kraft gives the $2^T$ budget.
There is no separate charge or probability factor for $y$.

Take $T=\lceil97300000s/2106926607\rceil$.
`paired_work` bounds the two contributions together by
$3·2^{2106480000s/2106926607}$. The factor three accounts for rounding
and addition. `boost` compares savings with $524287/524288$ exactly
and gives a factor above 111. Depth-first traversal keeps polynomially
many masks and affine systems. The exponents of the dyadic denominators
and the bit lengths of intermediate sums stay polynomial.

## 5. Conditional hierarchy transfer and structural comparison

Use [Williams, Theorems 2.1 and 2.2](https://people.csail.mit.edu/rrw/improved-algs-lbs2.pdf#page=8)
for unary separation and simulation. Use the projected queries of
[Ben-Sasson and Viola, Theorem 1.1](https://eccc.weizmann.ac.il/report/2014/017/download/#page=3).
The named hypotheses in `hierarchy_transfer` are their applications
after routing, simulation and finite exceptions. The proof also takes
the canonical language's membership in the specified class as input.

Follow [Seam 17B §1](../../blueprints/seam_17b_williams_6n_codesign/SEAM_REPORT.md).
Store every occurrence, intermediate overwrite, auxiliary and final
proof on a common word at length $N=m+O(\log m)$. In a transition pin the
at most two determining seed bits, giving at most four pieces with
constant translation. `route_shift` and `route_cost` certify the local
change and the endpoint mismatch charge. `clause_gap` checks all 16
assignments to $u,v,w,z$ and rewrites twice the penalty using singles
and pair XORs. Honest table entries use the remaining suffix of the
route, so address collisions agree. YES has score zero. On NO every
proof fails at least half the seeds, giving score at least $1/2$ via
`routed_clause` and `routed_sound`.

Choose the lexicographically first honest proof by NP prefix extension
on the explicit exponential-size constraints, and zero-fill missing
proofs and unused addresses. This yields the common $E^{NP}$ word.
`accepts` guesses **one** description subject to $\lfloor cN\rfloor$,
reuses it everywhere and accepts below $1/4$. Polynomially many calls
fit the slack from `verifier_clock`. Rational enlargement strictly inside
the interval and the hierarchy contradiction give
$E^{NP}\not\subseteq MC(\lfloor cN\rfloor)$ for every fixed
$0≤c<2106926607 / 2106480000$ under the stated interfaces.

[Braulov et al., Theorem 1.1](https://arxiv.org/abs/2612.22834)
obtain $3N/2-O(\log N)$ in P using directional affine dispersers.
That structural bound covers a larger range for class exclusion.
The contribution here is the exact translated-pair counting algorithm
and its resulting transfer. The single-output reciprocal alone would
leave the pair terms unpaid.

## 6. Verification limits

The correction to §6.1 is essential. After minimizing over unrestricted
auxiliary positions, a nonnegative unary penalty has zero set **empty
or a subcube**. The sign rule pins exactly the nonzero coefficients when
the optimum is zero. If the optimum is positive, no word attains zero.
`constant_one` uses a single primary bit, no auxiliaries and constant
score one. Every subcube contains its pin assignment. `pins_realized`
proves the converse construction. Equality and ternary OR leave every
coordinate free yet exclude assignments. `impossible_mixed` proves the
mixed difference vanishes for arbitrary auxiliary minimization.
`minimum_order` exhibits the order-two minimum and rules out order one
on the slice $w=1$. `one_query` includes impossible seeds by allowing
the two conflicting seeds to coincide.

For (10), condition on the guess and the transcript. Record the whole
count and the distinct-address contribution of Y at every step.
`adaptive_splice` keeps all other tags and auxiliaries from the first
witness. Replacing Y by another diagonal entry in the same class
preserves every consistency equation and thus every adaptive choice.
`record_bound` encodes each entry by the record and its flip set from a
fixed representative. Counting the layers of the Hamming ball gives
$2^M≤2^B(2^N+1)^Q(M+1)^Q\sum_{j=0}^d\binom Mj$.
The argument permits unrestricted splice inputs. The independent
verifier generates affine images of six bits in the full four-bit
address space, including two auxiliary tags. It checks closure, equal
fiber sizes, adaptive branching and both splice directions.

For a fixed list, `simultaneous_balance` avoids annihilators by a union
bound and uses orthogonality on each coset. Point queries preclude a
universal half-answer. `sat_minimum` yields $-\#SAT/2^r$ for weights
$V(x)-1$. After denominators are cleared, `count_pairs` and
`pp_branches` convert bounded nonnegative integer masses to a padded
majority comparison. Polynomial-width indices and polynomial-time
evaluation of those weights are required for the PP interpretation.

## 7. Packing, isolation and the clock comparison

`separate_bill` and `grouped_bill` give $\sum k_j-1$ and
$\sum(k_j-1)+g-b-1$. The selector $U+x(U+V)$ takes one product.
`hitting_set` proves the rational expectation guarantee
$(1-p)n+mp^k$ by summing the Bernoulli weights and adding one head per
miss. Conditional expectations give the algorithm. Testing exactly
three zeros distinguishes every subset of positive triples.
`description_bits` and `description_count` include padding and optional
extra description bits. For the basic encoding `cubic_obstruction`
gives $s≥n\sqrt n/\sqrt6-n-1$ for $n≥2$. This is a predicate
representation bound. A reduction preserving only a count has a
different interface.

The compiler lemmas cover the product truth bit, XOR bill, unique
Tseitin output, the unit-difference lift and half and full adders.
`column_bill` telescopes $2v_{i+1}≤v_i+1$ to give at most $2m+L$
products including the clause bits. `threshold` certifies the single
carry comparison after adding $2^L-h$.

For (12), a critical clause for each variable gives an injection into
the clauses. At density one it is a bijection at each solution.
`flip_subtract` proves the flip sets relative to any base solution are
closed under difference. For a clause whose base true literal is lost,
the replacement from the first solution survives subtraction because
the second solution has exactly one true literal. A minimal nonempty
flip set $D$ is contained in or disjoint from every flip set. Deleting
$D$ therefore costs at most a factor two. It removes at least two
positions of some block because every legal flip is even in every block.
`flip_bound` inducts on the sum of the remaining block half-sizes.
`piece_bound` gives $2^{B\lfloor k/2\rfloor}$ solutions per piece.
Dividing $2^{(k-1)B}$ by that bound gives
$2^{(\lceil k/2\rceil-1)B}$. For attainment use disjoint pairs and an
optional singleton. `pair_clauses` and `disjoint_pairing` certify the
clauses and unique labels. The last label per block is determined by
the other labels, whose cardinality is computed in `parity_labels`.

For (13) the Lean proof uses direct induction on the available clauses.
`isolated` records the critical-clause characterization on the remaining
variables and agreement on fixed variables. In the short case expose
variables in a uniform permutation. Swapping two priorities proves
`last_count`. An assigned critical clause forces its last variable.
`coding` proves the path mass bound by induction on unvisited variables.
Jensen's inequality in `coding_mean` then gives $2^{(1-1/L)n}$.

For a clause with $d>L$ remaining variables, delete it on solutions
where it is critical for none of them. On the other solutions fix its
unique true variable, giving at most $d$ subfamilies, each fixing all
$d$ remaining values. Each subfamily keeps critical witnesses for
every still-unfixed variable. With $a=1-1/L$, `long_discount` proves
$d≤2^{ad}(1+L)2^{1-L}$ by induction starting at $d=L+1$.
This works also for $L=2$. Adding the deletion branch gives the factor
$1+(1+L)2^{1-L}$ per clause. `width_independent` assembles the bound.
For $D=3,L=14$, the exact certificate $8207^{336}<2·8192^{336}$
and `width64` exclude even $2^{3n/64}$ pieces for positive $n$.

Finally `conditional_clock` proves that (14) beats one exactly if
$β<ε$ and $a(1-ε)/(1-β)<c$. This uses $c>0$ and $ε<1$.
A fixed positive exponent at width three is compatible with a positive
infimal exponent. SETH and #SETH need a width-uniform improvement for
the corresponding decision or counting problem. `fixed_gap_example`
shows that every fixed ratio and fixed gap eventually miss even the
growing full-width charge. These comparisons give no universal
fixed-ratio ceiling for MC and make no assumption that ETH or SETH holds.
