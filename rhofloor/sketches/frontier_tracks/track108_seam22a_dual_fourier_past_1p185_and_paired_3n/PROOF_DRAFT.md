# Track 108 · Proof guide for Seam 22A

[BRIEF.md](BRIEF.md) records the actual types in the master conjunction.
[The verification record](TRACK108_LEAN_STATUS.md) gives the checks and
[the frozen report](../../blueprints/seam_22a_dual_fourier_past_1p185_and_paired_3n/SEAM_REPORT.md)
gives the algorithm and complexity arguments. Section numbers here follow the report.

## What the formalization certifies

The theorems concern finite sums, equality of computations, finite ranks,
codes, probability estimates, branching recurrences, and conditional transfers.
In particular, the scope of a bound on work is the operation model in its
hypotheses. The implicit implementation of affine restriction, pivot selection,
polynomial bit complexity and depth-first polynomial space belong to the paper.
There is no formal Turing machine or implementation of a PCP compiler here.
The executable stress tests use tiny explicit tables. They check the intended
instantiations independently of the kernel.

The bit type is `ZMod 2`. The cube, dual maps, additive characters, triangular
uniqueness and degree calculus come from Track 105. We use its polynomial
spaces on arbitrary sets of Boolean rows and its finite binomial-tail bound.
The new definitions live in `RhoFloor.Track108`. The umbrella is a conjunction
of direct references to the public source theorems.

## 1 · Two Fourier passes

**First pass.** In `Walsh`, `coeff` is the signed coefficient F. Its zero
slice has one nonzero value, 2 at the origin. Its one slice is the sign of
the product of the two operand frequencies. The eight-frequency table
`gate_expansion` sums to four times the gate indicator. Multiply the tables,
including every affine constant. Character orthogonality kills exactly the
terms with nonzero `systemRows`. The result `system_walsh` is

    4^s T = 2^v sum_{row = 0} amplitude.

This is the normalization 2^(v−2s) even for negative exponents. An empty
solution space has sum zero. The affine frequency fiber otherwise has
dimension 3s−D by rank-nullity. For a circuit the trace coordinates are
exposed. The joint map sends (x,z) to (z,Rx+Ez). Its kernel is isomorphic
to ker R, proving D=s+r. Triangular uniqueness supplies one trace per input.
A raw output change on one fiber supplies the sign-reversing translation
in `fiber_cancellation`. In the other case the trace is stable on each fiber
and Track 105's `primal_sum` counts the common multiplicity. For a sign sum T
on n bits the number of ones is (2^n−T)/2.

**Quadratic elimination.** `cross_term` holds for arbitrary values of the
remaining forms U,V,W. Removing a cross term thus produces the sign of W+UV
and a factor two. An isolated internal variable gives twice a zero-test on
its coefficient. Linear elimination and this substitution can keep outside
variables symbolic. For a fixed l=0 the remaining two coordinates must vanish.
For l=1 move the sign into the phase. If the zero triple is absent, only l=1
can contribute. These moves decrease k and m weakly and never increase m+f.

**Return transform.** Rank one uses idempotence. For rank two with zero in
the image choose an independent argument c alongside l. The unsigned table
in `Return` is ((2,0),(1,1)). On its support lc=c. The formula `absorb`
handles arbitrary binary linear combinations of l,c for the two operands.
The unnormalized transforms are 2 f₂(v,u) and w₃(u), respectively. Dividing
by the argument-space size leaves one factor of 1/2 per table. The inverse tables in `Transform` give `second_pass` for an
arbitrary family of binary and unary arguments, arbitrary dependence and an
arbitrary common signed weight. The product is expanded before the old sum.

For f retained products write the operand maps as P,Q into f bits each.
The common kernel is contained in the polar radical. Translation on it
changes the phase only by L(u), as shown in `radical_shift`. Its codimension
is at most 2f, so using this possibly smaller subspace suffices. The nonzero
frequencies must satisfy the actual linear equation `frequency_test`.
Restrict Y to that kernel. The kernel of the restriction embeds into ker Y.
Dual rank and rank-nullity then give dimension at most d−t+2f for every
nonempty solution fiber. This argument makes no rank claim about the phase
after a change of representation. With d≤2m the minimum among k, t and
d−t+2f is bounded by min(k,m+f).

**Endgame and budget.** An independent binary table splits into 00 and
first argument one. Dependent arguments force a restriction or yield a
unary table. When five independent forms of one type are present, append
their parity. The four-term expansion in `block` uses integer coefficients

    (j^4+j^2)/2, (j^2−j^4)/2, j^6−j^2, 1−j^4.

The second term carries the sign of choose(h,2), the last two have support
at 0 and 6. The checks cover both ratios j=2,3. The weight on the complement
of the parity bit restores the original five weights after division by j.
Two terms remove four weights and two also fix five independent forms.
If neither type has five independent forms the combined argument rank is
at most eight and 256 ordinary quadratic sums suffice.

`Clock` records the exact brackets at denominator 10^7 and four integer
checks. `Splits` proves the real inequalities. In units of 1/2000 the
rank-two drops are 1521 and 2577. The rank-three drops are 1231 and 3053.
The unary recursion has two copies each of 3544 and 4544. The forbidden-pair
recursion uses 1400 and 2800. `paid_tree` propagates such local bounds to any
finite depth. Polynomial depth also pays for failed calls and unary steps.
The cheaper unary cost is at most (1056k+465m)/2000. Taking a convex combination
at the chosen dimension yields

    P = (766k + 290(m+f) + 465m)/2000.

In particular the dual line is (3053s−766D)/2000. At D=s+r dispatch on the
raw-image cost on ties. The crossing is 2287/2766 < 643/762, with a uniform
positive saving for each c<2766/2287. The family `chain` starts at zero and
uses successive cyclic input coordinates. For s=2766j and r=2287j the first
r raw left coordinates already separate all inputs. There are exactly 2^r
images, singleton fibers and equality of the two prices. This witnesses the
dispatch bottleneck. It gives no lower bound for alternative simplifications.

## 2 · Cyclic products

**Empty case.** For u=0 the joint rank is D=0. Immediately count the
remaining affine space, including all free dimensions. `empty_system` proves
the whole finite domain survives. At D≥3u/2 use the weak bound
.952u ≤ 23u/24. Strictness requires u>0.

A full-rank image consists of all eight triples. The A=0,Z=0 branch and
A=1,Z=B branch each retain two points and lose two dimensions. At lower
rank, zero accepted points fail and one, two or every point give affine
constraints. Three accepted points of a plane exclude one value. Translate
it to 11 using `plane_exclusion`. The test ab=0 has Walsh numerator
(3,1,1,−1). The two costs are .7d from the Fibonacci drops and 2t−d from
the surviving frequencies. Their minimum is at most 14t/17, strictly below
5t/6 when t>0. After j rank-three splits, 2j≤D<3u/2, giving
j+5(u−j)/6≤23u/24. The terminal histories are prefix-free. `binary_prefix`
uses Kraft's inequality with the empty history allowed. `cyclic_tree` sums
the actual unequal terminal charges.

## 3 · The one-raw-operand pair

**Forward scan.** `delta_gate` gives d=βA+αB+αβ. On an active gate,
`active_pin` proves the equivalence in both directions for all 48 assignments
of the four free bits and nonzero difference pair. Pinning d makes the first
product dA for α=1, otherwise dB. On inactivity the same product remains
on both sides. Pinning an operand makes it affine. After the prefix, raw
masks may change but the strictly earlier suffix coefficients survive.

`greedyTrace` starts at (u+t)v and appends (g+x)y. On the restriction with
all previous right inputs one, the difference is v. If a new second value
lay in the claimed affine span, varying the fresh x,y would force the previous
difference constant. `fresh_span` even allows an arbitrary old function.
The first new product at each step is necessary for this greedy compiler
because its fresh xy coefficient is one. The first pair shares one product.
Every subsequent pair costs two, hence 2s−1. This is a local span result.

**Guesses.** For suffix rank r≤s/5 pin b=s−floor(7s/8) gates. Guess r
parities per trace and expand all their equality tests. `triangular_substitution`
derives a unique accepted guess from triangularity and agreement on actual
wire values. `guessed_characters` gives the exact normalization, including
failed guesses. Each substituted product now has raw affine operands.
The charge b+4r is at most .925s+1.

**Reverse scan.** In `Reverse`, l denotes the second coefficient and t the
sum of the two. The tests for (α,t)=(1,1),(1,0) and α=0 are respectively
p=A+l, p=l and p=tA. Their propagated coefficients are pl, p(A+1) and
zero. The zero convention uses the identical raw gate hypothesis. The local
substitution `reverse_step` and the transpose identity yield the exact phase
sum of pB+βv in `reverse_phase`. The two equations are t=c₀+c₁+Eᵀp and
l=c₁+Eᵀv. `reverse_masks` constructs the unique joint solution for p,v by well-founded
reverse induction on a strictly triangular matrix. The test t=p=0 is known before reading the fresh A.

For τ=ceil(s/80) the stopped traversal uses at most m−τ decisions on a
success. A failed attempt uses at most one more before the remaining suffix
cannot supply enough skips. `stopped_leaves` uses truncated natural subtraction
and bounds even the case m<τ. The full traversal therefore costs
O*(1+2^(m−τ)), including failed branches. Prefix completion costs 2^b.

**Two streams.** For fewer than τ skips let w=ceil(s/16). If there are
fewer than w zeros of t, project to r independent coordinates and solve
the remaining affine fiber. `sparse_stream` bounds any such injective
coordinate representation. Otherwise reserve exactly the first w zero
ordinals of t, coding their exceptional zero p bits and storing other bits
freely. `partitionBits` computes this code for every deterministic history
rule. `stream_unique` reconstructs recursively by the same rule. The lengths
are w and m−w and fewer than τ reserved bits are zero. The full filters
are disjoint and exhaustive by `mask_partition`.

For s≥1 and 5r>s, the strict inequalities 16(w−1)<5r and 5(τ−1)<w
include the smallest ceilings. `small_ball` bounds the truncated binomial
sum by weighting with z^j and clearing integer powers. Taking z=5/11 and
1/4 gives exponents .9r and .75w, with both strict integer checks in
`entropy_powers`. The stream savings r/10 and w/4 pay for s/80.
`reverse_clock` includes the prefix in both costs.

## 4 · Arbitrary depth

**Local and global correctness.** For fixed raw input and side-zero trace z,
the second trace is z+d. Difference rows act on d alone. `cell_exact` splits
the two equations into their active affine and inactive product cases.
`pair_sum` then sums a completely arbitrary readout F(z,z+d) over all
feasible z,d. The two triangular uniqueness proofs force z=u and d=v−u.
Thus an affine sign can be split by its two values before applying §2 to
the remaining products. There is no uniqueness requirement on that cyclic
subproblem.

**Mass.** `localMass` is 1 on an active choice, 2 on an inactive forced
zero, and 0 on its invalid alternative. For any set of tested coordinates
remove the greatest i. Translation by the unit vector at i preserves
the earlier factors, and the two local masses sum to two. Induction proves
the sum of products equals 2^s. `prefix_mass` writes it as the requested
sum of 2^u over valid strings, with all untested suffixes still free.
`full_mass` specializes to the full set. The proof uses only the dependence
of activity on earlier bits. It does not require feasible product traces
for every locally valid string.

For D a subset of valid strings, apply Hölder to 2^(47u/48) and 2^(−u/48)
with conjugate exponents 48/47 and 48. This gives `holder_cost` and
`holder_saving`. The positive moment uses validity, while the negative
moment may use all uniform strings. The latter estimate takes a coordinate
bijection including the unused fiber coordinates. For independent affine
rows such a bijection is obtained by basis completion. `pair_law` and
`negative_moment` give probability 1/4 and mean 7/8 for a pair, mean 3/4
for a single additional conditional row.

**Rank cases.** Add row pairs whenever they raise the rank by two. For
g≥s/2048, the inequality 8·7^16<8^16 and `many_pairs` give saving g/256,
at least s/524288. Otherwise h=2g<s/1024. Every remaining pair has one of
its two rows or their sum in the span. Exchange or shear the operands on
both sides. The three nonzero combinations preserve the product and the
inactive event by `shear`. In a class Hd=b the first difference is fixed.

For conditional second-row rank j≥s/512 use the 3/4 estimate and
2·3^4<4^4. `class_mixture` sums with actual class probabilities.
`conditional_pairs` applies the resulting bound once to the union.
Feasible prefixes may die later. At depth i with s−i≥3s/2048, h+i is
at most s−s/2048. Closer to the end, at least j−(s−i)≥s/2048 of the
selected conditional rows occur already. Choose one feasible extension
per visited class and prefix. Distinct keys remain distinct by
`prefix_charge`. Apply `prefix_cauchy` with the prefix mass and negative
moment. `late_prefix` gives 2^s(3/4)^(s/4096) ≤ 2^(s−s/16384).

For j<s/512 let q=h+j. Guess the chosen coordinates on each trace.
The first operand is then raw. When its difference is zero, substitute
also in the second operand. Swap if only the second changes. Otherwise
the two raw products agree. `one_raw_form` checks the cases. Substitution
replaces rows by constants and all unmodified rows retain earlier support.
On the true check values it gives the original equations. These are the
order and agreement hypotheses of `triangular_substitution`. Character
tests modify only final affine readouts. `consistent_class` counts the
guess fiber over a surjective h-bit projection. Over the classes the bill is

    2^h · 2^(2q−h) · 2^(2q) = 2^(4q) ≤ 2^(12s/1024).

Use the largest q among low classes. Guesses must be generated directly
in that fiber. Charging all unrestricted pairs per class would change the
bound. Adding 79s/80 gives (1−1/1280)s. Thus `pair_dispatch` bounds every
case by 524287s/524288. This crosses c=1 and does not reach c=3.

**Depth.** `layer_one` uses finite differences to prove degree two for
a product and degree one for its translated difference. At depth two,
pinning the first layer costs exponent p. For matching readout masks,
one can instead pin at most 2q affine differences of last-layer operands.
With differences a and b fixed, the paired product contributes
$(u+a)(v+b)+uv=av+bu+ab$, of degree at most two. This gives
min(p,2q)≤2s/3 for matching masks. With unmatched readouts such as
$z=(g+j)h$ versus $g$, the second readout supplies no copy of the
top-layer product to cancel its degree-four terms. For example, if g, j
and h are products of disjoint pairs of bits, both gh and jh survive.

At depth three the alternatives are p+2q/3 and 4q. The latter comes from
the upper-layer Walsh expansion with two free operand frequencies on each
side. Reverse trace-coordinate elimination fixes the output frequencies.
The crossing is 12s/13. In `gamma`, index zero represents depth two. The same crossing
gives γ(d)=4/(5−γ(d−1)) with every term strictly below one.

## 5 · Additive estimates and hierarchy

The upper-bidiagonal transform has a zero boundary and its inverse transpose
takes prefix sums. `bidiagonal` retains the boundary term throughout induction.
The two dot products cancel. Each local unnormalized spectrum is ±2, hence
the squared tensor amplitude is 2^(2m). Dividing by the two normalization
factors of 4^m leaves 2^(−2m) on each of the 2^(2m) matched frequencies.
In a block g=xy, h=gx the surviving frequencies are l_h=1, l_g=1+a,
a_g=b, b_g=0. Summing over b gives two for either a. `support_masses`
therefore gives 2^m activity branches of equal weight 2^(−m). An additional
independent product halves the bias. `retain_error` quantifies the loss
of keeping only k entries. With m repeated products even, each of two
parity constraints fixes a final frequency, leaving 2^(2m−2) magnitudes
2^(−m). Their absolute mass is 2^(m−2) while the Boolean phase vanishes.

These obstructions concern retaining positive original terms or charging
by absolute values. For the additive shortcut, the pointwise approximation
guarantee holds under both the true and generator laws. Apply `law_lift`
twice and `additive_lift` once for tolerance ε+2ξ. The low-degree generator
is an outside input to that application. No improvement for arbitrary
deterministic additive estimation is asserted.

**Single guessed word.** At each width tag the proof, intermediate routes
and clause bits in a common word. Move one address coordinate at a time,
using a scratch position for permutations. An honest intermediate tag
applies the remaining operations before looking up the proof. Conditioning
on the old and new coordinate sources uses at most two bits. On each
piece `route_shift` exhibits a constant translation, including a tag change.
A multi-bit tag change is a fixed vector of such changes. Use actual piece
mass. Every comparison evaluates the same description.

For false literal bits a,b,c, `clause_gap` proves the charge
ab−2az−2bz+3z+zc dominates abc and is exact at z=ab. It also gives the
integer expansion of twice the charge in single and XOR evaluations.
`route_cost` telescopes the mismatch bound, and `routed_clause` bounds
the final false clause by the initial charge plus route costs. Honest
routes have zero mismatch. For any filling, on every failing seed at
least one charge is positive. `routed_sound` sums all charges and preserves
the NO gap 1/2. `routed_witness` checks honest, violated and broken-route
examples. The acceptance threshold is strictly below 1/4.

**Conditional separation.** The type of `hierarchy_transfer` makes the
following inputs explicit.

* C N is the description type, with product count and evaluator. MCAt
  is eventual representability with floor(cN) products. ENP denotes the
  set of languages in E with an NP oracle.
* Use the unary hierarchy of Williams and the projected perfectly complete
  PCP of Ben-Sasson–Viola with the parameters of Seam 17B §1. The hierarchy
  hypothesis excludes eventual agreement of the unary target with a fast
  nondeterministic language, allowing finite exceptions. The PCP hypothesis
  is the routed score gap above.
* The single canonical tagged language W belongs to ENP. At padded widths
  N=m+O(log m) obtain its lexicographically first accepting proof by NP
  prefix extension on the explicit seed table. Use zeros on NO and unused
  addresses. Only the language definition uses this oracle.
* The simulation hypothesis places the specified one-description acceptance
  language in the fast class for a rational budget with fixed exponent slack.
  This instantiates the hierarchy simulation and the polynomial overhead of
  the paper algorithms. `unary_gap` gives the elementary reserve calculation
  in natural-log units. Take enough reserve for the binary logarithm and
  ceiling in the unary clock.

For each real c below 524288/524287 choose a rational q strictly between
them. `verifier_clock` gives uniform slack for both counters at q.
If the entire class were eventually contained at c, the same W would have
an allowed description at q on every sufficiently large padded width.
Guess it once. Completeness provides acceptance and soundness rules out
every guessed description on NO. This is eventual agreement in the forbidden
class. The resulting noncontainment is conditional on the named interfaces.
Neither a formal proof of the imported complexity theorems nor exclusion
at 3N is claimed.

## 6 · The modular bit and adaptive directions

A product computes the carry as c+(a+c)(b+c). Replace three bits by
their parity and complemented carry. The weight increases by one modulo
three. `modular_gadget` iterates this n−2 times, leaving two bits and
one final product by `final_pair`. The total is at most n−1 for n≥2.

**Geometry.** Use information coordinates so the offsets on a common
outside slice are easy for a common direction. `greedy_pack` proves the
packing and covering count for symmetric balls. In the paper application
choose λ small enough that H(λ)<ε/2. For more than 2^(εk) offsets the
remaining packing is exponential. Its mutual distance is at least λk.
Four independent draws have expected number of coordinates with the first
two equal and distinct from the last two equal to

    sum_i 2 p_i²(1−p_i)² ≥ (sum_i 2 p_i(1−p_i))²/(2k).

`four_cauchy` clears the denominator. `four_offsets` uses this estimate
with a bound on the contribution from repeated draws. Pairwise separation
makes the numerator quadratic in k, while the collision contribution is
o(k). Choose an odd subset of the good coordinates of linear size D.
The two within-pair differences are sums of at least three fair signs
off this set. `three_eighths` proves the residue bound by convolution,
and `simultaneous_trits` allows both differences to be nonzero at once.

**Algebra.** Two distinct trit tests determine a trit. `root_exists`
constructs a nontrivial cube root in the actual four-element field.
`interpolate_trit` recovers the character using an affine combination
of the two indicators. Across the two pairs the common outside weight
cancels. After a fixed offset the difference is twice the free weight
modulo three. Squaring gives inversion, so `four_test_recovery` constructs
the character in degree at most six times the test degree on the common
agreement set.

For odd D=2a+1, every character column uses at most a coordinates or
is the full character times an inverse column on at most a coordinates.
`character_span` proves V_a+gV_a spans all functions on distinct rows.
`tail_contradiction` uses Track 105's agreement dimension and binomial
block shift. A degree e below sqrt(cD log N)/8 forces strictly more than
2^D/N^c errors when log 16≤c log N≤D.

The finite interface `fourTests` specifies the four restricted tests,
agreement set, trit congruence and numerical window. `easy_cosets` proves
(9) from outside-slice averaging and this local recovery interface. The
passage from the asymptotic easy-coset definition to these data uses the
packing parameters, information coordinates, selection of the odd subset
and fixing the coins in the paper. Take a smaller positive error exponent
to absorb the union bound on four readings. Then e=o(sqrt(D log N)) and
D=Ω(k) supply the window for k≥N^ρ. This identifies the precise geometric
and asymptotic inputs still required when applying the finite theorem.
`direction_count` sums the per-direction masses. For constant total mass
and arbitrary fixed ε>0 this requires 2^(h−o(h)) distinct directions.

**Exact tree.** Query the parity of each pair. On an odd pair stop with
one free bit. On an even pair query the first bit. Labels 0,1,2 give the
exact weight. `leaf_fiber` gives 2^j inputs per key with j odd pairs.
`leaf_distribution` counts the keys by choosing the odd subset and then
the fixed bits on its complement. There are choose(m,j) 2^(m−j) leaves of
dimension j and 3^m leaves in all. For odd input length fix the leftover
bit. Exceptional short leaves are allowed in this construction.

## 7 · Selector and transcript obstructions

Take the explicit affine extractor in Li, Corollary 7.14, as the outside
input for error 1/16. Give the computation on the seed its own gate tags,
using pinned zero and one addresses for input projections. Binary truth
tables can exclude each incorrect triple by a clause. Force two separate
output copies u,v and add (u or not v or not v). An honest word fills all
tags. The ordinary PCP soundness gap is preserved. The canonical filling
remains one language under the whole containment premise.

For an arbitrary proposed filling predict one when the selector chooses u,
zero otherwise. `shared_failure` charges each wrong prediction to an incorrect
copy or false selected literal. An incorrect copy requires a failed
extension constraint, which already charges at least one regardless of
the selector. If both copies are incorrect, the same failed gate may
explain both. The formal bound charges only the indicator of *some*
incorrect copy in this situation. The large-leaf error is at least 7/16
by the extractor guarantee. The strict aggregate bound U<1/4 forces
small-leaf mass greater than 3/7 by `small_leaf_mass`. At most 2^k points
fit on each small leaf for k=O(log r). `padded_leaves` gives the required
2^(N−O(log N)) lower bound after address padding. This is a limit on the
literal-selector syntax for the extended verifier, even when the honest
word is easy. It makes no lower-bound claim about general algebraic proofs.

`query_obstruction` fixes an accepting transcript on the zero table.
Set all unqueried positions to one. The answers on the transcript agree,
so replay accepts. At most half queried positions would give a table of
density at least half, contradicting soundness. This also covers equality
at exactly half. The argument assumes value-query access only.
