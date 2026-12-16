# Track 95 · Proof and interface notes

The [frozen report](../../blueprints/seam_17b_williams_6n_codesign/SEAM_REPORT.md)
supplies the model, cited inputs, and applications. The [brief](BRIEF.md)
fixes all public component types. The paths below refer to the
[Frontier sources](../../../RhoFloor/Frontier). Every component is a
conjunct of **track95_master_capstone**.

A cube is a function from a finite index set to $F=\mathbf F_2$.
A digit or penalty is lifted to integers or reals before weighting.
All averages use the uniform measure unless a weight is displayed.
Multiplicative size counts ordered binary ANDs with free affine wiring.
A helper's output is available to every later operation. Zero products
can pad a description to the permitted length.

## 1. Transporting a common proof

### Addresses and elementary operations

**Route** uses an optional index for the scratch slot and an optional
source for a constant. Each wire stores a source and a bit to add.
A step writes exactly one coordinate. A constant is always available.
If a current wire uses the requested source, the difference of the two
signs gives the bit needed to copy it.

For a prescribed permutation, proceed by induction on the destinations
already fixed. To fix $i$, swap it with the position carrying its required
source. Injectivity keeps that position out of the previously fixed set
unless no change is needed. Copy the first value into scratch, write the
second into the first slot, restore the scratch value at the second slot,
and reset scratch. The same four instructions work for a self-swap.
This proves **permutation_route**.

For a projection, choose one output position per used nonconstant source.
The positions are distinct. Extend this matching to a permutation.
After the permutation, a second sweep over all positions installs their
final values. At a representative the old and new sources agree, so its
value remains available throughout the sweep, even if the sign changes.
A last reset supplies an endpoint copy. This proves the exact padded
length $5r+1$ in **signed_projection_route**.

The support of one write involves at most the old and new source indices.
After pinning them, **conditional_shift** expresses the new address as the
old address plus a fixed vector supported only at that write position.
Enumerating the restrictions has at most four cases. The identity includes
constant and repeated sources. All remaining coefficients in the two
affine maps agree, hence so do their compositions with any linear cut.
**branch_average** weights each fiber by its actual cardinality divided by
the original number of seeds. A route never replaces a highly concentrated
image by a uniform distribution on the intermediate address cube.

**suffix_filling** proves the backward extension step for an arbitrary
target table by precomposing with the write. Iteration works through an
erasure because it only evaluates a suffix in the forward direction.
**route_sound** propagates equality along the original seed path.

### Signed costs

Write $u,v,w$ for the initial false bits of a clause. The gate variable
$z$ is unrestricted on a dishonest guess. The Boolean penalty used by
Tracks 88 and 95 is

$$
 E=uv-2uz-2vz+3z+zw.
$$

**doubled_penalty** gives $E\ge uvw$, equality for $z=uv$, and the
four-single, four-pair expansion using $2ab=a+b-(a\oplus b)$.
The two separate absolute masses are both three by **clause_mass**.
**unary_difference** proves the obstruction with integer costs.
A minimizer at $(0,0,1)$ minimizes the independent auxiliary cost for
every input. With that minimizer fixed the four values in the $w=1$
square have zero mixed difference. The product has mixed difference one.

**Walk** represents an actual list of cube edges. Its four disjoint
address fields hold the identifier, flag, data and vertex tag.
The proof of **cube_walk** resets the differing coordinates one at a
time, giving a path of length at most the number of coordinates.
**tagged_walk** uses this construction to set and erase the identifier
and change tags. Between raising and lowering the flag it changes a data
bit if needed. Different endpoint tags ensure that there is a central
edge even when data agree. Counting all fields gives

$$
 J=2\lceil\log_2(M+1)\rceil+3+\lceil\log_2 V\rceil.
$$

The layout convention assigns distinct nonzero identifiers to the $M$
branch edges and distinct vertex tags to the $V$ vertices. This fits the
two fields by definition of the ceiling logs. For honest copies, use the
source value before the interaction and the target value after it. With
flag down, the base tag and data suffice even at a shared identifier
prefix. With flag up, the private identifier fixes the edge. Changing each
differing tag bit only once separates the successive tags. If the data
change occurs before those flips, its two pinned values distinguish the
repeated tag. On a fixed branch the two data maps differ by a constant,
so no extra seed information is required to determine either value.
This describes the global filling convention used by the compiled PCP
interface. The local Lean lemmas take the copy equalities as inputs.

In **Penalty**, write $D(x)=C(x,0)+C(x,1)$ over $F$. For any real price
$b$ and bits $u,v$, the amount $|b|[u\ne v]$ covers the decrease in
$b[u=1]$ on replacing $u$ by $v$. Apply this once to remove the reference
bits. The difference of the indicators is controlled by the disagreement
between the references. Thus the physical edge cost

$$
 b[\tau+C(s,0)+C(t,0)=1]+|b|[C(s,1)+C(t,1)=1]
$$

dominates $b[\tau+D(s)+D(t)=1]$, with equality at zero references.
Apply the same inequality along the two lists of noninteraction edges.
**walk_domination** bounds the original signed term from above by the
physical path score, even when the interaction price is negative.
**honest_walk** gives zero toll on the copies and exact interaction cost.
**honest_pair** transports the two interaction values back to the original
endpoints by induction on each list of copies.
The interaction itself can have nonzero honest cost. Zero holds after
the clause terms are summed for a satisfying assignment.

**Compiler** applies the path result with prices $-1/2,1,1,-1/2$ to
the four pairs. The three polarities $α,β,γ$ are fixed independently of
the word. The false bits used by **singles** and the product test are
$u=α+D(x_0), v=β+D(x_1), w=γ+D(x_2)$ over $F$. The gate bit is
$D(z)$ with no sign. Thus **pairSigns** is $(α+β,α,β,γ)$ in pair order
$(u,v),(u,z),(v,z),(z,w)$. Only the interaction uses this parity.
All route comparisons, reference checks and walk copies stay unsigned.
This is the convention in the frozen probe, lines 305–319.
**clause_compiled** supplies the
pointwise inequality. If there is any route mismatch, its unit cost
already covers rejection. Otherwise the initial literals are the final
proof answers and some clause is false on every rejecting seed.
**decoder_gap** and **score_gap** give the unit lower bound on such
seeds. All clause penalties and mismatch costs are nonnegative.

**compiledSeed** records the four priced paths per clause and the unit
paths per route transition for a single original seed. Its bad bit equals
**rejection**, the indicator of at least one violated clause evaluated
at the fixed final proof addresses. When every route agrees, the transport
premise equates each initial signed literal with its final value. Substitution
now gives the failing local clause used by **score_gap**. The honest filling
condition requires satisfied clauses, the correct products, exact pair
charges and zero copy charges. **seed_lower** bounds the rejection bit by
the score on *every* seed, including accepted seeds. **seed_zero** derives
zero total charge for the honest filling by summing the four terms of
each clause and cancelling against the singles. **compiled_average** then
lower bounds the uniform average by the PCP rejection probability.

### One influence call per numerical edge

**Influence** averages over the two orientations of an actual bit flip.
Their XORs agree. A pinned neighbor pair can therefore be tested by
substituting the designated input for the changed bit, leaving the other
wires in their common projection. Even an arbitrary fixed shift works
under affine substitution, as **shift_query** shows.
**single_copy** gives $I_t(tf)=\Pr[f=1]$. For a prefix of $p$ products
using inputs alone, each product translated by a fixed shift differs by
an affine function, proved by **share_translation**. Compute those
products once and both suffixes separately, paying
$p+2(s-p)=2s-p$. For unrestricted duplication this allows $6N$.

For $L$ clauses and $K$ logical route transitions the single costs use
$3L$, and pair plus transition mass is $3L+K$. Every path edge pays both
the signed and reference tests. Branch weights are probabilities.
**expected_budget** gives the upper bound

$$ B=3L+2J(3L+K). $$

The constant part of a signed tally includes any complemented numerical
answers. **error_budget** applies the triangle inequality with per-bit
accuracy $1/(8B)$. The estimated score is at most $1/8$ at honest zero
and at least $3/8$ at true score at least $1/2$. **decision_gap** proves
the exact equivalence between the yes assertion and existence of a
guess below $1/4$.

### A finite model for the compiler and the estimator

**finite_nonvacuity** proves the same **compiledInstance** premise used
by **influence_exclusion**. On the two-bit cube let $s=(0,0)$ and
$t=(1,0)$, with the second coordinate reserved for references. Every
seed reads the same proof bit at $t$. The two sign triples are
$(1,m,1)$ and $(0,0,0)$ for mode $m$ in $F$. All local answers and
gate bits use $s$, and one shared comparison $s$ to $t$ suffices for
transport. Each pair uses the interaction $s$ to $t$ and a paid return
$t$ to $s$. The model reuses addresses because it only needs a single
honest table for its satisfiable case.

Write $d=D(s)$, $p=C(s,0)+C(t,0)$ and $q=C(s,1)+C(t,1)$ for the
three XORs, viewed as real bits after addition in $F$. The two clause
scores plus the route comparison expand to

$
  m+(2+m)d+(9-3m)p+13q.
$

Indeed each round trip with coefficient $a$ and sign $τ$ costs
$a[τ+p=1]+|a|(p+2q)$. The unit comparison adds $p+q$.
All three tests are actual designated influences. Project the first
input bit onto the second coordinate for $d$, or onto the first with
the second pinned to zero or one for $p,q$. The coefficient mass is
24 or 22, within $B=34$ for $L=2,K=1,J=2$. Truth tables serve as
descriptions and exact influence satisfies the tolerance on every one.

At $m=0$ the zero table has correct products, zero references and exact
charges. At $m=1$ either value of the proof bit violates one clause,
so every word fails on every seed. In particular **zero_word_rejection**
gives a physical score of one and proves strict positivity of every
consistent bad count for the zero table, even with zero route mismatches.
The model verifies the threshold equivalence in both modes. It witnesses
the finite assumptions only. Growth, time bounds and the hierarchy
simulation are separate hypotheses.

### Complexity interfaces

The predicate **mc** describes a triangular circuit.
Two linear maps give the raw input masks. Each offset is affine and
depends only on earlier products, and the output is affine in products
and inputs. **affine_input** pushes an affine address substitution into
the masks and constants without changing the product count.

**influence_exclusion** keeps
a type of descriptions at each length. Their evaluations may coincide.
A single guessed description $d$ is projected for each query, and the
estimator only sees a single projected description at a time. The
hypothesis on the estimator covers every eligible description. The
designated input overwrites one existing coordinate, so the dummy value
at that position averages out. There are $N$ inputs throughout.

The theorem has the following explicit interfaces.

1. Take the Žák unary hierarchy in Williams, Theorem 2.1, with the fast
   class at time $2^{m-\lceil\log_2 m\rceil}$. The hierarchy language $H$
   lies outside that class.
2. Use the Ben-Sasson–Viola projected PCP with its perfect completeness
   and eventual $1/2$ rejection guarantee. The interface supplies the
   equality between the numerical tally and the average compiled score,
   the mass bound and the per-seed paths described by **compiledSeed**.
   The polarities depend only on length. Final proof addresses may also
   depend on the seed. Neither depends on the guessed word.
   Each path runs on neighboring addresses with a reserved reference
   coordinate. All projections use the same guessed word. The global
   allocation and filling of the polynomial-size tag layout, the routing
   of the PCP answer bits and uniform generation of the tally are part
   of the interface. The two numerical score bounds follow in Lean.
3. The canonical word uses the first proof satisfying all seed constraints,
   with its suffix tables, gate bits, honest walk copies and zero references.
   If no proof works, use zeros. Generate the explicit all-seed constraints
   in $2^{O(m)}$ time and recover the first proof by NP prefix-extension
   queries. Filling the remaining tables also costs $2^{O(m)}$. Choose
   increasing padded lengths $N=m+O(\log m)$. The theorem takes canonical
   membership in $\mathbf E^{\mathbf{NP}}$ and growth of $N$ as inputs.
4. Supply the deterministic inverse-polynomial estimator and the
   nondeterministic simulation cost. Polynomial overhead and logarithmic
   padding consume only $O(\log m)$ exponent bits from a saving of
   $\omega(\log N)$. Write $w=\lceil\log_2 N\rceil$. For a fixed
   $d$ assume $m\le N\le m+dw$ and bill at most
   $2^{dw}2^{N-\mathrm{save}(N)}$. The saving eventually dominates
   $cw$ for every constant $c$ and can be capped at $N$.
   **estimator_clock** uses $c=2d+1$ and **padding_clock** to prove
   the hierarchy bound. The machine hypothesis supplies the realization,
   including parsing the guess, substitutions, aggregation and finite
   exceptions.

If all eligible words eventually have $3N$ products, the canonical one
does as well. On yes lengths choose a describing circuit. On no lengths
even a wrong guess still defines a common word. Apply **decision_gap**
and the machine hypothesis. This puts $H$ in the forbidden fast class.
The conclusion is failure of eventual containment in $\mathrm{MC}(3N)$,
conditional on these inputs. The NP oracle only enters the definition
of the canonical word.

## 2. Binary inner products and slices

**arbitrary_phase** concatenates $(F(a),a)$ and $(b,G(b))$.
No restriction is placed on the supports of the two tables. Move the
local signs into $\alpha,\beta$. On each pair of binary vectors expand

$$
 (-1)^{u\cdot v}=\prod_\ell(1-2u_\ell v_\ell)
 =\sum_S(-2)^{|S|}\prod_{\ell\in S}u_\ell\prod_{\ell\in S}v_\ell.
$$

**bucket_exact** interchanges the finite sums. **bucket_mod** removes
only multiples of $2^{2b+2}$. Each side of a bucket has at most $2^b$
elements and every weight is bounded by one in absolute value. Hence
**bucket_bound** puts the answer in $[-2^{2b},2^{2b}]$. The difference
from any congruent integer of absolute value less than $2^{2b+1}$ has
absolute value strictly less than the modulus. **centered_unique** proves
equality. The half-modulus tie cannot occur. The calculation works with
integer moments before any modular reduction.

**binomial_bill** counts monomials exactly. For $D$ coordinates
and mask sizes at most $p$, weight each subset by $128^{D-|S|}$ in the
expansion of $129^D$. This gives

$$
 D'128^D\le128^p129^D.
$$

Lean verifies $129^{256}\le 8\cdot128^{256}$ by integer arithmetic.
If $b=\lfloor k/128\rfloor$, $p=2b+1$ and $D\le256(b+e)$, the logarithm
of the moment count is at most $17b+7+3e$. A constant $e$ covers
$D\le2k+O(1)$. Since $17/128<0.134$, this fits the $0.172(k-b)$ thin
dimension for large $k$. Squaring the outer dimension gives exponent
$127/128=0.9921875$ per live bit, up to bounded rounding. The unequal
variant codes a subset by repeatedly removing an element or using
a blank. With $q=\lceil\log_2(D+2)\rceil$ and $b=\lfloor k/(64q)\rfloor$
the count is at most $(D+1)^{2b+2}\le2^{k/32+2q}$. Chunking a longer
side multiplies the final work by $2^{n-2k}$.

The time inference uses the rectangular multiplication theorem cited
in Stage 1, with outer dimension $M=2^{k-b}$ and inner dimension at
most $M^{0.172}$. The arithmetic above is over integers. A field algorithm
can use small odd primes and reconstruction with a product exceeding
twice the absolute intermediate bound. The multiplication implementation,
sieve, reconstruction cost and bit-operation asymptotics are outside the
finite Lean estimate.

### A shared basis

**sharedBasis** requires one invertible affine reindexing into $(c,a,b)$
and independent width-$R$ bit factors on each slice. With $w=\lceil\log_2
N\rceil$, the caps are $w^3\le k$, $2k\le N$, $qw\lceil\log_2 w\rceil
\le k$ for $q=\lceil\log_2(2R+2)\rceil$, and $|E|R\le2^{N-w^2}$.
**rank_cap** bounds the bucket saving uniformly from below by
$\lfloor w\lceil\log_2 w\rceil/64\rfloor$.

Under the linear part $T$, translating by $\delta$ adds $T\delta$ to
the reindexed coordinates. **common_shift** concatenates the original
and shifted factors into a single width-$2R$ dot product for XOR.
The image of a uniform affine substitution is uniform on its image
flat because its fibers are cosets of the same kernel.

**flat_character** gives the orthogonality expansion of an equality of
$d$-bit keys. The $2^d$ character terms separate by the three coordinates.
Alternatively **key_rectangles** groups equal keys on both sides.
Each nonempty fiber is equivalent to a kernel, so its size is $2^\ell$
with $\ell\ge k-d$. **tile** factors the longer side as a product of the
shorter side and a chunk index. At $d\le k/2$, **rectangle_slack**
checks both the thin dimension and preparation costs once $64q\le k$.
For $d>k/2$ enumerate the flat in $O^*(2^{N-d}R)$ operations.

**sparse_correction** uses a set union to avoid repeats. On
$A\cap(E\cup(E+\delta))$ subtract twice the old sign precisely where
the two flip indicators differ. The bound on $|E|R$ pays for accessing
both endpoints. The reading and sorting cost is $O^*(2^{N-k}R)$, the
tiling work $O^*(2^{N-2b})$, and the correction $O^*(2^{N-w^2})$.
They fit the entry clock under the stated rank caps and the supplied
access and multiplication assumptions.

**word_transfer** abstracts over the representation. **williams_transfer**
with the slice flag set uses this exact predicate. Subject to its numerical,
PCP and machine inputs, the canonical-word argument excludes eventual
coverage by these representations. An implication for arbitrary $3N$
circuits through this route would additionally require a coverage theorem.

## 3. The direct phase threshold

### Positive side

Stack the two raw mask maps into a linear map with $2s$ output bits.
Rank-nullity bounds its kernel dimension below by $n-2s$. By induction
on the product order, translating by a kernel element changes neither
raw mask nor either earlier-product offset, so every product is fixed.
Only the affine output mask contributes a difference. **below_half**
selects a subspace of dimension $\min(n-2s,\lfloor n/2\rfloor)$ by
restricting a basis, and supplies a complement of dimension at least
$\lfloor n/2\rfloor$. In these coordinates the function is the sum of
one term on each side, so both mixed tables may be zero. Both dimensions
grow linearly for every fixed ratio strictly below one half.

### Characterizing the direct form

For a Boolean map $g$ write $D_u g(x)=g(x+u)+g(x)$.
**fourth_criterion** is an equivalence for arbitrary rectangular cubes.
For the forward implication, divide the expression into terms affine in
the first and second variable respectively. Two differences in the
corresponding variable kill each part. Differences in the two blocks
commute by expansion.

For the converse, interpolate the dependence on $a$ at zero and the unit
vectors, for each $b$. Every second $b$-difference is affine in $a$
because all of its second $a$-differences vanish. Interpolation therefore
reproduces those second differences exactly. Subtract the interpolant.
The residual has zero second $b$-differences and is affine in $b$.
Its constant and slope functions give the other two terms. This proves
the characterization without an assumption on table sparsity.

### The heap and its coordinates

For $s=\lfloor n/2\rfloor$ the live heap vertices are $2,\ldots,2s+1$.
**unheap** sends a proposed vector $Y$ to the inputs obtained by adding
the product of its children at each internal index. Outside the active
range, child values are zero. A spare input is unchanged. If two vectors
differ, take the greatest differing index. Its children agree and its
own input differs, proving injectivity. Finiteness yields an equivalence
whose inverse is **heap**. The root function is $Y_2Y_3$. Under uniform
inputs both bits are independent fair bits, giving **heap_quarter**.

**heap_circuit** schedules vertices $s,s-1,\ldots,1$. A child contributes
its raw bit and its previously computed product if internal, or zero
offset if a leaf. **earlier** proves the required order. The product at
the last slot is exactly the root function. Thus the witness uses $s$
products. Any invertible linear change preserves the family of affine
splits and the input distribution. The optional dense change from the
report acts on $2s$ active bits by adding their parity to every bit.
It is its own inverse since the active dimension is even.

### Pivot selection

Use the largest nonzero index of a vector as pivot. **pivot_count**
restricts a direction space to the set of all its possible pivots.
Restriction is injective because the sum of any two distinct vectors
has a pivot where they differ. Thus at least the dimension many indices
are available. Remove the possible spare coordinate, losing at most one.

Let $H=\lfloor\log_2(2s+1)\rfloor$. **pivot_selection** chooses pivots
for any $q$ requested directions, even if the spaces coincide. It assumes
each dimension is at least $q(H+3)+1$. At each stage take the greatest
remaining candidate over all remaining lists. Discard its ancestors,
itself and its sibling from the other lists. Ancestors are obtained by
integer division by powers of two. Even the loose count of forbidden
indices is at most $H+3$. No strict descendant can be in the remaining
lists because it would be larger. Induction supplies one pivot per list,
pairwise incomparable and with distinct parents. For $q=4$ this
deterministic argument fits the dimension condition of the report.

### Boundary computation

Call $S$ the selected pivots and $B$ the boundary vertices in a subtree.
For any fixed exterior assignment, sum over all subsets of $B$, toggling
the corresponding $Y$ coordinates. This unnormalized sum in $F$ extracts
the full squarefree coefficient in the boundary variables. Every proper
submonomial occurs an even number of times.

For a simultaneous translation $v$, **moved** is the translated node
value $T_i$ away from the root. At the root it is the translated value
plus the original value. This convention removes the original root
product in the recurrence. With $l=2i,r=2i+1$,

$$ T_i=Y_i+v_i+Y_lY_r+T_lT_r, $$

where the local terms at the root vanish. Equivalently, the difference
at an internal nonroot node is
$v_i+Y_l\Delta_r+Y_r\Delta_l+\Delta_l\Delta_r$.
**subtree_local** proves that data outside the subtree do not affect
its translated value. **boundary_flip** shows that toggling a frontier
vertex adds one to its translated value. **top_product** proves the
factorization of sums on disjoint boundary sets by a bijection of
subsets. **boundary_step** applies that identity to both products.

**boundary_expansion** proceeds by the remaining height. In an empty
child subtree use its root as a boundary vertex. The sum of either its
original or its translated value is one. A selected root has an empty
boundary and contributes its translated value. If a root is a strict
ancestor, its two child boundaries cannot both be empty, since that
would select siblings. Its own constant disappears under the sum.
If both branches contain selected descendants below their roots, the
original product disappears too. A selected child facing an empty child
contributes $T_j+Y_j=\Delta_j$. A selected child facing a strict ancestor
contributes $T_j$. Together these cases give the coefficient

$$
 \prod_{j\in S}(T_j+c_j),\qquad c_j\in\{0,Y_j\}.
$$

The proof chooses the offset for each exterior assignment before
quantifying over the translation. In the report's notation this is
$\prod_{j\in S}(\Delta_j+\epsilon_jY_j)$, with $\epsilon_j=1$ in the
strict-ancestor case. The theorem also bounds $|B|$ by $|S|H$ for a
nonempty set. A single empty child adds at most one to the inductive
bill, and a pair of nonempty children divides the selected vertices
disjointly.

### Why the full coefficient is one

Let $v(t)=\sum_i t_i v_i$ for the chosen pivot vectors.
**factor_permutation** compares two different strings $t,u$. Take the
largest pivot on which their coefficients differ. Every vector with a
larger pivot has the same coefficient, and vectors with smaller pivots
vanish at this pivot and below it. The vector belonging to the pivot
itself vanishes on strict descendants. By subtree locality the two
translated child values agree, while the local translation differs.
The corresponding factor therefore differs, independently of its fixed
offset. The $q$ factors define an injective endomap of a finite cube
and thus permute all $2^q$ strings.

The product over all factors is one at exactly one string. Summing over
$t$ gives one. The untranslated root occurs $2^q$ times and cancels for
$q>0$. Interchanging the two finite sums proves **full_coefficient** for
every exterior setting.

**support_bound** counts each boundary toggle by a permutation of the
cube. At least one toggle has a nonzero mixed difference for every base
point. Hence its support fraction is at least $2^{-|B|}\ge2^{-qH}$.
**difference_cost** uses a union bound over the $2^q$ translated copies
of the disagreement set. Any comparison function killed by this
difference is at distance at least $2^{-qH}/2^q$.

With four directions take two in the kernel of each coordinate map.
**direct_distance** includes arbitrary affine offsets. In an invertible
split each kernel has dimension equal to the opposite side's dimension.
Both exceed the finite cutoff eventually on every family of useful
splits, where both dimensions are $\omega(\log n)$. With three
directions in a single space, **quadratic_distance** uses quadratic
degree on every coset. The two inequalities in Lean are exact natural
number inequalities with denominators cleared. They obstruct the direct
form and piecewise quadratic ansatz. The heap's count itself is easy.

### Dense masks and leaves

For one $p$-space, at most $2\cdot2^p2^n$ of the $2^{2n}$ ordered mask
pairs have a component in the space. **fixed_cover** counts lists
satisfying this condition on a specified subset of indices. **all_cuts**
unions over subsets of size $p+t$ and uses the Track 88 direction count.
For $p+k=n$, dividing by the total list count gives

$$
 4\cdot2^{pk}\binom h{p+t}2^{(1-k)(p+t)}
 \le 4\cdot2^{h+p-(k-1)t}.
$$

**raw_cover** supplies the exponent arithmetic. Apply the same bound
to the complementary side. **mixed_count** subtracts the two cover
sizes. Conversely up to $p$ chosen left masks span at most $p$
dimensions and can all be made one-sided by extending a basis.
For independent masks on distinct gates one can distribute the chosen
basis vectors between the two sides. At $h\ge n$ successive exposure
of $n-\lceil\log_2^2 n\rceil$ independent uniform left masks has failure
probability bounded by a geometric sum of the preceding span fractions.
These observations explain the leading term in the table.

**random_leaves** imports Track 88's full transcript union bound and leaf
floor, retaining the condition that offsets only use earlier draws. The
bound is $4\cdot2^{(n-d)(d+1)}((3\cdot2^d-2)/4^d)^h$.
The following leading terms use $k\to\infty$. The leaf column concerns
explicit transcript-linearizing affine leaves.

| Ratio | Raw both-mixed to leading order | Forbidden flat dimension | Leaf floor |
|---:|---:|---:|---:|
| 1 | $0$ | $\lceil2\sqrt n\rceil$ | $2^{n-d+1}$ |
| 1.5 | $n/2$ | 7 | $2^{n-6}$ |
| 2 | $n$ | 5 | $2^{n-4}$ |
| 3 | $2n$ | 3 | $2^{n-2}$ |
| 6 | $5n$ | 2 | $2^{n-1}$ |

**square_root_row** clears the first row's denominators using $d^2\ge4n$.
**leaf_certificate** checks the next three exponential bases using
$3/2^d$ in place of the exact probability, squaring for the half-integer
ratio. The final row uses $5/8$ exactly and $2^3(5/8)^6<1$.
Rounding or a constant change in helper count affects only constant
factors in those four fixed-dimensional rows.

## 4. Additive SAT and vector schedules

### Capacity and cover

**clause_capacity** and **three_capacity** count $m(k-1)$ clause gates
and $m-1$ further conjunction gates. Sharing $p$ first pairs in width
three gives $p+2m-1$. Parity costs $2m$ under separate chains.
For consistent XOR equations, elimination leaves $r\le N$ independent
affine satisfaction bits. Conjoin in $r-1$ products with the natural
truncation at zero. **xor_capacity** proves the lower bound in independent
coordinates using the Track 88 degree theorem and odd truth-table sum.
An inconsistent system is the zero function.

For selected three-variable clauses, draw an initial hitting set by
leaving each variable out independently with probability $p$.
**marginal** proves the product probability for each specified absent
set. **alteration_mean** sums individual indicators to get
$(1-p)N+tp^3$. **hitting_set** adds one variable from each missed
triple and uses the union bound for the size. **potential_start** and
**condition_step** also supply deterministic conditional expectation.
The polynomial potential is multilinear in the remaining omission
probabilities, so the smaller of its evaluations at zero and one
never exceeds the current value. Repeating this for all $N$ coordinates
uses a polynomial number of evaluations.

Give each triple a head in the cover $H$ and form the product $q_j$
of its other two false bits. Grouping by head gives

$$
 \sum_{i\in H}x_i\sum_{j:\,h_j=i}q_j+\sum_j c_jq_j.
$$

**grouped_parity** checks this identity for arbitrary head signs.
The $q_j$ use at most $t$ gates and the outer sum at most $|H|$ more.
Tautologies can be removed. Widths below three cost at most one gate
each. At $p=3/8$ and retained fraction $0.52$, **density_certificate**
and **compiler_bill** give

$$
 0.52\cdot4.26(1+(3/8)^3)+5/8=2.9570171875<3.
$$

For $D\ge2/3$ put $r=\sqrt{3D/2}$. **limiting_curve** verifies that
the limiting bill at $p=1/r$ equals $D/2+1-2/(3r)$. Its excess at any
other nonnegative $p$ is $(pr-1)^2(pr+2)/(3r)$.

### Powering and heavy masks

Expand the $2j$-th power of the sum of mask signs as a sum over index
words. A word giving the zero linear functional has a partner for its
first index, as seen by testing the corresponding unit vector.
**pairing_count** encodes the word by that index, a choice of partner
and a shorter even word. Induction gives at most $(2j-1)!!m^j$ such
words. For every remaining word a nonzero linear test has mean of
absolute value at most $\epsilon$. **mask_moment** adds these
contributions. On a heavy mask the magnitude of the sign sum exceeds
$2\lambda m$, yielding **heavy_tail**,

$$
 \Pr[|a|>(1/2+\lambda)m]\le
 \frac{(2j-1)!!m^j+\epsilon m^{2j}}{(2\lambda m)^{2j}}.
$$

**powering_tail** specializes Track 74's powering construction.
**additive_embedding** bounds total error by estimator error plus heavy
fraction plus bias. A discarded mask contributes zero and the original
denominator is retained. For linear density choose constant $j$ above
the required error exponent and sufficiently small inverse-polynomial
bias. A polynomial list suffices at fixed accuracy exponent. If the
clause count is sublinear, either mask costs already fit or the heavy
case is in the linear regime. An additive acceptance estimate need not
distinguish zero from a single satisfying assignment.

### Nonlinear coordinates

**represented** writes the vector output as an affine function plus a
linear combination of $s$ arbitrary product wires. Polarization cancels
the affine part, so the span of all polarization values lies in a space
of dimension at most $s$. This is the output-space form of the lower
bound modulo affine functions. **pair_minimum** tests a pair of input
unit vectors for each distinct unordered nonlinear pair. After ordering
the endpoints, exactly one chosen output survives. Hence the span
contains the coordinate basis. Repeated outputs may be dropped before
applying the argument. **goldreich** applies this to $P_5$.
**lowmc_minimum** orders the three nonlinear pairs in a free three-bit
box as $(0,1),(0,2),(1,2)$, with an affine term allowed on each output.
The matching upper bound uses one product per distinct pair.

**picnic_bills** checks the following complete integer schedule records.
The last two columns count full layers without comparison.

| $N$ | Boxes | Rounds | $3mr$ | $3mr+N-1$ | At $3N$ | At $6N$ |
|---:|---:|---:|---:|---:|---:|---:|
|128|10|20|600|727|12|25|
|192|10|30|900|1091|19|38|
|256|10|38|1140|1395|25|51|
|129|43|4|516|644|3|6|
|192|64|4|768|959|3|6|
|255|85|4|1020|1274|3|6|

Parameter provenance and the AES, SIMON, SPECK, ChaCha, Keccak and
binary MiMC schedule conventions are those of Stage 1 §5.
**primitive_bills** checks the accompanying multiplications. Pooling
$6N$ gates allows a different organization from XOR of two projected
copies. The schedule comparison supplies no lower bound across rounds.

**carry_bit** checks the bit identity and carry recurrence
$c'=c+(a+c)(b+c)$. The products for each lower position are shared
across all higher sum bits. **ripple_chain** and **ripple_eval** give a
chain for the highest bit. To see optimality at width $w+1$, restrict
the first word to $w$ independent low bits with high bit zero and the
second to a fresh low bit. For $w>0$ the high sum bit is one exactly
on the all-ones restriction. Its degree is at least $w+1$ by the
parity argument. **addition_optimal** gives exactly $w$ gates in this
indexing, including zero gates at width one.

Finally, for odd $N>1$ the unit group of a field of size $2^N$ has
order coprime to three. **odd_cube** extends surjectivity of cubing on
units to the full field. Pick $t\ne0,1$. The polarization at $(u,tu)$
is $u^3(t+t^2)$, which takes every field value. **mimc_minimum** now
gives at least $N$ product wires. The gap to the all-pairs realization
and hardness of general influence remain open.
