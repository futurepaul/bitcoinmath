# Track 104 · Proof draft and formal interfaces

This note follows [Seam 21C](../../blueprints/seam_21c_np_trivalent_escape_and_avoidable_selector/SEAM_REPORT.md).
The two changes in interpretation are recorded under “Two error budgets” and “The score contract”.
The [signature record](BRIEF.md) is the precise formal statement. All declaration names below
are in `RhoFloor.Track104`. Each named theorem is a conjunct of the same audited result.

We count binary truth-table gates for charged size. Multiplicative complexity (MC) charges
binary products over $\mathbb F_2$ and permits affine wiring for free. A decoded cover has a
surjective linear decoder $\pi$ and must hit **every** key whose decoding belongs to the
specified easy class. Hitting just one encoding of each easy function would lose the
linear-measurement implication below. Positive stretch compares the number of raw key bits
with the number of seed bits, even when the decoded table is shorter.

## 1. Isolation and fixed alternation

### Exact counts and simultaneous advice

Write $s=|S|$, $q=2^k$ and $N$ for the size of the family of all binary affine hashes from
$m$ to $k$ bits. For distinct $x,y$, one differing coordinate and the offset suffice to
prescribe the two images arbitrarily. The evaluation map on the parameters is additive,
so all its fibers have the same cardinality. This is the content of `uniform_fiber` and
`affine_pair`. Thus a single point lands at zero on $N/q$ maps and a pair does so on
$N/q^2$ maps.

If $a$ points land at zero, then $a\le [a=1]+a(a-1)$. Summing the ordered collision
term gives `singleton_bound` in the exact integer form
\[
 sqN\le q^2\#\{h:|S\cap h^{-1}(0)|=1\}+s(s-1)N.
\]
For nonempty $S$, width $1+\lceil\log_2 s\rceil$ lies in $[1,m+1]$ and gives
$2s\le q\le4s$. The fraction of singletons is at least
$(s/q)(1-(s-1)/q)\ge1/8$ by `eighth`. The empty set needs no isolation.

At each width `common_list` counts the tuples missing a given input and bounds the
union over the exterior space. The good event is required only at applicable widths.
For $t=8(n+1)$, `miss_bound` proves $2^n7^t<8^t$. Consequently `simultaneous`
chooses **one family before quantifying over the input**, including all witness sets
indexed by that exterior space. The full list contains $(m+1)t$ tests. This existential
advice argument gives no search time for the list.

### From counts to signed ternary contractions

For each test let $c_j$ count accepting witnesses in its zero bucket. In any commutative
ring the identity proved by `ring_support` is
\[
 [\exists w\,V(x,w)]=1-\prod_j(1-c_j(x)).
\]
On NO all counts are zero. On YES one count equals one as an integer, so its factor
kills the entire product, regardless of every other entry. `large_counts` exhibits
an arbitrary extra $d+2$ over $\mathbb C$ and $\mathbb F_2$, including the loss
of the residue of two. `ring_reduction` transports a finite integer contraction by the
canonical map to any commutative ring. No division, uniqueness oracle or sign test occurs.

`Net` is the least closure expressed by quantification over all calculi satisfying `Rules`.
A signed ternary table on available bit ports costs one. Multiplication adds costs and
uses independent bound variables. Summing a block of $m$ fresh bits adds $m+1$.
We may increase an upper bound. `rules_net` proves the closure itself satisfies the
rules. `rewire` only substitutes available ports. In particular `inputs` permits zero
and the individual input bits. Arbitrary expensive predicates cannot be smuggled in there.

* A gate contributes a ternary indicator of its output equation. The unique satisfying
  result becomes a fresh port of the continuation. Repeated reads therefore share that
  result. `gate_step` and `unroll` charge $1+3s$ for $s$ binary gates including
  the final acceptance test.
* To control $T(a,b,c)$ by $r$, use two independent bits $z_i=[c=i]r$ for $i=0,1$.
  For each slice use one ternary pin and one table on $a,b,z_i$ returning one when
  inactive and $T(a,b,i)$ when active. The private summation and the two factors
  cost four per slice. `controlled_table` proves the product has the required value.
* `control` inducts through the rules. Inside a sum, force **all** its private bits to
  zero when off. There is then exactly one contribution, including for a disabled
  witness block. Exterior legs stay free. Multiplication preserves this invariant.
  The cost is at most $8s$. Summing a signed control gives $1-f$ at cost $8s+3$
  in `complement_net`. `alternating_example` checks the negative value for $f=2$.
* For fan-out, identify repeated incidences by equality. With $D\ge2$ endpoints,
  a trivalent tree has $D-2$ internal equality nodes and $2D-3$ edges including
  endpoint connections. Propagating a fixed bit along the tree forces every copy.
  `copy_tree` proves the equality fold and incidence count. Unary ends use a unit
  tensor and an unused summed bit can connect two unit tensors, retaining both choices.
  `volume` bounds the sum of these costs by $13s+6n$ given at most $3s+n$ incidences
  and $s+n$ variables. These follow by counting three ports per table, charged bound
  bits and $n$ open legs. This is an incidence ledger for the factor calculus. An
  explicit graph data structure and a compiler from machine code are outside the model.

### Alternation and its cost

`hash_test` charges $k(3m+1)+1$ for the affine parity tests. Each count uses one
copy of the matrix, its hash and a witness sum. `existential_net` forms the signed
product using those blocks. For matrix bound $S$ the displayed upper budget is
\[
 B(n,m,S)=8\Big((m+1)8(n+1)
   \big(8(S+(m+1)(3m+1)+1+(m+1))+3\big)+1\Big)+3.
\]
`np_network` uses $S=1+3s$. The signs and contraction equality hold over the integers
before specialization.

`level` starts with a signed bit-valued matrix of cost at most $b$. Each new block
has width at most $b$. Its Boolean flag chooses existential or universal, and flips
on descent. `universal_semantics` justifies complementing before and after an
existential. The recursive call covers the whole longer domain of size at most
$2^{n+b}$. In particular the inner advice is already fixed for **all** assignments of
the next outer witness. `hierarchy` and `ph_network` give
\[
 P_0(b,n)=b,\qquad P_{i+1}(b,n)=8B(n,b,8P_i(b,n+b)+3)+3.
\]
`cost_polynomial` constructs a polynomial in $n$ evaluating to this recurrence for
each fixed $i$ and polynomial $b=b(n)$. A polynomial verifier circuit enters through
`unroll`. These are the circuit-matrix presentations of NP and both fixed PH
prefixes. The usual polynomial-time machine to circuit conversion is upstream.
The bound does not expand a block into $2^m$ copies. `alternating_matrix` realizes
a two-block equality matrix, and `alternating_example` distinguishes the two orders
of the quantifiers.

### Scope of the obstructions

`scalar_degree` counts roots of $P-1$ on $1,\ldots,2^k$ in characteristic zero.
`missing_variable` pairs subsets by toggling an ignored cell. The alternating sum
then vanishes, whereas it is nonzero for OR, proving `or_degree` even for signed
sums of terms that each ignore a cell. `mask_lower` removes an isolated point
and its spent mask recursively. Isolating **every** nonempty subset needs at least
as many masks as cells. The simultaneous construction handles only the prescribed
witness sets.

With columns complemented, support is $[S\not\subseteq T]$. Subtracting two
columns at a minimal nonzero coefficient proves independence of the $2^k-1$
nonempty rows, with empty row zero (`support_rank_exact`). The count matrix
factors through the $k$ singleton coordinates and contains their identity minor
(`count_factor`). On this minor each Boolean rectangle covers at most one diagonal
entry. The same argument applies to finite support in the tropical model.
`rectangle_bound` gives that lower bound and `semiring_split` compares existence,
a zero-cost minimum using costs zero and one, and ordinary sums. `entropy_ceiling`
is the numerical consequence of the supplied port inequality $r\le dtn$ for $d>0$.
It does not prove the upstream entropy bound.

## 2. Necessary locality, degree and product count

### Three measurements and forest forcing

`decoded_forms` splits a surjective linear decoder and chooses an independent
subfamily of its measured basis images. A measurement of rank at most $r$ can be
matched with at most $r$ nonzero decoded coordinates, preserving the desired kernel
part. `decoded_triples` specializes to three. `Prescribes` asks for the measurement
of every ambient target under every map into three bits. Restricting the codomain
to the image in `independent_forms` shows that independent tests of ranks at most
three suffice. Weight-three tables are depth-bounded DNFs of at most three
address indicators. Thus a decoded cover containing those circuits meets the test.

`local_dichotomy` checks the sixteen two-input truth tables. Affine rows become
grounded edges $x_a-x_b$ plus a constant, with a ground of value zero. Other rows
have a rare output equivalent to one prescribed pair of endpoint values.
`optimal_locality` takes these normalized blocks, allowing redundant coordinates
and arbitrary affine bias. Removing the bias translates the test target.

`linear_onto` first forces surjectivity of the affine block $F$. A link between
vertices means their difference is a linear measurement of $F$. Links compose,
reverse and include every affine edge. This implements the path argument directly
in the row span. If two rare requirements are linked, testing them jointly with
that linear measurement forces the latter to be constant on the whole affine
codomain. It vanishes, so the vertices coincide and the required signs agree.
The ground cannot carry a rare requirement (`agreement`).

For an unwanted rare row, at least one endpoint is untouched by the desired rare
rows. Otherwise testing that row and the two rows forcing its endpoints gives a
contradiction (`private_leaf`). Start from any solution of the affine equations.
Shift each linked component to satisfy its unique required endpoint, flipping
the value at an endpoint that should remain unused. Untouched components can
stay fixed. This preserves all differences and realizes every nonlinear output
(`forest_forcing`). Surjectivity rules out positive stretch by cardinality.

The map $(a,b,c,d,e)\mapsto(a+b,b+c,ad,ce)$ illustrates why ordinary coordinate
triples are insufficient. `coordinate_triples` supplies a preimage for every
three-coordinate specification. The independent test $(x+y,z,w)$ misses $111$,
since $ad=ce=1$ forces $a=c=1$ (`linear_triple`).

### Finite differences and MC

`Degree` uses iterated additive differences. Degree at most one makes $G-G(0)$
linear. Weight-one decoded coverage already forces this linear part onto by the
dual test, giving `optimal_degree`. The stronger `ball_test` says a degree-$k$
function vanishing on a full decoded radius-$k$ preimage vanishes everywhere.
Apply unit differences along a right inverse and induct, retaining all kernel
translations. `positive_stretch_model` realizes radius one by a quadratic
two-to-three bit map with image exactly the zero and three unit vectors.

For $p$ products, record the direct linear seed contributions to the two operands
of each product by $R$ into $2p$ bits. Topological substitution puts the generator
in the form $Ax+g(Rx)$ used by `mc_lower`. Let $h$ be the rank of $R$. Quotient
by $A(\ker R)$ and project onto $h+1$ bits, possible by positive stretch.
The projected output depends only on $Rx$, hence takes at most $2^h$ values.
`half_ball` proves strictly more than $2^h$ square-free monomials of degree at most
$p+1$ on $h+1$ variables, by complementation with overlap. The evaluation map has a
collision. Subtract the two coefficient vectors. `triangular` evaluates at a
minimal nonzero support to prove nontriviality, and `annihilator` pulls the
result back along the surjection. If $p<k$, `ball_test` contradicts this nonzero
function. Thus $p\ge k$. The elementary conversion of an MC program to the
displayed presentation is the interpretation of the input maps.

## 3. A decoded three-local cover

### Evaluation spaces and sizes

For tower index $j$ set $R=128\cdot16^j=32\rho$, $T=256R=2^m$ and $m=4j+15$.
Rows are a block index and a binary linear mask on a byte. There are $L=8T=65536\rho$
individual bits. `tower_ledger` verifies these lengths against the two available
place counts at levels $j$ and $j+2$. Use
\[
 D=10\rho,\qquad H=5376\rho=21T/32,\qquad J=7424\rho-1.
\]
The [report, §3.2](../../blueprints/seam_21c_np_trivalent_escape_and_avoidable_selector/SEAM_REPORT.md#32-two-evaluation-spaces)
supplies the Garcia–Stichtenoth tower, deterministic evaluation bases, genus bounds
$g\le4\rho$, $G\le1024\rho$, the Riemann–Roch dimensions and the zero bound.
These are upstream algebraic geometry inputs. Lean works with their binary linear
evaluation maps. At order $a$ the domain dimension is $8(a+1-g)$ and the kernel
after restricting to $A$ has dimension $8(a+1-|A|-g)$ for $|A|+2g\le a+1$.
Rank-nullity now gives image dimension $8|A|$ and surjectivity (`rr_fill`). We
write `Fill` for this interpolation guarantee on every sufficiently small subset.

Choose a representative of order $D$ outside order $D-1$, using the one-symbol
dimension increment. Every word in the resulting coset is nonzero and has at
most $D$ zero symbols. Use order $D-1$ for the linear part $C$ and order $J$ for
payload $V$. Then $J-H=T/4-1\ge2G-1$. The selector spare position is checked below.
With $b\le L/32$ baseline coefficients the raw seed length is bounded by
\[
 u=b+8(D+J+1),\qquad 4096u\le3845L.
\]
`repair_budget` proves this inequality, strict stretch after adding any equal
number $p$ of checks and guesses, and padding the seed by $L-u-1$ to stretch one.
This ratio is for the raw seed. The local check register can be much larger.

### Conditional averaging and shared wires

For selector value $c_i$, activate $(i,\lambda)$ when $\lambda\cdot c_i=0$.
`parity_fair` and `mask_count` give exactly $128(R+Z)$ active rows with $Z$
zero symbols. On the original coset this is at most $H$. After translating by a
check syndrome we lose that global bound.

Force zero selector values on the blocks $A$ containing required errors, $a=|A|<2\rho$.
On this nonempty affine fiber every unforced symbol is uniform. For any desired
increment, interpolate that increment at the extra position and zero on $A$.
Adding the resulting vector bijects the two subfibers (`marginal`).
Thus the conditional mean number of active rows is
\[
 256a+(257/2)(R-a).
\]
No joint independence is needed. `thin_mask` sums the marginal counts, using the
weaker bound $256a+R$ for $256$ times the expected zero count, to obtain a choice
with at most $H$ active rows. `shifted_payload` fills **all** active rows using
the error minus the payload offset, including zero desired corrections. Inactive
rows need no correction. `all_syndromes` handles arbitrary selector and payload
shifts and the final linear offset. The proof by averaging supplies existence of
a seed for each syndrome. It imposes no computation of that seed on the evaluated map.

To compile an affine evaluation, append a guessed bit $z$ and output the check
$z-g(a,b)$ at each gate. `three_local` gives uniqueness at a prescribed check,
and `scan_exact`, `scan_value` and `wire_linear` describe the resulting affine
chains. Reuse each resulting wire at every occurrence. For each table bit the
post-processing in `checks` uses nine products (including $v^2$ and zero slots)
and nine XORs. Its product sum is
\[
 v^2+\sum_i\lambda_i c_i v=(1+\lambda\cdot c)v.
\]
Here $c,v$ already include the pre-product shifts. Independent guesses for
different uses of the same operand would spoil this identity. `post_value`
subtracts only the baseline shift and the sum of the post-product checks.
`translation_linear` and `decode` give the linear decoding $y+\tau(e)$ and
surjectivity. `compiled_cover` produces a simultaneous post trace for every
prescribed syndrome whenever $y+\tau(e)$ is within $2\rho-1$ rows of the
baseline. `check_degree` proves degree at most two in the raw inputs and
guessed wires. Each coordinate uses at most two operands and its own guess.

The Lean interface composes per-coordinate affine scans with the full array of
post-product checks. The pre-product bank enters the latter as arbitrary shifts.
For a concrete layout, concatenate one scan per linear form and use each final
wire by reference. No global enumeration of the tower's circuit gates is needed
for these lemmas. The small-field replay below does enumerate an actual layout.

## 4. Depth restriction, corruption and an explicit missed key

### Approximation invariant

For $s$ gates put $a=\lceil\log_2(65536\max(1,s))\rceil$. Pad fan-ins to a common
width. One bank of $a$ independent uniform binary parity rows may be shared by
all tests. For a word $v$, multiply $1-\langle v,r_i\rangle$ over the bank.
This is exactly one at zero and falsely returns one on at most a $2^{-a}$
fraction of banks for any fixed nonzero word (`parity_error` and `true_input`).

`Approx` records two properties of a wire. Each fixing gives a polynomial of
degree at most $a^h$ in the row bits for every fixed column. Each fixing passing
all tests on the **true** predecessor words gives the true output. `input_wire`,
`xor_wire`, `raise_wire` and `nor_wire` propagate the invariant. NOT is XOR with
one, OR is complemented NOR and AND is NOR of complemented inputs. Thus one
applies the rules in circuit order, assigning the true predecessor word to each
test index. The wire rules charge a factor $a$ only at a nonlinear level.
`first_error` takes a union over test indices on a fixed address, giving error
at most $1/65536$ without assuming independence between gates. `depth_schedule`
derives the bounds from $s\le2^t$ and $(16+t)^h\le d$. `ac_cover` takes the
resulting output invariant and produces the low-degree columns and check trace.
It uses a row enumeration, chosen bijective for the full table. The interface
is inductive at the level of wires and does not parse a circuit description.

### Two error budgets

This resolves the ambiguity at line 217 of the frozen report.

1. If arbitrary edits **consume** the approximation budget, require that their
   count plus approximation errors be at most $\rho$. `errors_paid` applies the
   union bound directly. There are at most $\rho$ bad rows.
2. Alternatively take up to $\rho$ **additional** changed bits. Let $e$ be the
   actual number changed. For $e=0$ the whole-table mean is at most $\rho$.
   For $1\le e\le\rho$ average on the $L-e$ unchanged positions only. `fix_coins`
   and `corruption` give a fixing with unchanged mistakes $u$ satisfying
   \[
    65536u\le L-e,\qquad u\le(L-e)/65536<\rho.
   \]
   Integrality yields at most $\rho-1$ such mistakes, hence at most
   $e+u\le2\rho-1$ total mistakes. `row_charge` projects these to at most that
   many rows, even when several edits lie in one row. The number of affected
   blocks is no greater.

Even in the second case we may prescribe one additional symbol for the marginal
bijection. `repair_budget` checks the endpoint inequalities
\[
 D-1-2\rho=R/4-1\ge2g-1,\qquad
 512(2\rho)+257(R-2\rho)<2H.
\]
The second is twice the active-count mean evaluated at the larger endpoint
$a=2\rho$. We use the marginal argument only for $a<2\rho$. In particular we
never ask to interpolate $2\rho+1$ positions. The translated table is the object
compared to the circuit in `ac_cover`.

### Seed basis and joint distance

`basis_complete` uses triangular evaluation on subset words, a finite injection
between equicardinal spaces and `ball_test` to represent every degree-$d$
function in the square-free basis. `coefficient_count` identifies the dimension
as $\sum_{i\le d}\binom mi$. For $r=j+3$ take two disjoint blocks of width
$n=2r+1$ with one remaining bit. Put $k=\lfloor(2r-d)/2\rfloor$.
`central_upper` proves $(r+1)\binom{2r}r^2\le(4^r)^2$ by induction.
`odd_layers` and `strip` bound the discarded layers. `majority_tail` and
`low_rate` yield, through `cube_root_regime` for $d\ge16384$ and $d^3\le m$,
\[
 2k+d<n,\qquad 32\sum_{i\le k}\binom ni>15\cdot2^n,\qquad
 32\left(8\sum_{i\le d}\binom mi\right)\le L.
\]
The large constant is sufficient and is independent of the finite examples.

`cube_parity` makes the sum of any polynomial of degree below $n$ on the cube
zero in the binary field. For a degree-$d$ indicator, products of two degree-$k$
evaluations and that indicator have degree below $n$. Their restrictions to
its support are self-orthogonal. `orthogonal_size` and `support_rank` bound the
rank there by half the support size. Let $B$ be the lower half by weight and
$S$ the predicted lower half. Evaluating also on $B\setminus S$ restores
injectivity on the small ball. `majority_bound` yields
$2\sum_{i\le k}\binom ni\le |B|+|B\triangle S|$. Complementation gives
$2|B|=2^n$. Thus every prediction errs on strictly more than $7/16$ of the
cube (`majority_gap`).

`targetWord` places the two block majorities in columns zero and one and zero
in the other six. Its key has all check coordinates zero. For column residuals
$r_0,r_1$, fix the other block and the spare bit. `degree_restrict` preserves
the baseline degree. For the sum of residuals, the other majority becomes a
constant. `slices` therefore gives the strict $7/16$ bound for each residual
and their sum. `joint_distance` sums the pointwise integer identity
\[
 2[r_0\ne0\ \lor\ r_1\ne0]=[r_0\ne0]+[r_1\ne0]+[r_0+r_1\ne0].
\]
The joint row distance exceeds $21T/32$. At zero syndrome the selector has at
most $D$ zero symbols and the readout differs from its baseline on at most $H$
rows. `deterministic_hole` combines these steps from the supplied row bijection,
degree and selector bound. `tower_hole` discharges the binomial hypotheses at
the stated cutoff. `hole_example` realizes the argument on $2^{11}$ rows with
two five-bit blocks, a spare bit, constant nonzero selector and zero baseline.
For every payload it supplies a clean trace and proves the readout misses the target.

### Ordinary circuit upper bound

`add_three` appends five binary gates producing a sum bit and a carry.
`pair_scan` runs across pairs, starting the low carry at the parity of the
threshold $t$ and passing the low sum bit forward. The retained carries have
half the length rounded up. To test the original threshold it suffices to
compare their weight to $\lceil t/2\rceil$. `threshold_circuit` iterates this
and bounds the cost by $10(n-1)$ with natural subtraction. `hole_circuit` uses
two such thresholds and five gates selecting the columns at a total of at most
$10m+5$ additional binary gates when the input and constant wires are available.
The explicit missed truth table is easy for unrestricted circuits. The theorem
concerns the decoded depth-restricted key problem.

### Finite checks of the interfaces

`rr_model` realizes full-coordinate interpolation. `fiber_model` uses 32 blocks,
arbitrary offsets and arbitrary checks on every row. Full-coordinate spaces
there certify solvability only. `budget_example` separately exercises the
rate and depth inequalities at $m=19$. The small-field computational witness
uses a monic quadratic selector over GF(4) and a twelve-coefficient payload
over GF(16). Its 52 input and 64 output bits leave twelve bits of stretch,
preserved by the check layer. It tests all 256 selector shifts and all four
choices of required block, including arbitrary derived payload offsets and
full gate replay. This is a genus-zero analogue with its own alphabet sizes.
No small witness is used to infer a theorem about the infinite tower.

## 5. Architecture and conditional screening

### The score contract

The following ledger keeps the hypotheses of the
[portfolio comparisons in §5](../../blueprints/seam_21c_np_trivalent_escape_and_avoidable_selector/SEAM_REPORT.md#5-architectural-audit)
separate. The earlier simulation and spectral results are inputs to that discussion.

| Interface | Available operation | Remaining constraint |
| --- | --- | --- |
| Common program and ports, 18A/19B/20B | Fix a program and unroll a charged cone with unique traces. | The two-case estimate retains a logarithmic power at the polynomial clock and a square root of a logarithm at the stated quasipolynomial clock. Arbitrary affine wiring can be large in charged size. |
| Selection, 18D/19B | Evaluate all rows with one key and express minimality by universal comparison. | Simultaneous selection and NP prefix inversion remain separate tasks. The PH volume bound supplies a signed sum over hidden variables. |
| Score simulation, 17B/19A/20A | On YES there exists an honest word of score zero. On NO every word has score at least one half. | Guesses and verification together must fit $2^{N-\omega(\log N)}$ and use the actual query law. |
| Decoded cover here | A low-depth circuit table and its allowed edits have all required preimages. | The specified hole has a linear-size ordinary evaluator. The class restriction matters. |

In particular the formal `Gap` resolves the wording at line 261. It is
\[
 (\mathrm{YES}\Rightarrow\exists w,\ S(w)=0)\ \land\
 (\mathrm{NO}\Rightarrow\forall w,\ S(w)\ge1/2).
\]
`gap_model` includes a YES instance with another, unsuccessful word.
`score_contract` assumes $|S(w)-\widehat S(w)|\le1/8$ for every word.
The honest witness is strictly below the estimated threshold $1/4$, and on NO
every estimate is strictly above it. `endpoint_mass` derives the needed tolerance
from a $2B\delta$ perturbation bound and $B\delta\le1/16$. A sparse uniform
error set can carry all the endpoint mass, so the tube theorem alone cannot
supply this estimate. `distinct_clocks` records the cost of a dense read and
the strict failure of the pure signing count at $u+1$ outputs for $u>0$.
The stronger mixed count also fails there. These inequalities are the formal
parts of the clock comparison.

### Sparse lookup and the product obstruction

On $w>0$ remaining addresses, choose a hash to $Q=2^{\lceil\log_2(2w)\rceil}$
buckets. `collision` counts collisions exactly and `halve` gives a choice with
at most $w/2$ crowded points. `singleton_part` partitions the set into those
points and a set on which the hash is injective. Store a flag and full address
for each singleton bucket. `check_address` proves that comparing the returned
address and checking the flag excludes every false positive, even off the
original support. The disjoint answers combine by XOR.

With $b=\ell+1$ output bits, the small case $Q\le b$ needs at most $2Q$ products
for a prefix tree followed by affine readout. Otherwise split into $uv=Q$
with $u$ the largest power of two at most $\sqrt{Qb}$. Indicator trees cost
at most $2u+2v$, and $bv$ more products multiplex the affine readouts.
`split_readout` proves the formula and `split_cost` bounds $u+v+bv$ by
$9\sqrt{Qb}$. Since $Q<4w$, either case fits $40\sqrt{wb}$ plus $b$ for
the flag and address check. The `layer` hypothesis of `sparse_bill` is this
single-layer MC accounting rule. Lean proves the hash choice, lookup semantics,
split inequality and recursion, leaving the implementation of that rule for
the chosen MC cost functional as an interface.

For $w<2^t$ the bound is $160\sqrt{wb}+tb$ because the square-root term
shrinks by a factor at most $3/4$. Set $k=\lfloor s^2/(320^2 b)\rfloor$.
If $k<2^t$ and $2tb\le s$, `sparse_scale` gives cost at most $s$ throughout
the weight-$k$ ball. `sparse_obstruction` then gives $p\ge k$ by `mc_lower`.
For $s/(\ell\log(2s))\to\infty$ and $s^2/\ell\le2^\ell$, one may take
$t=\lceil\log_2(k+1)\rceil$ eventually, yielding $\Omega(s^2/\ell)$.

### One language from a short list

Let $s_N=\lceil N^{11/10}\rceil$. With two predecessor indices and a four-bit
truth table per gate and one output index, `descBits` uses
\[
 b_N=(2s_N+1)\lceil\log_2(s_N+N+2)\rceil+4s_N.
\]
For positive budget `table_length` gives $2b_N\le M_N=2^{d_N}<4b_N$
at $d_N=\lceil\log_2(2b_N)\rceil$. Use $d_N\le N$ at large lengths and
trivial data at the finitely many earlier lengths. One may allow constants,
dummy gates and a default zero table for invalid descriptions.

The transfer takes a family $U_N$ whose image contains every charged table
of size at most $s_N$ on $d_N$ inputs. Only this inclusion is needed.
Assume a uniform algorithm generates at most $2^{cN}$ candidates, with a
nonimage at infinitely many lengths. Each image query asks if a description
exists matching all rows (`image_certificate`). With the dense representation,
the certificate and the row evaluations have polynomial cost in $M_N$. The
formal numerical condition is $b_N+M_N(s_N+1)\le(M_N+1)^a$. One also supplies
the bounds $2^{tN}$ each for generation per candidate and constructing and
handling a query. `oracle_clock` gives total cost at most $2^{(c+t)N+1}$.
Initialization, padding and reading the chosen bit fit the same exponential class.

`screen` uses the first negative image answer and returns zero on exhaustion.
`screened` proves it selects a nonimage on each successful length.
`circuit_restrict` and `restrict_padded` pin the unused coordinates of an
arbitrary binary circuit without increasing size. An $s_N$-gate circuit on a
successful padded length would therefore give an image description, a contradiction.
`power_slack` absorbs every constant for every $\epsilon<1/10$ by eventual
growth. `screening_transfer` constructs **one** language before quantifying over
$\epsilon$, the constant and the lower cutoff on length, and obtains a successful
length above every cutoff. `short_list` also states the argument for a charged
measure closed under pinning. `screened_gate` skips two realizable candidates
and selects three-way AND against all one-gate truth tables on two chosen
inputs, with the exclusion preserved after padding to seven inputs.

The screening function in Lean is a classical finite specification. The numerical
clock and certificate bounds do not by themselves make an arbitrary family
computable. With the uniform generation, serialization and row verifier just
described, this prescription gives an $\mathrm E^{\mathrm{NP}}$ algorithm and
the conditional infinitely-often power lower bound. Lean does not construct a
uniform hitting list, verify a Turing-machine simulator or prove an unconditional
separation. In particular there is no almost-everywhere conclusion.
