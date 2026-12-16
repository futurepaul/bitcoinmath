# Track 119 · Seam 26A proof draft

[Ordered statements](TRACK119_BRIEF.md) · [Verification record](TRACK119_LEAN_STATUS.md) ·
[Frozen argument](../../blueprints/seam_26a_wide_bypass_mc_propagation_paired_and_global_signed_pcp/SEAM_REPORT.md)

The master is a conjunction of named results. Its first 60 proofs are direct
references to Tracks 114 and 115. The other 143 are local. The statements use
binary finite differences for degree, ordinary arithmetic for integer counts
and exact real or rational inequalities for the clocks and scores. The following
gives the mathematical connections between the statements, including the
points where the connections are arguments on paper.

## 1. Passing wide sums

Cut the outgoing operand edges of the marked vertices of an initial segment
of length $n$. Every vertex used twice in that segment must be marked. The
readout is excluded. By Track 115's single-slot and first-root properties,
ordinary subtrees can be taken disjoint. A marked output reappears as an
affine leaf after sealing. Compiling a particular array of gates to this
forest is a description-level operation. `Bundle` and `Stage` are the Lean
syntax for the resulting certificate. A continuation has to work on every
further flat supplied by the previous stage.

In a child list, carry three additive numbers, namely the original size,
the sum of charges and the total size of children of size at most $K$.
Write the two charge sums as $a,b$ and credits as $c,d$. A root has price

$$v=\max(1,a-1-d,b-1-c).$$

For $n_i\le K$ its price becomes $v-((v+n_i)\bmod 2)$. Otherwise retain
$v$. Natural subtraction inside the maximum has the same effect as ordinary
subtraction. This decreases the old charge and gives price at most one when
both oriented child counts are at most two plus opposite credit, by induction.
Arbitrarily many small even chains can have zero charge. In particular a
two-gate chain costs zero surcharge when $K\ge2$.

The strengthened invariant in `process` combines the earlier `funded` predicate
with `balance` and `ledger`. If the retained sizes are $l\le r$, the product
has size $M=1+l+r$. Keep it while $M\le K$ unless the root must be sealed.
When the smaller operand can vanish, linearize its retained trees through a
witness and pin the resulting affine sum there. This costs at most $l+1$.
Since $2(l+1)\le M+[M\text{ odd}]$, one odd retirement suffices. The ledger
bounds $pt+w$ by the original size, where $p=K+1+(K\bmod2)$, $t$ counts
odd retirements and $w$ is remaining credit. It combines disjoint child
ledgers by addition. Track 115's disjoint-set form gives the same packing bound.

If the smaller operand is one, transmit the other list. Any future request
recursively seals it on the current subflat. The discarded list still has
at least its promised credit and the root supplies one. Hence twice the
additional cost is bounded by $w+v$. A small subtree could never have overflowed
before the request, so $w=n_i$ there. Integrality proves the downward rounding.
The invariant also keeps a degree bound on every intermediate value, including
discarded values used only at the end. Summing the stages gives twice the
dimension loss at most $n+J_K+\lfloor n/p\rfloor$.

### The suffix and the limit

Use a single linear map into $a$ bits for the changing parts of all controls.
It suffices that each controlled operand or operand sum is constant on the
anchor fiber. The rank of a list of formal raw and marked rows suffices since
substituting affine forms cannot increase rank. The map may also come from
a separate semantic argument on the particular prefix flat. Intersecting
with its kernel loses at most $a$ dimensions. For $A+B=c$, idempotence gives
$AB=(1+c)A$. Induction on `PathBound` therefore doubles degree only at
uncontrolled products. This is a path height certificate with arbitrary reuse.

Put $D=(K+1)2^h$. For a function nonconstant on each $k$-flat, `wide_bound`
uses the common-zero lemma of Track 115 to obtain

$$2N\le n+J_K+\lfloor n/p\rfloor+2a+2(k-1+W_D(k-1)),$$
$$W_D(i)=\sum_{j<D}(D-j)\binom{i}{j}.$$

It also retains Track 114's coarser flat cost, for which logarithmic growth
is already proved. For every positive integer $L$ take a fixed $K\ge6L$,
fixed $h$ and eventual witnesses with $n\le s$ and $n+J_K+2a\le s+F+e$,
$3Le\le N$. The three losses fit in $N/L$ for $s<2N$. This gives
$2LN\le L(s+F)+N$ eventually, the quantified $2N-o(N)$ bound.
The nonconstancy input is [Braulov et al., Theorem 2.1, PDF page 5](https://arxiv.org/pdf/2612.22834#page=5).

For $t$ balanced blocks with $b$ private leaves on each side, use a preceding
root in both slots of just the next block. Then $s=(2b+1)t$, $F=t-1$ and
each new price is at most one against the old $b-1$. For $b=3$ this gives
the leading $7N/4$ bound on $s$. In the second example transmit $t$ sums of
$b$ leaves by multiplying by one, and use each transmission twice in a chain
of $2t$ controlled updates. Then $n=bt$, $s=(b+3)t$, $F=t$, $a\le t$, $h=0$
and no prefix mark is needed. Both descriptions have fan-out at most two.
Lean checks the local prices and resulting budget inequalities. Their wiring
to the forest and height certificates is given here on paper.

## 2. Simultaneous collapse and density

Use $H=(b+1)d$, $X=DH$, $C=8b^2+(b+1)D+D+4$. A tape has a subset of the
$(t-1)(t-2)$ unrestricted old-root slots and an independent coordinate for
the remaining choices. Both predecessor slots are present. The concrete
$b=0$ tape has two raw affine forms per gate. `slot_range` and `slot_full`
use row length $2(j-1)$ at zero-based row $j\ge1$. The recurrence is
well-founded on strictly smaller indices.

### Point masses and the step estimate

On a fixed injective affine chart, uniform affine forms restrict uniformly,
including the constant. A sum of $b$ products has quadratic part given by
the symplectic pairings of the $2b$-bit columns. Conditioning on the first
halves gives a linear map in the second halves. Translation of any nonempty
fiber injects it into the zero fiber. This proves the peak-at-zero step
without needing a Fourier sign argument. When all pairings vanish the span
is isotropic, so its dimension is at most $b$ by Track 115. Padding a list
of generators to length $2b$ gives at most $2^{4b^2}$ candidate spans.
Counting columns in these spaces gives probability at most $2^{4b^2-br}$
on $r$ outside bits. `gram_cover` takes the covering family, its isotropy and
the generator count as explicit inputs.

For an operand of degree $j\ge1$ choose a top pivot monomial $I$. Add to each
inside variable the sum of outside variables weighted by its single-replacement
coefficients. The map is triangular and invertible. A surviving top-degree
term cannot lose outside variables, since a repetition would lower degree.
Only the pivot can supply a new one-replacement coefficient, so all those
coefficients cancel. On $I$ plus two outside variables, after fixing old masks
and inside columns, the remaining term is the outside pairing plus a known
term. On $I$ plus one outside variable, after revealing the private products,
the remaining affine coordinate has coefficient one. Thus the conditional
point mass is at most $2^{4b^2-(b+1)(d-j)}$. The shear bijection, cancellation,
fiber counts and multiplication of the two conditional bounds are in Lean.
The squarefree expansion identifying those coefficients in arbitrary raw
descriptions is on paper.

For $b=0$ an independent finite-difference proof in `Collision` avoids shear.
Choose $j$ directions successively witnessing a nonzero top derivative.
If two linear parts agree there, their sum $L$ vanishes on each pivot. The
derivative of $fL$ in each pivot direction is the derivative of $f$ times
$L$. If $fL$ has degree at most $j$, iteration shows that $L$ is constant,
hence zero. Thus agreement above $j$ with any fixed target leaves at most
$2^j$ of the $2^d$ linear parts. The affine constant may be fixed first.

Filter the span of old roots by quotienting out functions of degree at most
$j$ for $1\le j\le D$. Let the ranks be $h_j$. Each nonexceptional step
preserves the sum of their truncations at $H$. When the larger operand
degree is $j\ge2$, both old masks project to zero above $j$, costing
$2^{-2h_j}$. For $h_j\ge H$ this suffices. Otherwise, for each orientation
there are at most $2^{h_j}$ possible projected root targets, and the preceding
point mass applies with the old masks fixed. For $b=0$ this works also at
$j=1$. Two constant operands cost at most $2^{-2d}$. For $b\ge1$ both low
operands require prescribed private quadratic parts, costing at most
$2^{8b^2-2bd}$. Conditioning on predecessor slots costs at most four.
The factors for orientation and degree fit in $C$. This proves on paper
the stationary survival fraction $2^{C-H}$.

**Scope of the probability proof.** In `dense_plain` the single-step bound
`stepLaw` is a hypothesis on actual surviving tapes in each prior clipped-rank
bin. The application of the mask and affine fiber bounds to that conditional
distribution, and enumeration of full-rank affine charts, are paper steps.
`clipped` itself uses actual quotient spans. Lean proves monotonicity, the
$Dd$ cap and the complete union argument from this local hypothesis.
The general $b$ interface `dense_construction` uses counts of surviving
tapes for fixed exceptional positions, with explicit start, step and cover
hypotheses. These have the same status as the combinatorial encoding in
the preceding paragraph. No unconditional circuit lower bound follows.

### Union, leading constant and P2-1

An exceptional step raises the clipped sum, so at most $X$ occur.
Equivalently, at time $i$ weight a surviving tape of clipped sum $k$ by
$(2^{H-C})^{\max(0,i-k)}$. Stationary survivors have total next weight at
most the previous weight by the step law. Increasing tapes individually
cost at most their previous weight. Induction gives a factor $2^t$ and
at least $t-X$ powers of contraction. For $H>C+1$ set

$$t=X+1+\left\lfloor\frac{(d+1)N+X}{H-C-1}\right\rfloor.$$

The integer inequality $(d+1)N+t+1\le(H-C)(t-X)$ makes the union of bad
events have probability at most $1/2$, accounting for every origin and basis.
The density event is **at least half** of all unrestricted older slots
occupied. Their number $m=(t-1)(t-2)$ is even. Complementation pairs strict
tails and the center contains $\binom m{m/2}>0$ sets. Thus the density
probability is strictly above $1/2$, including $m=0$. The intersection with
successful obstruction has positive mass. Lean proves strictness by an
injection missing a fixed central subset. The first tape satisfying both
tests in any fixed enumeration gives a deterministic construction by finite
search. This adds the density condition to the frozen statement.

For fixed $b,D$, $d\to\infty$, $d=o(N)$, the floor expression gives
$(b+1)t=N+o(N)$, $s=(2b+1)t$, $F=t-1$. For $b=0$ the explicit inequality
`leading_one` gives $N\le t$ and $Lt\le LN+N$ for every fixed $L$ eventually.
For the converse, test for a vanishing first side before changing the flat.
If possible, pin through that witness at cost $b+1$. Otherwise linearize
the second list at cost at most $b$. The private gates have degree at most
two. The dimension recurrence and the graph-equation strict exponent are
also checked. This obstruction concerns simultaneous collapse of all roots.

### Why an obstruction alone cannot witness density

For $N=11,d=10,D=2,b=0$ the formula gives $t=162$. Use
$Z_0=x_0x_1$, $Z_1=Z_0(Z_0+1+x_2)$,
$Z_2=(Z_1+x_3)(Z_1+x_4)$, $Z_3=Z_2(Z_2+1+x_5)$, then pad by
$Z_{i-1}(Z_{i-1}+1)$. All old incidences before the immediate predecessor
are absent. For $Lx=c$ with $L\ne0$, if $L$ is nonzero on the second
triple, vary the first three bits freely and correct the equation along a
fixed vector of the second triple. Then $Z_1$ is cubic. Otherwise start
with any solution and vary the second triple. The restriction of $Z_3$
after shifting coordinates is $(a+u)(a+v)w$ for a constant $a$. The second
difference takes different values at zero and the third unit vector in both
cases. Lean proves the universal statement, the exact 4,094 parameter count,
and the padding equations. The verifier independently tests all eight points
of a witnessing cube for each parameter. None of the 25,760 unrestricted
slots is used. The density requirement is 12,880.

## 3. Exact translated pairs

Use the single-sign and cyclic exponents $23210/28371$ and $18221/20000$.
Insert two characters $a,h$ for the $f$ checks with multiplicity factor
$2^{-2f}$. Absorb $R^T(a+h),R^Th$ into the two readout masks $c,d$.
Track 115 supplies uniqueness of the reverse recursion, phase and recovery
of omitted rows. With $E$ strictly triangular, the mask sum $t$ and side-one
mask $l$ satisfy

$$t=c+d+E^Tp,\quad l=d+E^Tv,\quad p_i=t_iA_i+\alpha_i l_i,
\quad v_i=l_i(A_i+\alpha_i).$$

The phase increment is $\sum_i(p_i B_i+v_i\beta_i)$. At a live position
$\alpha_i=1$ gives $v_i=p_i(A_i+1)$ after the test. Guess the entire $t$
image including the $j$ completion bits, and only the live side-one image.
The affine checks recover the true solutions in both directions.

### Two bases

Let $q$ be rank on live columns of the stacked matrix and $g$ check rank
there. Choose a basis and take an independent second list of rank $r$ in
the remaining live columns. Extend the second list in its union with the
first basis. The newly used columns form the common part of size $q-r$.
Both bases take the same completion. The coordinate identifications used
by the moment proof are separate uniform bijections for the two bases.

Let $z_0,z_1,z_2$ be zero counts on the common and private parts. Write
$A=16/5$, $\sigma=1223/4000$, $p_0=1-\sigma$, $y=2^{-A\sigma}$. Since
$z_0+z_1+z_2\le z$, the arithmetic mean of the two weights $y^{z_0+2z_i}$
dominates $y^z$. Summing either weight gives $(1+y)^{q-r}(1+y^2)^r$
times the unused fiber size. This yields the same bound as Cauchy–Schwarz
for equal sums. No independence across bases is needed. Lean checks
$y<507543/10^6$ and logarithmic upper prices $L_1=5922/10000$ and
$L_2=3307/10000$ by integer powers.

For the positive moment fix $a$ and replace the live raw inputs by fresh
formal bits. Only $g$ combinations of the other character affect the tests.
The formal fiber dimension and the skip argument give $U\le F_0+g$.
Use the inherited scan bound with $\phi=161804/100000$ at every live
depth, then sum over the $2^f$ choices of $a$.

Set $G=(q-r)L_1+rL_2$, $X=\ell+f+p_0g$, $Y=q+j+G$, $V=\ell+f-q+G$.
For $V<Y$ apply the inherited Hölder bound to the full scan. Otherwise
put $M=\lceil(X-Y)/((1+A)\sigma)\rceil$. For $z<M$ at least one basis
passes $z_0+2z_i<M$. Suppress duplicates in the second list. Weighted
enumeration costs at most $Y+A\sigma M$ per basis. For $z\ge M$ prune
prefixes that cannot reach $M$, giving cost at most $X-\sigma M$ by
the positive moment. Skip that stream for $M>\ell$. Rounding costs less
than one. The envelope $(AX+\min(Y,V))/(1+A)$ is bounded in Lean by

$$(1-\epsilon)(\ell+b)+\nu f-(1-2\epsilon)b
  -\frac{A p_0(f-g)+(L_1-L_2)r}{1+A}.$$

Here $b$ counts zero propagation rows, $j\le b$, $\epsilon=48547/10^6$,
$\nu=148041/10^5$. Each exchanged column saves more than $0.062$.
The worst case allows $r=0$.

### Visibility correction P3-1

Each fresh test halves history mass. Inactive units are independent of
previous tests. With $u$ inactive positions, the difference flat has
dimension $s-f-u$. The fixed-difference branch uses Track 114's active
gate identities and the cyclic counter on the remaining $u$ products.
It costs $H=s-f-\delta u$ with $\delta=1779/20000$. In the reverse branch
guess $y=Rz^0$, check both $Rz^0=y$ and $R(z^0+z^1)=w$, and pin one
operand of each inactive product in both copies. Substitution in known rows
agrees with the trace by the checks. Conversely the trace determines every
pin and $y$ uniquely. Both routes are exact. The second bill is

$$L(b)=u+(1-\epsilon)(s-u)+\nu f-(1-2\epsilon)b.$$

At the end of gate $i$'s local tests its known rows lie in a span $S_i$.
The final fresh tests together with inactive units strictly preceding $i$
still span every row of $S_i$. Other tests that used inactive units are
already combinations of these generators. No future inactive unit is needed.
Consequently a locally visible active gate remains visible. Apply the
inclusion in the Lean visibility lemma to each gate with its usable final
span, or use one common enlarged span when available. Summing gives
$b_{\rm local}\le b_{\rm final}$. Since $1-2\epsilon>0$, this proves
**L_final <= L_local**, also after taking the minimum with $H$. The
local-count proof is conservative. For the regression
`paired(1, [(2, 2), (2, 4), (2, 4)], 5, 16, 16, True)` the signed sum
is zero. The two paths have local/final counts 1/2 and 2/3.

### Clock and conditional transfer

Interpolate $\min(H,L)$ with $\mu=6193/10^6$. Extract $2^{\gamma s}$,
$\gamma=1-\epsilon\mu=999699348429/10^{12}$. The residual weight per leaf
is $(B/2)^f Z^u T^b$, where the three base-two exponents are
$(1+\nu)\mu,-\delta+(\delta+\epsilon)\mu,-(1-2\epsilon)\mu$.
Rank one costs at most $B(1+Z)/2$. Rank two costs
$B/2+B^2(T+Z)/4$ because second success guarantees a zero row. Lean
checks the upper estimates $(\bar B,\bar Z,\bar T)=(10107046,9407620,9961318)/10^7$
through intermediate exponents $71/4622,-265/3008,-25/4471$.
The rational estimates give exactly

$$1-\bar B/2-\bar B^2(\bar T+\bar Z)/4=963447133456899/(5\cdot10^{20})>0.$$

The true multiplier has strictly more slack. Induction covers every
history tree, including the empty program where the cost is one. Thus
the exponent is $\gamma s$ in $O^*$ for every $s\ge0$. Compiling general
descriptions into the stated trees, coordinate bijections and streaming
procedures, and the bit and tape costs behind polynomial overhead, remain
paper steps.

Use [Williams, Theorems 2.1–2.2, PDF page 8](https://people.csail.mit.edu/rrw/improved-algs-lbs2.pdf#page=8)
and [Ben-Sasson–Viola, Theorem 1.1, PDF page 3](https://eccc.weizmann.ac.il/report/2014/017/download/#page=3).
Keep the canonical padded word of Track 115. Route tagged literals by
overwrites, fixing at most two seed bits per translation piece. The charge
$uv-2uz-2vz+3z+zw$ dominates $uvw$ with equality at $z=uv$. A rejected
seed pays at least one. This gives a zero versus one-half gap. The
simulation tests against $1/4$ with a single guessed description for every
term. Prefix search gives the lexicographically first perfect proof and
honest auxiliaries on YES, zero elsewhere.

The exact reciprocal gap is
$1/\gamma-1.00030074=99447673127/49984967421450000000>0$.
Enlarge any $0\le c<10^{12}/999699348429$ rationally inside the endpoint.
The floor bound gives a fixed positive saving. The Lean transfer contradicts
eventual agreement with the hierarchy language, assuming canonical membership,
the verifier gap, the simulation and hierarchy separation.

## 4. Marginal counting

For nonzero translation choose one endpoint by fixing a toggled coordinate.
Zero translation gives zero disagreement. Correct the second masked bit by
the known label phase. With size $M$ and one counts $a,b$, overlap $z$ gives
disagreement $a+b-2z$. Nonnegative cell counts require and suffice for
$\max(0,a+b-M)\le z\le\min(a,b)$. Hence every integer in
$[|a-b|,\min(a+b,2M-a-b)]$ with parity $a+b$ occurs. Fill bins independently.
The radius in counts is $\min(a,M-a,b,M-b)$. Sum these radii and divide
by the number of seeds once. The conversion $2[x\ne y]=1-(-1)^{x+y}$
accounts for the factor two. The predictable endpoint may switch bins.

For $Q(u,v)=v(u)$ the twisted sum has magnitude $2^b$ over $2^{2b}$ points.
A cut by an affine test maintains that unnormalized bound by taking the
half sum of the ordinary and twisted sums. Branching on one affine operand
per product partitions the cube into at most $2^k$ flats where the masks
and labels are affine. Lean proves the dual identity, the cut inequality,
Parseval and Cauchy–Schwarz for arbitrary Boolean decoding. The decomposition
into bounded contributions on those flats is an input. This gives normalized
correlation at most $\rho=\min(1,2^{k+d/2-b})$.

A majority decoder attains each mean absolute conditional sign. For $Q+ct$
under a toggle of $t$ the two masked signs differ by a label sign, so
their conditional magnitudes agree. In general the maximum bias magnitude
is bounded by the sum of the two magnitudes. The radius is therefore at
least $(1-2\rho)/2$, improved to $(1-\rho)/2$ for equal magnitudes.
With $d=2j$, computing $k$ pairs and revealing and decoding $j$ more leaves
bias $2^{k+j-b}$ for $k+j\le b$. This equality example is on paper and
in the frozen sweeps. The obstruction concerns the standalone cost of
observations and masks. Cancellation of the target itself can be easy.

## 5. Signed scores on common grids

Use an independent pair of direction spaces and index the resulting grids
by $s$ with row and column indices $i,j$. A vector is additive when it
equals $a(s,i)+b(s,j)$. Equality against all such vectors is equivalent
to equality of line sums, by testing individual row and column indicators
and then using linearity. Row mean plus column mean minus grid mean fixes
precisely these vectors. All operations below apply to the **sum** of the
terms of a scalar. Forbidden components may cancel there.

For symmetric $M$ write $Q(v)=c+L^Tv+v^TMv$. Replace the diagonal in
column $y=(s,k,l)$ using base indices $a(k)\ne k,b(l)\ne l$. The value
is $M_{(s,a(k),l),y}+M_{(s,k,b(l)),y}-M_{(s,a(k),b(l)),y}$. Call the
result $A$ and add $\operatorname{tr}(M-A)$ to the constant. This preserves
every sign-word score. For an alternating rectangle $r$ and exterior signs
$w$ zero inside, the two words $w\pm r$ have the same margins. Their
difference of scores is $2L^Tr+4r^TMw$. Flipping one exterior sign forces
the alternating difference of its column to vanish. The linear difference
then vanishes too. For every off-diagonal cell the rectangle to the chosen
base avoids $y$ or degenerates. The missing corner is exactly the value
required by additivity. This proves necessity even on two-by-two grids.
Conversely symmetry lets one substitute a word of equal margins in each
argument separately. Lean proves both directions, also in the explicit
projection formulation $PL=L, PA=A$.

For a four-by-four grid store 16 linear entries in the diagonal of the
unordered pair array and 120 quadratic entries off it. An additive vector
is freely specified by seven entries on the first row and column. Extending
in both arguments yields a symmetric completed matrix from 28 parameters.
The reconstruction lemma recovers even the diagonal after packing.
`packed_iff` identifies the invariant subspace with the image of the
injective packing map. Its quotient dimension is $136-(7+28)=101$.
Independently the verifier reduces all $36(1+12)$ rational rectangle
constraints.

### Realization, evaluation and simulation

Convert each sign margin to a plus count by adding the line length and
halving, checking integrality and range. For equal totals, every subset of
$k$ rows must have total demand at most $\sum_j\min(k,c_j)$. It suffices
to check the $k$ largest. The Lean proof fills one row at a time with ones
in the largest positive remaining columns. For a residual subset of size
$k$, if all chosen capacities exceed $k$, its old inequality still suffices.
Otherwise every unchosen capacity is at most $k$. Use the old inequality
with the removed row included and subtract its demand. Induction fills all
rows and equal totals force exact column sums. Sorting and a moving pointer
implement the test since the increment of the right side is the number of
capacities above $k$.

Use a sparse signed representative with the row sums in one column and
column sums in one row, subtracting the common total at their intersection.
At most $a+b-1$ positions are used. Evaluate the **completed** expression
with its adjusted constant. The representative need not square to one.
For each affine pair choose common row-space coordinates and complete them
to endpoint bases. Conditional on a common label the two fibers are uniform
and independent. Group signed support by label and multiply the matching
sums with factor $2^{h-d_A-d_B}$. The sparse join identity sums only over
present keys. The affine factorization, elimination and sequential sorting
implementation are paper steps. Track 115 supplies the signed intersection
norm formula for checking the projection identities without dense matrices.

For robustness use $PL,PAP$ with the same adjusted constant. Two applications
of Cauchy–Schwarz give squared error at most
$2n_0\|L-PL\|_2^2+2n_0^2\|A-PAP\|_F^2$, where $n_0$ counts addresses.
Lean proves the inequality for any two replacement arrays. Adaptive use
requires soundness for all allowed perturbations and a YES path robust
throughout the perturbed runs with the same qualifying grid. Exact threshold
branching without such a promise is outside this implication.

Guess one transcript, one grid and one common feasible margin list. Integral
realizability gives one word for all adaptive requests. Cost is polynomial
overhead times $1+2^N/a+2^N/b$. For widths $N=m+O(\log m)$ choose the two
dimension cutoffs $B\lceil\log m\rceil$ after the polynomial overhead.
Track 115's clock inequality covers the two lists. The Lean hierarchy
implication assumes the resulting simulation belongs to the forbidden fast
class. Infinitely often on YES lengths every accepting path must fail some
scalar for every qualifying grid. Neither a hierarchy verifier nor a machine
time lower bound for arbitrary signed programs is constructed.

### Rank zero

For nonzero directions choose a common support coordinate when possible,
or one from each disjoint support. The resulting mask of weight one or two
pairs to one with both. Its character and negative have zero line sums and
unary scores $1,-1$. A second obstruction sums squared normalized coefficients
over these masks. Each square expands into independent samples, with shared
row rank zero and nonnegative total score. The kernel of the two evaluations
has dimension at least $N-2$. Translate it by a hitting mask. For $N\ge7$
the resulting family has more than $N(N+1)/2$ elements, so one is outside
the list. At seven and eight the comparisons are 32 against 28 and 64
against 36. Character orthogonality gives scores one and zero, forbidding
uniform error below one half. The verifier enumerates every unordered pair
of distinct nonzero directions at both sizes. Finally the threshold embedding
uses a freely chosen word with at least $K$ ones disjoint from every clause
failure set. Existence is equivalent to at least $K$ satisfying assignments.
This gives no hierarchy construction from the shared rank parameter alone.
