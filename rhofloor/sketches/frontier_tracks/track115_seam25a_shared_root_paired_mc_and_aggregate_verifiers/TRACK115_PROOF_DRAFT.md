# Track 115 · Proof draft

This draft uses the [frozen report](../../blueprints/seam_25a_general_fanout_mc_paired_capp_and_aggregate_pcp/SEAM_REPORT.md) for the problem and the [ordered signatures](TRACK115_BRIEF.md) to distinguish formal results from their applications. The [status record](TRACK115_LEAN_STATUS.md) identifies the assumptions at each boundary.

A program has $s$ ordered products of affine combinations of input bits and earlier products, followed by an affine readout. We count two operand slots separately. All ranks and phase arithmetic are binary except for the rational matrices of aggregate scores. $O^*$ suppresses polynomial factors in dimensions and description length. Uniform seeds can have singular images.

## 1. Shared-root restriction

Let $u(i)$ consist of pairs of the form (later gate, side). A repeated operand contributes two such pairs. Put $S=\{i:|u(i)|\ge2\}$ and $F=|S|$. Delete the outgoing slots of $S$. A walk to a shared vertex can be stopped at its first shared vertex. Two stopped walks from the same start follow identical slots until both stop. In particular the basins at shared roots partition the former ancestor closure of size $H$. These are the two inclusions in section 1 proved by `first_shared` and uniqueness is `first_unique`.

Read each component as a syntax tree of products, sums and affine leaves. Sum nodes add the vertex counts and the charges of the two forests, incurring no product. A product over sides with total charges $a,b$ receives
\[
 e=\max(1,a-1,b-1).
\]
The root count is bounded by the charge, which is bounded by the number of product vertices. Induction also shows equality with the root count when each operand contains at most two unshared children throughout that component. Previously shared values become affine leaves when their trees have been processed. Their number in a slot is unrestricted. Summing over the basins gives $F\le J=\sum_{i\in S}e_i\le H$, and $J=F$ under that width bound.

### The credit invariant

Write $p=K+1+(K\bmod2)$ and $D=K+1$. A pending forest of $n$ vertices on an incoming flat $S$ returns a subflat $U$, a retained size $l$, credit $w$ and odd-retirement count $t$. The invariant in `funded` and `ledger` is
\[
 l\le w,\qquad 2\dim S+w\le 2\dim U+n+t,\qquad pt+w\le n.
\]
Unused credit may be discarded. The output has degree at most both $l+1$ and $D$ and can be linearized through a specified point for $l$ pins. On *every* later subflat its affine restriction costs at most $(w+e)/2$ further pins, with a free choice of surviving point. This last quantifier allows two disjoint recursive calls in sequence.

At a product with side credits $w,v$, available credit is $1+w+v$. Retain a fitting product, including the extra vertex in its degree bound. Otherwise order the retained sizes $l\le r$. A zero of the smaller operand gives a point through which to linearize it, then pin it to zero. The right side keeps its previous degree certificate. With $M=1+l+r$, the inequality $2(l+1)\le M+(M\bmod2)$ pays for the pins. An odd retirement has $M\ge p$. Its vertices drop out of the retained count. The additive ledger under disjoint composition prevents charging them twice. `disjoint_odd` also proves the bound directly for disjoint sets.

If the small operand never vanishes, transmit the other representation. A later seal of that representation costs at most $(v+b)/2$, since $v+b\le1+w+v+e$ and $w\ge0$. This explains why previously bypassed descendants require no new copies. At a fitting root a later seal may use the same zero or bypass alternatives. A root already zero costs nothing. A shared root is settled before its continuation, even when its ordinary tree would fit. `Blocks` gives the continuation the affine root and retains past degree bounds for the readout. In this representation `shared_restriction` gives
\[
 2\,\mathrm{codim}\,U \le s+J+\lfloor s/p\rfloor .
\]

### Common zeros and the low-rank correction

Let $W_D(i)=\sum_{j<D}(D-j)\binom ij$. To extend an $i$-dimensional zero space by a direction $z$, test that translating every subset sum of its basis by $z$ preserves the equation's value. For the empty basis the test polynomial is $1+f(z)-f(0)$. Splitting off a direction $v$ requires the tests on the smaller basis for both $f$ and $f(\cdot+v)-f$. Multiply these indicators. Their degree bound is exactly the recurrence $W_D(i+1)=W_D(i)+W_{D-1}(i)$, with degree zero giving a constant test. On a complement, $b$ such tests have product degree at most $bW_D(i)$. If this is less than the complement dimension, binary parity gives a second solution besides zero. `common_zero` iterates this construction up to dimension $k$ if
\[
 d>k-1+bW_D(k-1).
\]
The argument includes $k=1$. Translating the starting point handles an affine solution set.

For the structural input assume nonconstancy on every $k$-flat for $k=O(\log N)$ as in the [cited family](https://arxiv.org/pdf/2612.22834#page=5). Applying the one-equation result to the readout yields
\[
 2N \le s+J+\lfloor s/p\rfloor+2(k-1+W_D(k-1)).
\]
For each fixed deficit denominator $L$, the slightly looser constant-flat estimate inherited from Track 114 suffices with $K=4L$. Its logarithmic term times $4L$ is eventually at most $N$. If $s+J<2N$, then $s<2N$ controls the rounding charge. Thus `operand_width` proves $2LN\le L(s+J)+N$ eventually, also with $F$ in place of $J$ under the width condition.

For wide operands write $M=M_0+G$ in strict order, with single-use columns in $M_0$ and rank $a$ in $G$. Moving exactly the shared columns gives $a\le F$. Chronological greedy pivots span every prefix. At a pivot's first use introduce $y_j=g_jz$ with only earlier trace coordinates on the right. Run the ordinary forest on $N+a$ formal variables, maintaining a surviving original graph point. A zero pin is made through an actual graph point using formulas in the already introduced coordinates. If no graph zero exists, replace the product by its transmitted side on the formal flat. Off the graph this can change values.

For a formal solution of the final graph equations, earlier correct products force every already introduced $y_j$ to be correct. Locality carries the pins up to this step to the original graph extension. Consequently a bypass is valid at this point too. Induction gives the entire original trace and uniqueness. Conversely a surviving graph point satisfies the formal recurrence and equations. `graph_equivalence` performs this induction with the local step and prefix hypotheses explicit. Projection is injective on the common flat. The graph equations and pinned readout now give
\[
 N+a\le \lfloor(s+\lfloor s/p\rfloor)/2\rfloor+k-1+(a+1)W_D(k-1).
\]
At $K=3$ this gives $5(N+a)\le3s+5(k-1+(a+1)W_4(k-1))$. For each fixed $K$, $W_{K+1}(k-1)=O_K((1+\log N)^K)$. Thus $a\le N^{1-\xi}$ with fixed $\xi>0$ supplies the vanishing-error input to `uniform_correction`. The conversion of a concrete matrix and restricted circuit to all the formal data is a paper step.

### Boundaries of the restriction

For $1\cdot\sum_{i=1}^b x_i y_i$ the polar pairing sends $(u,v)$ to the functional $(x,y)\mapsto u\cdot y+v\cdot x$. Testing individual coordinates shows injectivity. Any projected direction space where the function is affine is isotropic and maps into its own annihilator. Its dimension is at most $b$. Pinning all $x_i$ attains that cost. The charge $b-1$ for $b\ge2$ together with $b+1$ vertices pays it exactly.

In the four-product example let $A=a_1b_1$, $B=a_2b_2$, $C=(A+a_3)(B+b_3)$ and $D'=(C+a_4)(A+B+b_4)$. All forms are fresh. Three pins make the first three products affine, leaving the fourth quadratic. For the converse fix a $d$-flat, $L=2^d$, and choose forms uniformly. Restriction preserves uniformity by extension of a basis. Each initial wedge vanishes on $3L-2$ ordered linear pairs and has at most six preimages at a nonzero value. A nonzero quadratic coefficient at $ij$ forces each remaining coordinate of a linear perturbation from its $i,j$ entries, giving at most four successful perturbations. Disjoint nonzero planes give a quartic term. For a fixed plane, intersecting planes can be specified by one of three nonzero vectors and a coset modulo that vector, giving at most $3L/2$ choices.

| Wedges | Bound for successful blocks |
| --- | --- |
| Both zero | $(9/L^2)(3/L+4/L)$ |
| Exactly one zero | $(6/L)(4/L)^2$ |
| Equal and nonzero | $(6/L^2)(4/L)$ |
| Distinct and meeting | $(9/L)(4/L)^2$ |

These conditional counts sum to $327/L^3<512/L^3$. `simultaneous_blocks` takes the four integer bounds as hypotheses and proves the finite existence conclusion for the displayed gates. With $b=\lfloor(d+1)N/(3d-9)\rfloor+1$ independent blocks and $d>3$, the union over at most $2^{(d+1)N}$ charts misses some coefficient list. The product count obeys $12b\le4N+12+\lfloor48N/(3d-9)\rfloor$. Conversely $3b\le N-d$ permits collapse. This gives the $4N/3$ boundary for this family as $d\to\infty$, $d=o(N)$. It concerns all intermediate gates. A higher degree or final cancellation can remove the obstruction.

**P3-2.** Enumeration modulo affine output shifts gives 1,308,491,776 successful three-flat choices out of $2^{32}$ and 38,583,402,496 four-flat choices out of $2^{40}$. The scaled ratios are $9983/64<512$ and $9199/64<512$. Only the second threshold excludes probability one. Lean checks the rational conversions, while the independent replay computes the numerators.

## 2. Exact translated counting

### Base counters

Solve affine constraints including multiplicities. With a cross term $uv+uA+vB+C$ the sum over $u,v$ is $2(-1)^{C+AB}$. An isolated term $uA+C$ gives $2[A=0](-1)^C$. Alternatively insert tests by character orthogonality. For one product graph, the cleared Fourier coefficients are $2[a=b=0]$ at $l=0$ and $(-1)^{ab}$ at $l=1$. Each graph costs a denominator four. After summing the $v$ free bits, only homogeneous zero-frequency combinations survive. The normalization in `system_walsh` is $2^v/4^m$, including $v<2m$.

For stacked rank $D$ there are at most $3m-D$ dual dimensions. The Track 114 leaves of the master include the five-argument unary identity, three-call reduction by four weights, the binary and rank-three branching losses, and the radical restriction. In particular $h$ transferred quadratic terms cost at most $2h$ radical codimension. For $d\le2m'$ remaining arguments of rank $t$, use the smallest of $k,t,d-t+2h$. The resulting bound is $(31581m-8371D)/20000$. All numerical comparisons for the child costs use integer powers, including $3^{8549}<2^{13552}$. At raw operand rank $r$, $D=m+r$ and enumeration costs $r$. Their crossing gives $\gamma_1=23210/28371$.

For cyclic systems the low-rank primal measure is $v_0D+(1-2v_0)m$ with $v_0=1101/5000$. The plane exception reduces to forbidden pairs. The primal split loses one or two dimensions and the reciprocal expansion enumerates the residual $2t-d$ dimensions. The Fibonacci price $2777/4000$ satisfies $(2777/4000)(1+2v_0)\le1$. At $D/m=399/250$ the primal and dual prices are exactly 0.9110392 and 0.9110442. Both are below $\gamma_c=0.91105$. Empty systems use direct affine summation.

### Two character families

For a flipped raw first operand let $E$ be the strict propagation matrix. It has $\ell$ live rows and $b=m-\ell$ zero rows. Require $\alpha_i=1$ only on live rows. Introduce $a,h$ for $Rz^0=Y(x)$ and $R(z^0+z^1)=w$. For $f$ checks in each family divide by $2^{2f}$ and retain the phase $a\cdot Y+h\cdot w$. Absorb $R^T(a+h),R^Th$ into the two readouts $c,d$. Back substitution gives
\[
 t=c+d+E^Tp,\qquad l=d+E^Tv,\qquad
 p_i=t_i A_i+\alpha_i l_i,\qquad v_i=l_i(A_i+\alpha_i).
\]
The change in phase is $p_iB_i+\beta_i v_i$. The unique reverse solution projects to a unique guess for all of $t$ and just the live part of $l$. Zero rows send nothing backward. Recover their missing $l_i$ by the second equation. Their phase can still be quadratic. Both characters remain variables inside this elimination. If one dropped the dead *columns* of $t$ as well, a cubic expression could remain.

In the scan enumerate only $a$ and branch on $p_i$ at live rows. Since $v_i=p_i(A_i+1)$ there, each new test and propagation is affine. With a formal fresh bit for each live $A_i$, a prefix with $F_0$ forced tests has dimension $f+F_0$. Each of the $U$ tests with $t_i=p_i=0$ leaves its bit free, so $U\le f+F_0$. Summing $(2/\phi)^z\phi^{F_0-U}$ over prefixes of depth $d$ gives at most $2^d$ by the one- or two-child inequality, with $\phi=161804/100000$. Since $\phi^{4000}<2^{2777}$, the positive moment exponent including $a$ is $X=\ell+(1+2777/4000)f$ at full depth.

Let $\sigma=1223/4000$, $q$ be the live projection rank of the stacked rows, and $j$ the loss, so $0\le j\le b$. Use $(A,L)=(13/4,5871/10000)$ or $(18/5,5522/10000)$ at $f=0$. Raising the upper estimates $50220/100000$ and $46630/100000$ to the cleared denominators certifies $1+2^{-A\sigma}<2^L$ in the two cases. Information coordinates bound the negative moment by exponent $V=\ell+f-q+qL$. For $2q+j>\ell+f$, Hölder gives $(AX+V)/(1+A)$.

Otherwise let $Y=q+j+qL$ and $M=\lceil(X-Y)/((1+A)\sigma)\rceil$. The rare joint patterns with $z<M$ cost at most $Y+A\sigma M$ including failed candidates. Keep scanned prefixes only if their current zeros plus remaining live rows reach $M$. The positive moment pays at most $X-\sigma M$ at each retained level. When $M>\ell$ the scan is empty. Otherwise this budget covers starting $2^f$ characters. The ceiling costs at most $A\sigma$ in the exponent. The two bounds meet at $2q+j=\ell+f$. For $j>\ell+f$ use $q\ge0$ on the full-scan side. The exact slacks are
\[
 (1-L)/(2(1+A))-\epsilon=11/1700000,\qquad
 \nu-(1-\epsilon+13\cdot2777/(17\cdot4000))=143/212500
\]
for $\epsilon=4857/100000$, $\nu=1483/1000$. Put $\lambda=1-2\epsilon$. The resulting price is $(1-\epsilon)m+\nu f-\lambda b$, apart from the constant for rounding. At zero checks one may replace $\epsilon$ throughout by $2239/46000$, giving at most $43761m/46000$.

**P3-1.** The frozen code returns early on `cut > l` before its ordinary work assertion. The independent implementation accounts for the mask patterns whether or not the scan starts. Its unconditional check bounds attempted patterns and distinct live prefixes by $2^{\lceil\mathrm{bill}\rceil+3}$. All 300 calls check work, including 141 guess-only cases.

### Unrestricted histories

Test operand differences in the quotient by fresh tests and inactive unit rows. Swap or shear to put a known difference first when possible. A first success leaves the other difference unread. Two failures append an inactive unit. Under the auxiliary law a fresh difference is fair, and an active output appends a fair bit. Every history with $f$ fresh reads and $u$ inactive gates has mass $2^{-f}$ and difference dimension $s-u-f$. This law is used for accounting. Real trace differences need not be uniform.

One route enumerates fixed differences and linearizes each active pair via `active_pin`. It leaves the $u$ inactive equations to the cyclic counter. The other route introduces $y=Rz^0$, substitutes both known operands, and pins one operand per inactive product. Test the original two parity families at the end. Every actual pair has unique $y$ and pins. Conversely these tests reconstruct both traces because the original program is triangular. Replacing both known operands gives at least $b$ zero rows, counting only active gates whose two rows are known at local completion. The two prices are
\[
 H'=s-f-\delta u,\quad L'=u+(1-\epsilon)(s-u)+\nu f-\lambda b,
 \qquad\delta=1779/20000.
\]

Interpolate the cheaper price with $\mu=1237/200000$. After extracting $2^{(1-\epsilon\mu)s}$ the expectation has factors
\[
 B=2^{(1+\nu)\mu},\quad Z=2^{-\delta+(\delta+\epsilon)\mu},\quad T=2^{-\lambda\mu}.
\]
A rank-two gate branches with probabilities $1/2,1/4,1/4$. The first success uses one test. Failure followed by success uses two tests and earns $T$. Two failures earn $Z$. Integer powers at the intermediate exponents $61/3972,-305/3462,-12/2149$ give strict upper bounds $(1010702,940762,996137)/10^6$. With those rational endpoints,
\[
 B(1+Z)/2=490383008731/500000000000,\qquad
 B/2+B^2(T+Z)/4=999995556167383699/10^{18}.
\]
Both are below one. Replacing the second-success discount by one fails this test. The schedule induction permits forgetting other savings. Thus for every $s\ge0$ the sum of the leaf bills is bounded by $2^{\gamma s}$ with
\[
 \gamma=1-\frac{4857}{100000}\frac{1237}{200000}=\frac{19993991891}{20000000000}.
\]
Depth pays for internal nodes. A depth-first implementation stores polynomially many matrices, counters and masks. Common dyadic denominators and the number of summands add polynomially many bits. These machine and space estimates accompany the finite tree theorem.

### Conditional transfer

**P3-4.** The unary hierarchy and model simulation inputs are [Williams, Theorems 2.1–2.2](https://people.csail.mit.edu/rrw/improved-algs-lbs2.pdf#page=8), printed page 7, PDF page 8. The projected verifier input is [Ben-Sasson and Viola, Theorem 1.1](https://eccc.weizmann.ac.il/report/2014/017/download/#page=3). Choose the hard unary language and encode accepting computations in padded width $N=m+O(\log m)$. Route projected addresses by successive overwrites. Pin the old and new source bits per transition, obtaining translated pair pieces with their actual probabilities. For literal falsities $u,v,w$ and auxiliary $z$, the integer charge $uv-2uz-2vz+3z+zw$ dominates $uvw$ and meets it at $z=uv$. Decompose products using $2ab=a+b-(a\oplus b)$. Endpoint disagreement costs and the reference-bit inequality preserve soundness on arbitrary guessed words.

The lexicographically first honest all-seeds proof and its auxiliaries on YES lengths, with zeros elsewhere, form the canonical language supplied in $\mathbf E^{\mathbf{NP}}$. Prefix extension with an NP oracle accounts for the paper construction. Guess one bounded description and use it for every term. A score below $1/4$ separates honest zero from the NO lower bound $1/2$. For each real $0\le c<1/\gamma$ choose a slightly larger rational below the same cutoff. The floor budget and padding leave linear slack on every guess, enough to fit the forbidden unary clock. Eventual agreement contradicts the hierarchy even with finite exceptions. This gives the conditional exclusion from $\mathrm{MC}(\lfloor cN\rfloor)$ up to $20000000000/19993991891$. `interface_instance` realizes the abstract inputs with a one-description family, alternate YES lengths and a fast class containing the empty language. It tests nonvacuity of the interface only.

## 3. Additive counting

For each label $u$, record counts $n_0,n_1$ and choose the more frequent bit, breaking ties toward zero. No decoder can pay less than $\min(n_0,n_1)$ at that label. On any common seed, the disagreement indicator can change only where at least one predictor errs. Summing absolute errors gives the two separate marginal errors, also for unequal images. For a uniform translation the errors coincide and the bound becomes $2\eta$. A toggle with no observations attains it.

Inverse Walsh summation recovers counts and signed counts. Their half-sum and half-difference give the two histograms. For $d$ observations from $k$ prefix products the joint histogram has $2d$ label bits and two prefixes. Tables cost exponent $\max(\gamma_1s+d,2\gamma_1k+2d)$. Streaming all joint labels and recomputing their bins costs $\max(\gamma_1s+3d,2\gamma_1k+4d)$ and polynomial space. This is below $0.92s$ for $s>0$, $d\le s/30$, $k\le2s/5$. In
\[
 F=x_1x_2x_3+\prod_{i=1}^{89}y_i
\]
the three raw bits suffice. The two products in the first monomial and 88 in the second give $s=90$, $k=0$, $d=3$. At every label exactly the all-one suffix disagrees, so $\eta=2^{-89}$. The certificate can fail on other inputs.

### Sign tests and individual coefficients

Set $P=l+\sum_i\prod_jx_{ij}$ on $b$ disjoint blocks of width $k\ge2$. The toggle program $tP$ has influence $1/2$ under uniform sampling and zero conditioned on $P=0$. The balancing bit $l$ makes the conditioned density $1+(-1)^P$. For a lower-degree sign test the expectation change is therefore the mean sign of $P+Q$. One additive difference squares the bias after averaging. Apply Jensen on prior directions at each repetition. The $k$-fold difference is the parity over the direction cube. Lower degrees vanish by parity.

For a block monomial the affine map from direction choices hits the all-one point exactly once when the direction matrix is invertible. Otherwise a nonzero kernel vector pairs off the preimages. This is precisely the binary determinant test. Counting independent columns gives $p=\prod_{j=1}^k(1-2^{-j})$. Grouping directions into independent blocks, the $2^k$-th power of the bias is at most $(1-2p)^b$. The formal statement uses the equivalent product indexed by $i=0,\ldots,k-1$ and takes the block-coordinate equivalence as input. The first factor and a union bound on the remaining deficits give $p\ge1/4$, while the first two factors give $p\le3/8$.

**P2-1.** At degree $k$ the phase of $P$ achieves **sign-expectation gap one**. On the minimal $k=2,b=1$ instance, $P=l+x_1x_2$. There are 16 points including the toggle. The conditioned law gives mass $1/8$ to the eight zeros and zero elsewhere. Its total variation distance from uniform is $1/2$. The phase has means one and zero under these laws. `minimal_sampler` and `sign_gap_tv` check the exact sums. There is no disjoint-support conclusion.

For $u\cdot v+a\cdot w+ct$, orthogonality in $w,t$ hides all individual coefficients outside slice $(a,c)$. Summing over $v$ on the slice leaves normalized magnitude $2^{-b}$ with sign $(-1)^{\xi\cdot\zeta}$. On a deterministic all-zero transcript shorter than $2^h$, some label $a$ never occurs. Induction reproduces the transcript for both toggles at that label. The same output has error at least $1/2$ on one. Testing a fixed first-frequency pair for each zero-toggle slice suffices on this family. Truncating the autocorrelation at $K$ nonzero terms loses $1-K/2^{2b}$. These conclusions concern the specified oracles and distributional promises.

## 4. Aggregate verification

After removing loops and constants, symmetrize every translated sign term by sharing its weight between its endpoints. For an affine image of dimension $d$ the uniform-address multiplier is $2^{N-d}$, including singular parametrizations. Let $M_{y,y+\Delta}=W_\Delta(y)$ over the rationals. Allow complete signed cancellation before measuring support. A basis chosen from actual rows has $R$ elements. If every basis row vanishes at an address, their entire span does. By symmetry, the union of their supports covers every nonzero row. Each has support at most the number $D$ of shifts. Hence $R\le L\le DR$.

On a prefix cylinder sum all squared surviving weights. Expanding each square counts affine intersections with rational coefficients. Strict positivity detects a surviving address, including after opposing terms cancel. Descend only into positive cylinders, allowing a cap on addresses. Sorted guessed bits must agree across every repeated request. `adaptive_extension` constructs a single word reproducing the successive states. If every sufficiently large YES length had an accepting transcript with each $R\le 2^m/m^B$, the capped simulation would fit the forbidden clock for sufficiently large $B$. This needs the stated soundness for every word and polynomial overhead for the joins.

### Conditioned influence recovery

A random linear hash row halves the number of colliding shift pairs in expectation. Choose each bit by conditional expectation. An unassigned nonzero coordinate makes the parity fair. Repeating until the integer count vanishes takes logarithmically many rows. Modulate the queried word by hash characters and average with the target character. Orthogonality isolates one channel.

Write the target edge as $(u,0),(u,1)$. For a piece $P_j$ flip only the second endpoint when the representative $(u,0)$ lies in $P_j$. Half the original-minus-flipped score inserts that indicator for either orientation. Summing against the coefficients inserts $W(u,0)$ again, giving $W^2$. A conjunction of the affine tests and the tag costs at most codimension plus one products. Divide by $\beta=\mathbb E W^2>0$. Precision $\alpha$ loses at most $\alpha\sum_j |a_j|/\beta$.

If $\mathbb E W^4\le P\beta^2$, then $D_0=W^2/\beta-1$ has zero mean and second moment at most $P-1$. At each step a translate exists with nonpositive inner product against the accumulated sum, since averaging translations gives zero. Products of at most four indicators give conditional averages by affine elimination. Choose each successive translation bit to minimize that average. After $m'$ calls the squared error against every sign is bounded by $(P-1)/m'$. Convert the sign mean to influence by subtracting it from one and dividing by two. Polynomial cost requires polynomial conditioning and inverse tolerance, logarithmic piece codimension, and suitable gain for approximate queries. Rank alone gives no such bound.

### Two restricted hierarchy simulations

For arbitrary affine pairs with shared row rank $h$, condition on the common linear labels. The remaining row coordinates are independent. Conditional means factor even if the endpoint images intersect. The single-counter price is $h+\gamma_1s$. Treat the following capped simulations separately.

1. **Bounded overlap.** Propose an adaptive transcript and verify the deterministic computation. Guess a consistent dictionary on small endpoint images. Off the dictionary, test every unlabeled $(D+1)$-intersection for emptiness, counting repeated endpoints separately. For each subset of at most $D$ endpoints enumerate the labels and compute the intersections. Subtract dictionary entries. Every incident endpoint contributes exactly one part. For a list $S$ subtract the exact counts of strict supersets in descending order, including the empty cell at the last step. Independently selecting the prescribed number of ones in each disjoint cell realizes all counts. Merge them with the dictionary to compute the conditional means and check each proposed scalar.
2. **Bounded local interaction.** Require nonnegative local quadratic penalties on every Boolean slot assignment, even assignments impossible because addresses coincide. With seed length at most $m+O(\log m)$, the shared-rank inequality excludes two adjacent large slots under the low cap. Each neighbor of a large slot then has rank at most $h_*+O(\log m)$. Joint neighbor rank is at most $Dh_*+O_D(\log m)$. After fixing the small slots the independent minimum is $a+\sum_i\min(0,c_i)$. It is nonnegative. A zero total forces every local minimum to vanish and every nontied slot to realize its prescribed bit. Enumerating joint neighbor labels identifies the corresponding cosets. For two lists with directions $U,V$, intersection is equality of syndromes modulo $U+V$. Compare opposite prescriptions in sorted buckets, including within-list pairs and the zero-direction dictionary. Conflict freedom gives a simultaneous word. Ties require no assignment.

For perfect Boolean pair predicates the Cartesian support on each label permits two nonempty sets of bits whose entire product passes. Opposite singleton demands use the same conflict check. This case has no seed-width constraint.

Sort polynomial-bit keys by repeated stable partitions and merge by scans. For fixed $D$ there are only polynomially many choices of endpoints and at most $2^D$ proper-subset updates per cell. This gives polynomial overhead per entry, with no all-pairs scan of exponential lists. `multitape_cutoff` absorbs $m^p(1+2^a+2^b)$ into $2^{m-\lceil\log m\rceil}$ when the dictionary and label exponents each reserve $(p+3)\lceil\log m\rceil$. The machine implementation and inclusion in the fast class are inputs. Under them `capped_rank` forces $Dh_*>m-O(\log m)$ infinitely often on every accepting path satisfying the stated model. Use $D=1$ for the perfect-pair simulation. The unrestricted signed, high-overlap case remains open.

### Splices and admissibility

For each diagonal fix one accepting witness, guesses and a rectangle covering it in the exact allowed relation. Log full and second-region counts on both marginals of each conditional term. Equal records allow the second region of another diagonal to be substituted. Rectangle membership preserves admissibility. Induction on the complete adaptive state reproduces all steps and forces the diagonals equal. The resulting injection gives
\[
 |\mathcal C| \le 2^{b_*}K(2^N+1)^{4qp2^{h_*}}.
\]
A separated certificate is exactly a rectangle interface. A $t$-bit syndrome uses at most $2^t$ rectangles. Equality on a finite codebook needs one per element. Syntactically forbidding the tag coefficient at every raw read makes both slices identical by induction through sums and products. Conversely any permitted tag-free program can be used for both slices. The Lean syntax allows an arbitrary base function as a leaf. The single-point constant-zero and constant-one witness uses only affine constants and therefore also works in the budgeted syntax. Its mixed splice fails. This trusted restriction changes the soundness domain and supplies no hard-language proof compiler.

## Replay accounting

**P3-3.** The frozen test uses **one simulator for two constructions**. Of 2,294 structural calls, 1,202 are ordinary and 1,092 use correction. There are 373 seal bypasses and 78 graph-only ordinary bypasses. The 21,381 descriptions audited per history comprise the empty case, 4,096 one-gate descriptions, 16,384 two-gate descriptions and 900 further descriptions. Their comparison lists contain **28,914 history leaves**. Another 400 random descriptions receive the ordinary final-answer check. The independent 288-description replay is separate. It recomputes both leaf reductions and direct traces. None of these finite runs establishes an asymptotic machine bound.
