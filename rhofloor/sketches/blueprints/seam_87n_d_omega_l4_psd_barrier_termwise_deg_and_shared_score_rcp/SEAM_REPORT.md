# Seam 87N · Heat compression, fractional roots and joint sections

Real PSD order is minimum factor size in a trace-of-product representation with PSD factors. Errors are entrywise relative. Logs are binary. Asymptotic parameters are sufficiently large.

## 1. Compression alone can lose an exponential dimension factor

Use uniform bits, with characters χ_A the products of signs (−1)^{x_i} over i in A. They are orthonormal by independence and complete by counting. Degree is maximum support size in this basis. Heat P_t flips bits independently with probability (1−exp(−t))/2, hence scales level j by exp(−jt). Say Z has positive compression through D if E UᵀZU ≥ 0 for all vector polynomials through D. This is preserved by any average of translations since translating U preserves degree.

Take h disjoint blocks B_i of m bits each, r=2^h, and on indices a in the h-bit cube write X_i for permutation by flipping coordinate i. Set
$$Z=I-(2/h)\sum_i \chi_{B_i}X_i,\qquad D=\lfloor hm/128\rfloor.$$
Norm is ≤3 by triangle inequality. Z averages PSD factors I+σX_i times densities 1−2σχ_{B_i} over uniform i and sign σ. The factors average to I by symmetry and are PSD by involution. Densities integrate to one and are positive on squares below root degree m/2 since these miss level m.

**Claim.** Compression is positive through D, but at every point after heat time 1/(4m) there is a unit direction with value below −1/2. In fact exponentially many eigenvalues are below −1/5.

In the Fourier expansion on the input, the summands in the adjacency operator connect pairs (A,a) to (A symmetric difference B_i, a with bit i flipped). Thus A symmetric difference the union of blocks selected by a is constant along each component. For fixed invariant, the constraint |A|≤D confines a to distance at most 2D/m from a fixed center, choosing the smaller of the two contributions on each block (every deviation costs at least m/2). For vectors supported on this ball the undirected adjacency form is at most
$$2\sqrt{h(2D/m)}\,\|u\|^2$$
by orienting outward, applying Cauchy to the two endpoint lists, with at most h outward and 2D/m inward occurrences per vertex. This proves compression, even with margin 1/2. Pointwise the index characters simultaneously diagonalize all X_i with all possible sign patterns. Choose the matching signs, or mismatch at most h/16 of them. The eigenvalues are 1−2 exp(−1/4)(1−2j/h) at j mismatches. Use exp(−1/4)>3/4 and choose arbitrary mismatches among the first floor(h/16) coordinates. The matching rank-one projector is a PSD row test of trace one witnessing the negative pairing.

Even a general randomized input change flipping at most h/10 bits in expectation under uniform starting input leaves average pairing at most −3/5 with the original matching projectors. Each changed bit can spoil at most one block sign. Thus compression, degree and norm alone cannot suffice at D=o(m log r), even for commuting matrices. The ensemble here lacks the dispersed supports used next.

## 2. A rank barrier even for structured families of subsets

Let ℒ=log r tend to infinity. Consider an arbitrary law on m-subsets S of a finite universe, m≥2, and integer s≤m/2. Assume for fixed c,c₀>0
$$D\ge c_0mℒ,\qquad \Pr(|S\cap W|>s)\le 2^{-cℒ}\quad (|W|\le D). \tag{1}$$
The second condition is exactly uniform squared Fourier loss at most that much when discarding monomials hitting S more than s times from degree-D polynomials of squared norm one. This follows by orthogonality and testing single characters.

**Theorem.** The span of xxᵀ for support indicators x has dimension d=Ω(ℒ⁴/log² ℒ). This lower bounds ordinary rank for any genuine quadratic in the dot product against ternary rows from {0,1,2}, by interpolating quadratic coefficients one variable at a time.

Suppose d≤ℒ⁴, else done. At most md coordinates occur by taking d basis tensors. Let P be orthogonal projection in the Frobenius inner product onto the tensor span, E_ij the coordinate units. The leverages ‖PE_ij‖² sum to d by expanding in an orthonormal basis, and are symmetric in i,j since the span consists of symmetric matrices. Mark pairs with leverage above λ=64d/D² as heavy, the others light. There are at most D²/64 heavy ordered pairs. The hubs H with more than D/4 heavy neighbors number at most D/16. Write L for the zero-one light mask and N_i for heavy neighbors.

Fix a support x. For random z, except with probability O(d 2^{-cℒ}), at most m/16 nonhub positions i of z satisfy
$$|z\cap(x\cup H\cup N_i)|>s.$$
Here and below identify indicators with sets. For each nonhub the tested set has size ≤D by (1) for large ℒ, so the expected number is at most md 2^{-cℒ}, and use Markov. Also |z∩(x∪H)|≤s except with probability 2^{-cℒ}. Consequently among positions of z outside x there are at least (m−s−m/16)(m−s) light ordered pairs, by counting partners for each good nonhub outside x.

Choose k=floor(κℒ/log ℒ) for small fixed κ>0. For each x take two independent samples of k indices each with replacement uniformly from x. Denote their count vectors scaled by m/k by y,y'. Use ⊙ for entrywise multiplication. Then
$$\mathbb E\|P[L\odot (x-y)(x-y')^T]\|^2\le \lambda m^4/k^2.$$
Indeed the second moment matrix of x−y is (m diag(x)−xxᵀ)/k, bounded by (m/k)diag(x). Apply this bound successively in both variables to each scalar coordinate of the projected tensor and sum over the m² possible pairs. Further, with probability tending to one,
$$\sum_{i\in x}|[L(x-y')]_i|+\sum_{i\in x}|[L^T(x-y)]_i|\le m^2/64.$$
Each absolute summand has mean at most m/√k by variance. If λ≤k²/(10^6 m²), Markov ensures probability at least 3/4 of both this display and projected norm ≤m/64. Call such samples good.

Generate the samples by 2k public independent streams of uniform indices in the union of all supports. In each take the first index belonging to x. Each stream succeeds within 16kd trials except with probability ≤exp(−16k), since x occupies at least 1/d. Thus some fixed streams give good encodings of total x-mass at least 1/2, each code just the list of hit times. There are at most (16kd)^{2k} codes, below 2^{cℒ/2} choosing κ small. Choose one class of mass at least 2^{-1−cℒ/2}, fix x in it and take z in the same class satisfying the two neighborhood conclusions above, possible by the exceptional probability bound.

Both have the same y,y', supported inside x∩z. Put b=z outside x as an indicator. Pair the good projected tensor for z with xxᵀ, which drops the projection. Its value is
$$(z-y-b)^T L(z-y'-b).$$
The constant term in b has modulus at most m²/64 by pairing with zzᵀ (both test tensors have norm m). The linear terms together cost at most m²/64 by goodness for z. The quadratic term is at least 7m²/32 by the light pair count. This contradicts the m²/64 bound from pairing with xxᵀ. Hence λ>k²/(10^6 m²), proving the theorem.

## 3. What the barriers leave

For odd m let w be weight on S and take f=1+C((w−m/2)²−1/4), C>4. For any signed functional integrating constants correctly and evaluating weight polynomials through degree two at m/2,
$$\Lambda(P_t f)=1-C/4+C(1-e^{-2t})m/4.$$
Expand the square of the sum of signs into constant and level two. Negativity thus requires t=O(1/m), since 1−exp(−2t) is increasing and at least t for small t. A bound r exp(−O(Dt)) needs D=Ω(mℒ) to be small. Thus (1) bars any power gain by compressing only the quadratic span. These arguments give no improvement over the exponent 1/4.

## 4. Fractional roots at degenerate zero sets

For any fixed nonzero real polynomial F in finitely many variables write
$$F(t)=\sum_{a\in A} c_a t^a,\qquad G(t)=\sum_{a\in A}|t^a|$$
using exactly its nonzero terms. If F≥cG for some c>0 everywhere then **F(x−y) has bounded PSD order at each fixed positive relative tolerance**, uniformly over finite point sets. Ordinary rank is bounded by expanding the polynomial. The same holds after any fixed linear substitution. There is no smoothness or equal-degree condition on the vanishing directions.

The criterion itself is exact for termwise domination. For every vector u keep the terms maximizing a·u, including all terms when u=0. Each such sum must be strictly positive wherever all coordinates are nonzero, by substituting t_i exp(λu_i), dividing by the largest exponential and sending λ to infinity. Conversely if domination fails, by continuity take nonzero coordinates, fixed signs and a sequence with F/G tending to a nonpositive limit. Pass to a subsequence where all p_a=|t^a|/G converge. Choose b with positive limiting mass. For all surviving a, (a−b) dotted with the vector of natural logs of absolute coordinates converges. The projection of this vector on the span of these differences converges to w by solving in a basis. On the orthogonal remainder every nonsurviving difference has dot product tending to minus infinity. Thus a sufficiently late remainder exposes exactly the surviving terms. Their limiting ratios are exp((a−b)·w), contradicting positivity at the chosen signs times exp(w).

**Simplex lemma.** On the closed probability simplex in p, a continuous function vanishing whenever its positive coordinates fail to cover a prescribed set of variables (a covers i if a_i>0) is uniformly approximable by linear combinations of
$$\prod p_a^{b_a},\qquad b_a\ge0,\quad \sum b_a=1/2,$$
with positive exponents covering the prescribed set. Use 0⁰=1.

Process faces in increasing dimension. On a face with index set I covering the prescription, products with positive exponents exactly on I vanish on all faces already processed. They approximate any continuous function on this face zero on its boundary. For a singleton this is immediate. Otherwise use coordinates z_i=ln(p_i/p_last) for all but one index of I on the interior, bijective onto Euclidean space by normalizing exponentials. Put W equal to the product with equal exponents 1/(2|I|). It decays at least exponentially in max |z_i| since some coordinate is at most exp(−max |z_i|).

The complex uniform closure of the linear span contains W exp(iξ·z) for every real ξ. Indeed for t=ξ·z, W exp(ut) lies in the span for small real u by shifting exponents. All derivatives at zero lie in the closure by finite differences. The Taylor series and all its derivatives converge uniformly after multiplication by W for complex steps of sufficiently small fixed radius around any purely imaginary center. To see this choose ρ>0 with W exp(2ρ|t|) bounded and dominate the tails for steps ≤ρ by geometric decay times a polynomial in the index using the exponential series. Propagate the derivatives in finitely many such steps to u=i. Cut a boundary-zero target off outside a large box in z with arbitrarily small uniform loss. Divide the compactly supported result by W and periodize on a much larger box. Multiplication back by W makes the repeated copies arbitrarily small. A continuous periodic function admits uniform trigonometric approximation by convolution in each angle with
$$N^{-1}\left|\sum_{j=0}^{N-1}e^{ijθ}\right|^2$$
against normalized angle measure. The integral is one by orthogonality and mass outside any neighborhood of zero tends to zero by geometric summation, so uniform continuity suffices. Take real parts. This proves the face assertion. At each step if boundary error is ≤δ, clip the real residual toward zero by δ (subtract its truncation to [−δ,δ]) to obtain a boundary-zero function. Approximate this to an additional arbitrarily small error. Noncovering faces stay zero throughout, proving the lemma after finitely many steps.

Apply it to the sign-character coefficients of
$$\sqrt{\max(0,\sum c_a p_a σ^a)},\qquad σ_i=\pm1.$$
A coefficient for a product of signs vanishes if any required variable is uncovered, by averaging that sign. Character inversion follows from orthogonality. Multiplying back by √G therefore approximates √F to arbitrarily small error times √G by sums of products of univariate powers |t_i|^β with optional sign only at positive β. Each product has magnitude at most √G since it came from a normalized product bounded by one. This also holds at zeros by continuity.

**Univariate construction.** Each |t|^β with or without sign, β>0, at t=x−y admits bounded ordinary rank approximation to error η|t|^β for every η>0. Write it as
$$\sum_{j\in\mathbb Z}2^{jβ}B(2^{-j}t)$$
where B is the function multiplied by χ(|t|)−χ(2|t|), χ one through one and falling linearly to zero at two, then zero. This telescopes. Periodize B at large period P>8. The copies cost O(P^{-β})|t|^β by summing over 2^j≤2|t|/P. With u=2πt/P divide the periodic function by
$$(2-2\cos u)^M$$
and additionally in the odd case by sin(2u)−2sin u, setting the quotient zero near zeros of the divisors. It is continuous even by the support, so approximate by a cosine polynomial to error ν as above. Restore divisors. For integer M>β this costs O(ν)min(1,|t|^{2M}) before scaling, O(ν)|t|^β after summing by splitting at 2^j=|t|.

Each restored term expands into products of p>β increments exp(iλt)−1 with frequencies summing to zero. Use opposite increments for 2−2cos u and replace cos(ku) by one minus half the corresponding paired product. The triple with angles u,u,−2u gives 2i(2sin u−sin(2u)) by expansion. Thus a scaled product is the product of
$$d_{ji}=2^{jγ}(\exp(i2^{-j}λ_i x)-\exp(i2^{-j}λ_i y)),\qquad γ=β/p,$$
since column phases cancel. For t nonzero and J=floor(log |t|), bounding differences by two and by phase distance gives
$$|d_{ji}|\le C|t|^γ 2^{-\min(γ,1-γ)|j-J|}.$$
Replace the sum of products by the sum over residues modulo H of products of the separate sums in that residue. Each separate sum has rank at most two by subtracting one on both sides for absolute convergence. Each extra tuple has some index at distance ≥H/2 from J. Geometric summation makes the total extra error o(1)|t|^β as H grows. Coincidences give zero. Choose P, then ν, then H, taking real parts at most doubling ranks.

Entrywise products multiply rank bounds by expansion. Telescoping the product errors now approximates the full root to arbitrary error times √G, enough by domination. Square the separated approximation u_xᵀv_y using outer products as PSD factors.

For example with a,b,c,w real, take
$$F=a^4b^2+a^2b^4+c^6-(3-\delta)a^2b^2c^2,\quad 0<\delta<3.$$
The first three terms sum to at least three times the mixed monomial by factoring the sum of three cubes minus three times the product of their nonnegative cube roots. Thus domination holds. On the sphere the zero planes c=ab=0 intersect along the w axis, and the order there is six, impossible for comparability to squared smooth defining functions of full row rank (a nonzero derivative gives order two along a tangent). Even polynomial SOS fails. Restrict w=0. Extreme homogeneous degrees of squared roots cannot cancel, forcing cubics. Pure powers kill a³,b³, then a⁴c²,b⁴c² kill a²c,b²c, then a²c⁴,b²c⁴ kill ac²,bc². The mixed coefficient could only be nonnegative. General cancellation zeros beyond the criterion remain open here.

## 5. Selector parity with a common space of Bob scores

Fix integers H,L≥4, constants a,b≥1 and g≥2 with
$$48a+16b+g+4<H.$$
For large powers of two v and 1≤k≤v use a loopless multigraph on v vertices with K≤16v labeled edges, degree at most 32 and at least j exits from every set of j≤v/2 vertices. Indeed take 16 independent uniform permutations as undirected edges and drop loops. A bad set has at least 15j internal images. Sampling without replacement and union bounding costs per size at most
$$\binom vj\binom{16j}j(j/v)^{15j}\le[16e^2(j/v)^{14}]^j$$
using j!≥(j/e)^j by integrating ln. The geometric sum is below one. The graph is connected. After ≤2τ deletions of edges, τ=floor(v/16), a component exceeds half, called the giant. Otherwise summing original exits gives at least v against at most 4τ.

Each edge carries a common linear map mod two from 2048kd Alice bits to d=(H+L+1)log v address bits, and a Bob bit per address. Output the selected bit. Require XOR of incident outputs one at a single vertex and zero elsewhere. For each incident Alice string forbid each violating pattern of selected bits by a clause. This contradicts summation and costs v times 2^{O(k log v)} clauses.

Orient a semantic DAG from contradiction to clauses. Every internal falsifier set must be covered by those of at most two children. Each internal falsifier set is defined exactly by a false DNF with ≤k Alice and ≤v Bob literals per term, and the following simultaneous conditions chosen by a local Bob message of at most v^{bv} possibilities (different maps per line).

* An arbitrary Alice filter and one unrestricted comparison h(x)≤f(y).
* Up to v comparisons with arbitrary Alice cutoffs ≤ Bob scores affine in a **common vector of at most v^g arbitrary real functions of Bob**, plus arbitrary functions on a common list of ≤v^L Bob bits per line and setting.
* Up to v ordered comparisons with arbitrary Alice cutoffs. The Bob score is computed by a finite tree with nondecreasing leaf scores from left to right. Each node chooses a child by any function of a node-specific list of at most v Bob bits.

**Theorem.** For each such graph and k there exists a common address map, fixed before the DAG is chosen, for which every such DAG has total vertex count V>v^{av} at arbitrary depth. In particular H=1023,L=4096 permits g=950 at a=b=1. There is no bound on the number of distinct cutoffs for either of two dense comparisons. This includes opposite linear faces sharing the score space on one side, with no precision restriction. More generally with L fixed and H sufficiently large the shared dimension may be a power n^{1−η} for any fixed 0<η<1, where n=Θ(v^{H+L+2}) counts input bits for fixed k.

**Restriction and simplification.** Suppose V≤2^T, T=ceil(av log v). Independently leave bits live with rates p_A=1/(256k), p=v^{-L} on the respective sides, freezing others fairly. Choose the address map so nonspanning live columns have probability ≤2^{-2d}. Indeed sum (1−p_A) raised to the weight of uᵀ times the matrix over nonzero binary u. This bounds failure by existence of an annihilator and averages below 2^d exp(−4d) for random columns. Upon spanning choose one representative per address using Alice restrictions alone.

For each DNF read all fresh bits of the first consistent term until truth or blockage, discarding contradictory terms. If any path reaches D=ceil(2T/3) choose one canonically through the crossing batch with u≥D readings. Freeze these bits to the respective terms' prescriptions. Record batch breaks, types, positions among same-type literals and path answers. Recover each charging term as first fully true since earlier conflicts persist after restoring prior path answers. The original over encoded probability ratio per reading is 2p_i/(1−p_i) for its rate. Thus failure per line costs at most
$$\sum_{u\ge D}(8kp_A/(1-p_A)+8vp/(1-p))^u=o(2^{-T})$$
since the base is below 1/16. Each sparse list retains at most Cv live bits except with probability ≤(e/(Cv))^{Cv} by union over subsets. Choose integer C>a+b+10, so this holds simultaneously with high probability.

For the ordered tests fix a line, message and row. Each cutoff accepts a suffix. At a subtree uniform for this cutoff stop. A mixed node has at most one mixed child. Follow a child forced by frozen and cached bits for free. Otherwise charge a batch reading all fresh listed bits with actual fair answers, caching across tests. Call the K selected positions self bits. Require them all live, paying p^K. Stop after crossing Bv other readings for an integer B so large that B(L−1)>a+b+16(H+1)+2. There are then Bv≤u<(B+1)v other readings. At each charge some possible child is decisive (uniform), since at least two were possible. Freeze fresh other bits to their part of such a setting. Record their list positions and actual answers. Counts of charges per test and lengths per charge take O(v) bits in unary since there are at most u+K charges.

Decode with the row through the specified charges. Earlier forced steps still go to mixed children under extra freezing. Locate the first node where all other listed bits are known and some setting of unknown self bits gives a decisive child. The charge qualifies, including a self-only batch. Restore charged other positions to live and cache actual answers there and on fresh self bits (their actual values were retained). The probability ratio including live answers is (p/(1−p))^u. Conditional on Alice restrictions the union cost is at most
$$2^{T+O(v)}v^{bv}2^{dK}p^K\sum_{u=Bv}^{(B+1)v}(2vp/(1-p))^u=o(1).$$
Each edge retains at least M=v^H addresses with high probability by mean v^{H+1} and variance at most mean. Keep that many by flags alone. By averaging fix good restrictions and discarded values so conditional ordered-test success on uniform kept colors is at least 3/4. Simulate with the original flags, including discarded live bits. There are N=M^K remaining rows.

**Joint patterns.** Across the entire DAG enumerate the affine comparisons at all rows, messages and possible retained sparse answers. These are at most m₀=Vv^{bv}vN2^{Cv} hyperplane tests on the shared vector. There are at most (m₀+1)^{⌊v^g⌋+1} attainable Boolean patterns. Indeed turn all weak tests into strict ones by a common extra coordinate shifting in favor of equality by a sufficiently small positive amount for each point. In dimension q the number of open sign regions for m tests is at most the sum of binomial coefficients through q. Adding one hyperplane splits only convex regions meeting it, bounded by the corresponding count on that hyperplane. Induct from one region at zero tests or dimension zero, ignoring constant tests. Encode subsets of size ≤q by padded lists. Thus pattern log count is O(v^{g+1} log v). We will run a separate deletion process per pattern, even though the actual pattern depends on the sampled colors.

Copy each internal vertex by false paths of its restricted DNF tree, requiring the path in its falsifier set. Root stays trivial. Below a copy branch through both child trees successively retaining copy conditions and accumulated path literals. At the end point to the corresponding false copies or clauses, omitting true paths. A covering child has false DNF, preserving coverage. Empty states may point to any clause. Total size V' is O(V 2^{3D})≤2^{3T+O(1)} by one copy path and two branching paths.

For fixed Bob call the falsifying rows a section. Within a joint pattern each internal vertex admits U≤v^{bv}2^{O(v)} fixed orders such that on success each member has the prefix through it in some order contained in the section. Specify message, sparse answers, ordered charge counts per test and concatenated answers. There are ≤K+Bv answers with counts encodable in unary. Recover the positions read **without the row** by following each tree through its specified charges ignoring cutoff stopping, following forced children and using answers whenever unforced. Put first rows meeting Alice path conditions, filter and shared tests under these data and passing ordered tests for every completion of the recorded assignments with message fixed, sorted by unrestricted Alice cutoff. Append remaining rows arbitrarily. Actual membership gives such universal passage by decisive stopping. Bob path conditions hold for that section. Give root one full order. Each vertex including leaves has at most 2^{v³} possible sections per pattern since message, sparse answers, v+1 cuts among N rows and path compatibility suffice, and clauses give rectangles.

**Sampling lemma.** A core is a partial row. On fewer than τ edges call it valid if its colors extend to edge outputs solving the equations with one charge toggled in the giant after deleting these edges. Empty is valid by setting off-tree bits zero and solving a spanning tree from leaves (the last equation follows by summing). Move a defect by flipping a path in the giant. Validity restricts by nesting of giants. A falsified clause's incident core is invalid since its vertex is isolated after deletion.

Sample kept Bob colors independently fairly before testing success or patterns. Put J=ceil(v^{g+2}), R=128KJ<v^{g+4}. Fix a core of size below τ and a distribution on extending rows with probability at most 2R^{-i} of containing any i≥1 specified additional addresses, edge labels included. Designate on each row a subrow of size below τ. Conditional on any fixed valid core colors, probability no designation is valid is at most 2^{-J}.

Indeed prescribe all h free colors on each row by moving the core defect into the giant after deleting the union of core and designation, which ensures validity of the designation. Label free addresses independently uniformly in [J]. For one label take the mass X of rows with all free addresses so labeled and matching prescriptions, divided by (2J)^{-h}. Mean is one. In the second moment incompatible pairs contribute zero, others cost (2J)^i at overlap i. Expand over subsets of the first row to get
$$\mathbb E X^2-1\le2((1+2J/R)^K-1)<1/8.$$
Thus failure costs below 1/8 by squared deviation. Some fixed labeling has sum of failure probabilities at most J/8, so at least half the labels have failure at most 1/4. They use disjoint colors, proving the bound.

**Sweep within each pattern.** Process children first. Independently per order scan rows still present at the vertex's start. Cap selections extending each size-j subset at R^{K−j}. Select unless a proper subset is saturated, then record such a core and its earlier witnesses filling the cap. After all scans here globally delete extensions of every saturated subset of size ≥τ, including full rows. Their number per size per order is at most R^j times the binomial coefficient K choose j by counting selections. Thus the deleted fraction per pattern is at most
$$V'U\sum_{j\ge τ}\binom Kj(R/M)^j\le v^{(3a+b)v-(H-g-4)τ+o(v)}=o(1).$$
Surviving records have size below τ. Uniform witnesses meet the inclusion bounds by cap ratios. Leaves delete nothing and record incident cores.

For each possible successful section choose a canonical covering order per surviving member. Fix parent, surviving member and three sections (repeat a lone child) with the parent witnesses covered by the child sections. Witnesses survived both children. Assign each to a covering child and designate its recorded child core. Without conditioning on occurrence of sections or pattern, the lemma bounds the event of valid parent core and no valid designation by 2^{-J}. Union over at most V'N2^{3v³} choices per pattern. Outside these events on success, induction from leaves excludes every valid recorded core of a surviving actual member at its processing step. But uniform global survivors in this pattern meet the inclusion bounds at empty core by density and M≥R. Their root records are fixed before coloring. The lemma forces some valid root record except with probability 2^{-J}. Even multiplying these union costs by all joint patterns gives o(1), contradicting success probability at least 3/4.

## 6. Exact cost for joint choices on opposite faces

On any fixed restricted grid above take q=v^g rounded down, P=v^{Hv/4}. There exist q pairs of dense positive integer linear scores h_i,g_i on the two bit strings. Include every equality
$$h_i-g_i=jP,\qquad |j|\le 2B,$$
as two opposite comparisons, B the total original bit count. Consider a scheme covering ≥3/4 of Bob inputs by patterns. Each pattern can delete half the rows in common and give each equality ≤√P orders for prefix coverage on the rest. Then minimum log pattern count is q log q+O(q).

Indeed make Bob residues independent uniform by disjoint binary digits (q log P≤KM), adding multiples P to make all coefficients positive and ≤2P. Choose Alice coefficients independently uniform from 1 to P. For any pair of scores the residue law on uniform rows can simultaneously have summed absolute deviation from uniform ≤q^{-4}. Distinct bit strings collide with probability P^{-2} by one differing bit. Expanding collisions gives expected sum of squared deviations ≤1/N, hence expected absolute sum ≤P/√N by Cauchy. Union and Markov suffice.

Fix a pattern. For score i at most (4B+1)√P distinct Bob residues appearing there can have any surviving matching row. Each needs some order whose first surviving row matches, by covering that pair on its equality. For remaining appearing residues all matching rows are deleted. Let p_i be their uniform residue fractions. On uniform Alice input count hits to these latter lists. Its mean differs from S=sum p_i by ≤q^{-3}, second moment ≤S+S²+q^{-2} by pairwise deviation. Since hits require deletion, Cauchy gives mean squared ≤half the second moment, so S≤2 for large v. Total appearing fractions thus sum to ≤3. Independence bounds Bob mass by (3/q)^q by arithmetic-geometric mean (concavity of ln), proving the lower estimate.

Conversely partition residues into 4q nearly equal bins per score. Specify one bin per score and delete all rows matching those bins in the corresponding coordinates. Marginal deviation bounds deletion below half. All surviving equality sections are empty. This gives the matching upper estimate. This cost concerns prefix schemes even with pattern-dependent deletions. This proof leaves general two-comparison DAGs and raw XOR with one comparison unresolved.
