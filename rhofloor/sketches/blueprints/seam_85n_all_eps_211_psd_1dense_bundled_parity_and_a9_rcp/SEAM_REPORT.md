# Seam 85N | Ordered comparisons on parity, slice barriers and relative approximation

Binary logs, natural ln, sufficiently large parameters. PSD rank uses real symmetric PSD trace factors. Relative tolerance is entrywise including at zero.

## 1. Tune the slice before taking products

Let $s\to\infty$, $1\le z\le s^{O(1)}$ integral, $\epsilon=1-1/z$, $C=64z$, $T=\lceil100\sqrt z\rceil$, $m=1024T^2s+1$, $b=(m-1)/2$ and
$$n=\lceil K_0 s^{11/4}z^{13/4}\rceil.$$
For a sufficiently large absolute integer $K_0$ use the positive integer matrix
$$1+C(x\cdot y-b)(x\cdot y-b-1),\qquad x,y\in\{0,1,2,3\}^n.$$
Its ordinary rank is $d=\binom{n+2}2$ by nonzero diagonal monomial coupling through degree two and grid interpolation. Entries take polynomial time in index length by integer roots. Every allowed approximant has PSD rank above $2^s$. Thus any fixed error below one permits $2^{\Omega(d^{2/11})}$ by choosing the coefficient. For $z\asymp s^\alpha$ the exponent is $2/(11+13\alpha)$.

**Witness.** On uniform $m$ bits let $w$ be weight, $a=m/2$, $u=(w-a)^2$, $f=1+C(u-1/4)$ and $g=C/4-1$. Interpolate at zero on nodes
$$1/4,\quad H=9/4,\quad Y_j=(Tj+1/2)^2,\quad 1\le j\le s.$$
Split $\lambda_v=\prod_{v'\ne v}v'/(v'-v)$ equally over the two corresponding uniform slices. Call the signed density $D$. For multilinear degree up to $2s+2$ this evaluates the slice average at $a$. Indeed a monomial of size $i$ averages to $(w)_i/(m)_i$ in falling factorials, and reflection leaves degree at most $s+1$ in $u$.

$\mathbb E Dp^2\ge0$ through degree $s$ of $p$. Reduce powers on bits. At homogeneous degree $j$ split coefficients orthogonally into the kernel of summing over one-element extensions and the image of the transpose. On degree $j-1$ the transpose multiplies by $w-j+1$. Iteration leaves kernel forms times univariate polynomials of degree $\le s-j$. For kernel coefficients $h_J$ all sums over supersets of sets smaller than $j$ vanish by iteration. Pair the form with a monomial on $I$, $|I|\le j$. Expand the slice expectation of the monomial on $I\cup J$ in the triangular basis $\binom{|I\cap J|}i$. All terms below $j$ vanish upon summing against $h_J$, leaving only a scalar times $h_I$ at equal size. Testing $\prod_{i=1}^j(x_i-x_{i+j})$ against its first monomial gives scalar $(w)_j(m-w)_j/(m)_{2j}$ by specifying ones and zeros. These slice identities extend polynomially by degree at most $2s$ and $m+1$ samples. Thus at $a$ distinct kernel degrees are orthogonal and each contributes this positive scalar times a squared coefficient norm, including constants.

Inner weights have magnitudes below two since the outer multiplier is at most $\exp(4H/T^2)$ by $\sum i^{-2}\le2$. For outer node $j$, omitting inner factors, the unshifted absolute product on $T^2i^2$ equals
$$2(s!)^2/((s-j)!(s+j)!)\le2\exp(-j^2/(2s))$$
by multiplying $(s-i+1)/(s+i)$. The shift multiplies each other factor by $(1+\beta/i)^2/(1+2\beta/(i+j))$, $\beta=1/(2T)$. Its total log in natural units is at most $2\beta(1+\ln j)+4\beta^2$ by telescoping the reciprocal differences and using $\ln(1+x)\ge x-x^2/2$. Including inner factors gives
$$|\lambda_{Y_j}|\le4H j^{1/T}Y_j^{-2}\exp(-j^2/(2s)).$$
The upper mode has probability at least $1/(5\sqrt m)$ by variance $m/4$ and counting within $\sqrt m$. At distance $i+1/2$ from center for $1\le i\le Ts$, the ratio to that mode is
$\prod_{l=1}^i(1-2l/((m+1)/2+l))\ge\exp(-8i^2/m)$
by $\ln(1-x)\ge-2x$ here. Hence $L=\max(1,\|D\|_\infty)=O(\sqrt m)$.

The positive mass against $f$ is below $2+24CH/T^2<3$ since the second node is negative and $\sum j^{-2+1/T}\le3$. As $\mathbb E Df=-g$, every perturbation has signed mean at most $-g/z+6\le-1$. Conversely $(1-\epsilon)Cu$ works already at $\epsilon=(C-4)/(C+4)$ by $u\ge1/4$, with PSD order at most $n+1$ by outer products.

**Transfer.** Restrict to Boolean rows and uniform $m$-subset columns $S$. If order at most $2^s$ works, compress to the support of the column mean and conjugate inversely on the two sides to write factors $B_x,A_S$ of order $r\le2^s$ with $\mathbb E A_S=I$. The support contains all column images by positivity. Averaging entries gives
$$\mathbb E\operatorname{tr}B_x\le H_0=4Cm,\qquad \max\operatorname{tr}B_x\le H_*=4Cm^2$$
using variance $m/4$. Zero columns of trace above $2r$, retaining at least half, and denote the result by $A'_S$. Then $Z=\mathbb E_S D(x_S)A'_S$ lies between $\pm LI$ and $\mathbb E\operatorname{tr}(B_xZ)\le-1/2$. Some eigenvalue is $\le-\gamma$, $\gamma=1/(4H_0)$, with probability at least $\pi=1/(4LH_*)$, since elsewhere the negative contribution averages at most $1/4$.

Map $[-\gamma/2,L]$ decreasingly to $[1,-1]$ by an affine map $\phi$. Use $P=T_l(\phi(Z))$ with
$$l=\lceil8\sqrt{L/\gamma}\ln(64rL/(\pi\gamma))\rceil.$$
The recurrence $T_{j+1}=2xT_j-T_{j-1}$ starting at $1,x$ gives cosine and hyperbolic cosine multiplication of angles by $j$. At and below $-\gamma$ the argument is at least $1+\gamma/(2L)$ so the value is at least $\exp(l\sqrt{\gamma/(2L)})/2$ by $\cosh t\le1+t^2$ for $0\le t\le1$ from the series. Thus for $W=\mathbb E\operatorname{tr}P^2$, the fraction of expected squared weights above $-\gamma/2$ is at most $r/W\le\gamma/(8L)$, giving $\mathbb E\operatorname{tr}(ZP^2)\le-\gamma W/4$.

Expand each entry in the orthonormal basis of products of $1-2x_i$. Delete products meeting $S$ in more than $s$ places to get $P_S$. Degree is at most $d_0=ml=O(s m^{7/4}\sqrt C)$. Union over $s$ positions and $s!\ge(s/3)^s$ by integrating $\ln$ give
$$\mathbb E\|P-P_S\|_F^2\le W(3d_0m/(sn))^s\le W2^{-8s}$$
choosing $K_0$ last. Conditional on outside bits, $\operatorname{tr}(A'_SP_S^2)$ is SOS through degree $s$ of the roots, by a Gram factor. Replacing $P_S$ by $P$ costs at most $4rLW2^{-4s}$ in signed expectation by expanding into two products and Frobenius Cauchy-Schwarz, since $\|A'_S\|\le2r$ and projection contracts. This contradicts negativity.

## 2. Exact tails and simultaneous slice tests

First allow **any** law on $m$-subsets and require a relative squared projection loss $\le2^{-c u_0}$ for all polynomials through budget $D_0$, where $u_0=\log r$ and $c>0$ is fixed. For $t=s+1\le m$ and $D_0\ge2t$, put $D'=\min(n,D_0)$. If $D'=n$ loss one occurs. Otherwise some single character loses at least
$$\frac{(D')_t}{(n)_t}\ge(D'/(2n))^t.$$
Indeed choose its support uniformly among $D'$-sets and ask to contain just the first $t$ positions of the sampled subset. In fact averaging gives the full hypergeometric tail, and the uniform subset law attains that minimax value by orthogonality.

Next take $b_0$ independent blocks of $m$ bits and the average of their coefficient-eight quadratics $f_i$. Permit an arbitrary joint signed density $D$ normalized on constants, positive on degree-one squares and strictly negative in expectation against this average even under fixed relative error $\epsilon>0$. Then
$$\mathbb E |D|\cdot b_0^{-1}\sum f_i\le1/\epsilon,$$
since the unperturbed negative magnitude is at most one by square positivity and the perturbation may follow the sign. At least half the absolute mass lies on average $f_i\le2/\epsilon$. There at least half the blocks have $f_i\le4/\epsilon$. A single block has probability at most $C_\epsilon/\sqrt m$ by the mode ratio above applied on the first $\lfloor\sqrt m/16\rfloor$ steps. Hence
$$\|D\|_\infty\ge\tfrac12\,2^{-b_0}(\sqrt m/C_\epsilon)^{\lceil b_0/2\rceil}.$$
The same argument bounds the positive peak by using positive mass at least one.

For a different attempt, give a scalar polynomial in $b_0$ variables the full good box $[-\gamma/2,L]^{b_0}$ with absolute bound one and demand magnitude at least $\sqrt r$ at the common point $(-\gamma,\ldots,-\gamma)$. Total degree is $\Omega(u_0\sqrt{L/\gamma})$ for $L\ge\gamma$. Restrict to the diagonal and rescale. Chebyshev maximizes the exterior value because otherwise scaling a competitor down to match it gives a difference changing signs between consecutive cosine extrema plus one exterior zero. Use $\cosh t\ge1+t^2/2$. A single coordinate achieves this order. Even a sum of squares of filters with the same bounds on the Euclidean norm obeys it by projecting onto the exterior direction.

Thus with one-block parameters $L\gtrsim\sqrt m$, $\gamma=O(1/m)$ and budget $D_0=m$ times total degree, the exact tail requirement still forces
$$n\gtrsim u_0 m^{7/4}2^{c u_0/(s+1)}\gtrsim u_0^{11/4}$$
for $1\le s<m$, by the positive infimum of $x^{-7/4}2^{cx}$ on $x>0$. This leaves open restricted spectra, cancellations and bounds for actual factor-generated polynomials. No larger exponent follows here.

## 3. A constant-rank barrier without lattice structure

Fix dimension $d_1$, exponent $\alpha>0$ and a uniformly bounded equicontinuous family of real functions $a$ on the unit sphere with common positive lower bound. At arbitrary real points $x,y$ consider
$$M_{xy}=\|x-y\|^{2\alpha}a_y((x-y)/\|x-y\|)^2,$$
zero on coincidence. At **every fixed positive relative tolerance** these matrices have bounded PSD rank, independently of the number of scales, the points and the column choices from this family. This includes translates of any compact family of positive definite homogeneous forms of fixed degree, by taking angular square roots. Ordinary rank there is bounded by counting row monomials. No SOS assumption is needed.

**Proof.** Write $t=x-y$ and use max norm throughout (convert the angular function on changing norm by continuous rescaling on a compact sphere). We construct a bounded separable-rank approximation to the signed root within $\eta\|t\|^\alpha$ for arbitrary $\eta>0$. Set $F(0)=0$. For a single fixed angular function let $F(t)=\|t\|^\alpha a(t/\|t\|)$. Use $\psi(r)=\chi(r)-\chi(2r)$ where $\chi$ equals one up to one, decreases linearly to zero at two and stays zero thereafter. Then
$$F(t)=\sum_{j\in\mathbb Z}2^{j\alpha}B(2^{-j}t),\qquad B(t)=\psi(\|t\|)F(t)$$
by telescoping. Fix an integer $M>\alpha$.

Choose a large period $P>8$ in every direction, $\omega=2\pi/P$, and periodically extend $B$ from the centered cube. Copies outside the cube contribute at most $O((2/P)^\alpha)\|t\|^\alpha$ by geometric summation. On the torus divide the extension by $\sum_l |e^{i\omega t_l}-1|^{2M}$, assigning zero near the origin. Approximate the continuous quotient uniformly within $\delta$ by a trigonometric polynomial. Convolve in each coordinate with the normalized kernel $|\sum_{h=0}^{n-1}e^{ih\omega t_l}|^2/n$ against uniform probability. Integral one follows by orthogonality, and outside any neighborhood of zero its mass tends to zero by the geometric sum, so uniform continuity gives convergence. Multiplying back gives error bounded by $C\delta\min(1,\|t\|^{2M})$ on all space. The weighted sum costs $O(\delta)\|t\|^\alpha$ by splitting at $2^j=\|t\|$. Choose period first, accuracy second.

The resulting terms are real sines or cosines at phase $A=\xi\cdot t$ times $(1-\cos B')^M$, $B'=\omega t_l$, up to constants. Write $E(A)=e^{iA}-1$. Each such term is a linear combination of products of $p>\alpha$ factors $E$ whose frequencies sum to zero. Indeed $2(1-\cos A)=E(A)E(-A)$ handles cosines, and
$$E(A)E(B')E(-A-B')+E(A)E(-B')E(-A+B')=4i\sin A(1-\cos B')$$
handles sines by expansion. The latter uses $2M+1$ factors after the remaining powers.

For frequencies $\lambda_1,\ldots,\lambda_p$ of one such product put $\beta=\alpha/p$ and
$$d_{jl}=2^{j\beta}(e^{i2^{-j}\lambda_l\cdot x}-e^{i2^{-j}\lambda_l\cdot y}).$$
The scale summand is $\prod_l d_{jl}$ since the column phases cancel. With $J=\lfloor\log\|t\|\rfloor$, $\theta=\min(\beta,1-\beta)>0$,
$$|d_{jl}|\le C\|t\|^\beta2^{-\theta|j-J|}.$$
Replace the sum of products by
$$\sum_{h\bmod H}\prod_{l=1}^p\left(\sum_{j\equiv h\bmod H}d_{jl}\right).$$
Each inner sum is a row function minus a column function (subtract one in both exponentials for separate absolute convergence). This gives complex rank at most $H2^p$. In every off-diagonal term some index is at least $H/2$ from $J$ since two differ by at least $H$. Summing absolute values over even unrestricted tuples with such an index costs $O(2^{-\theta H/2})\|t\|^\alpha$ by geometric sums. Take $H$ large for the finitely many terms and real parts, at most doubling rank. All increments vanish exactly at coincidence.

For variable columns a finite uniform net of angular functions suffices. Sample on a finite fine mesh, round the bounded values finely and retain one function per realized record. Uniform equicontinuity controls the error between samples. Use the sum of the finitely many constructions masked to their respective columns. Finally square entrywise, choosing $\eta$ small against the lower bound and tolerance. A rank-$R$ root $u_x^Tv_y$ gives PSD order $R$ by outer products.

Vanishing directions and exact logarithmic growth at constant ordinary rank remain open here.

## 4. A capped sweep for parity and coloring

Orient a semantic binary DAG from contradiction to input clauses. Count vertices including used clauses. Each vertex's falsifier set is covered by those of at most two children. At fixed Bob input its section consists of falsifying Alice rows. A disjunction of real linear comparisons gives an intersection of tests $h(x)\le g(y)$ on these two inputs, adjusting ties on finite domains. We also allow arbitrary functions in such tests as specified below.

Use $K$ positions with $M$ available addresses each, labeled by position. Alice picks one per position, Bob gives all addresses independent uniform colors in $[Q]$. Suppose on a set of Bob inputs of probability at least $3/4$ each internal vertex has at most $2^C$ possible sections and has $U$ fixed row orders. For each member of its section some order has the entire prefix through that member in the section. Include leaves in the section count. Use one full order at the root.

Two kinds of valid partial rows will be used.

* In coloring $K=Q+1$, a proper subrow is valid if its colors are distinct. Leaves specify a repeated color on two positions.
* In parity the positions are edges of a connected graph with odd total vertex charge mod two, $Q=2$ (bits). Deleting at most $2\tau$ edges leaves a component above half, called the giant. A subrow on fewer than $\tau$ edges is valid if its bits extend to edge outputs satisfying the vertex XOR equations with charge toggled at a giant vertex. Solutions exist for a toggle by solving a spanning tree from the leaves. The defect moves within the giant by flipping a path off the assigned edges. Validity restricts by nesting of giants. Leaves specify violating outputs on all incident edges of a vertex, fewer than $\tau$, so cannot be valid since that vertex is isolated by deletion.

**Sampling lemma.** Put $L=\lceil\log(K+1)\rceil$, take $J\ge64K$, $R=2^{16}QJL$. Let a fixed core miss $h$ positions, and let a law on rows extending it have inclusion probabilities at most $2(h/R)^i$ ($2R^{-i}$ in parity) for any $i\ge1$ specified extra addresses. Designate on each row a proper subrow in coloring, a subrow of size below $\tau$ in parity. For any fixed valid core coloring, the probability no designation is valid is at most $2^{-J}$.

Draw a row. Prescribe colors on all its free addresses. In parity choose any solution moving the core defect into the giant after deleting the union of core and designation. The core has size below $\tau$. This solution makes the designation valid. In coloring prescribe a uniform injection on the free designated part avoiding its designated fixed colors, elsewhere independent colors. If nonempty this injection has at least $h-1$ available colors and enough by properness, thus at least $h/2$. Specifying $j$ injection values costs probability at most $(6/h)^j$ since $(a)_j^{1/j}\ge(a!)^{1/a}\ge a/3$ for $a$ available colors. Consequently the probability of containing any $i$ given address-color literals is at most $(12/R)^i$ in either case.

Independently label free addresses uniformly in $[J]\times[L]$. For a single first label expose its batches in sequence with their actual colors. Carry the prescription distribution as subprobability masses on fragments, each contained in the original draw carrying that mass. Each fragment plus exposures must contain some original prescription, possibly different from the draw. Hence absolute literal bounds persist. Given earlier batches for this label the next $W$ includes remaining addresses independently at rate $p$ between $1/(JL)$ and $2/(JL)$, with uniform colors.

For incoming masses $\mu$ on lengths at most $w$, initially $h$, discard fragments $S$ touched at an address by $W$, expected loss $\le wp$. For untouched ones seek a supported $T\subseteq W\cup S$ with $|T\cap S|\le w/2$. Replace by $T\cap S$ or discard if impossible. This preserves both invariants and halves the bound rounding down.

Forcing $S$ into a fresh batch $Z$ by overwriting its addresses gives density $\mathbf1[S\subseteq Z](p/Q)^{-|S|}$. For untouched samples this gives the union. Sum these densities with weights $\mu(S)$ only when there is no contained supported fragment with overlap at most $w/2$, calling the result $D_Z$. Its expectation bounds the second loss. Squaring, incompatible pairs contribute zero and
$$\mathbb E D_Z^2\le\sum_{S,T:|S\cap T|>w/2}\mu(S)\mu(T)(Q/p)^{|S\cap T|}
\le2^w z_0^{\lfloor w/2\rfloor+1},\qquad z_0=12/2^{16},$$
by summing over intersections within each $S$. Total expected loss is at most
$$4K/(JL)+(1+\sqrt{z_0})\sum_{i\ge1}(2\sqrt{z_0})^i$$
by Cauchy-Schwarz and grouping nonrepeated bounds $2i-1,2i$. This is below $1/8$. Positive final mass certifies realization. Some fixed partition has sum of failure probabilities over first labels at most $J/8$. At least half have failure at most $1/4$ each, independently by disjoint colors. This proves the lemma.

**Sweep.** Process children first. For each order independently scan rows still present at that vertex's start. Use caps on numbers selected extending a subset of size $j$,
$$a_j=\prod_{i=1}^{K-j}\lceil R/i\rceil\quad\text{in coloring},\qquad
a_j=R^{K-j}\quad\text{in parity}.$$
Select unless a proper subset is saturated, in which case record that core and the preceding $a_j$ witnesses. After all scans at the vertex globally delete selections in coloring. In parity delete the extensions of every saturated subset of size at least $\tau$, including full rows. Cost per order is at most
$$M^K\sum_{j=\tau}^K\binom Kj(R/M)^j.$$
Indeed each of at most $a_0$ selections counts toward at most $\binom Kj$ saturations needing $a_j$ rows each. All surviving records thus have size below $\tau$ in parity. Uniform witnesses satisfy the required bounds by cap ratios even for long intersections. At leaves delete nothing and record the prescribed positions.

Suppose total deletion is below half and $M\ge R$ in parity or $M\ge R/K$ in coloring. For each possible successful section fix a canonical covering order per surviving member, so its witnesses belong to that section. Fix a parent, surviving member and three possible sections (repeat a lone child) with the witnesses covered by the child sections. Each witness survived both children. Assign it to one covering child and designate its recorded child core. By the lemma the event of a valid parent core and no valid designation has probability at most $2^{-J}$ without conditioning on occurrence of these sections. Union over at most $V M^K2^{3C}$ choices for $V$ vertices. Outside these events on success, induction from leaves excludes every valid recorded core of an actual surviving member. But the uniform law on global survivors meets the inclusion bounds at empty core by density. The root records are fixed independently of colors. The lemma forces some valid root record except with probability $2^{-J}$. Thus
$$(1+V M^K2^{3C})2^{-J}<1/2$$
gives a contradiction.

## 5. TRY 84S.bundlek to 85N.rcp | SPLIT PORT

**Parity theorem.** For $v=2^l$, $1\le k\le v$, use vertices of $l$ bits and labeled undirected edges from each string to each shift dropping the first bit and appending a bit, dropping loops. $K\le2v$, degree at most four. Route every ordered pair by appending target bits in sequence. At each step a specified directed transition fixes $l+1$ source and target bits, so its load is at most $lv/2$ overall. Thus a side of size $s\le v/2$ sends at least $s/l$ edges out. Deleting $2\tau$ edges for $\tau=\lfloor v/(16l)\rfloor$ preserves a giant by summing otherwise.

Each edge has $n_0$ Alice bits mapped linearly mod two onto $d=5120l$ address bits, selecting one of $2^d$ Bob bits as output. Require vertex parities of outputs with charge one at just the zero string. For each incident Alice pattern forbid by clauses each wrong assignment of the selected bits. Total charge proves contradiction. These are sparse graph equations with bundled selectors, distinct from raw XOR. Clause count is $v2^{O(kl)}$, polynomial for fixed $k$.

Assume an unrestricted-depth semantic DAG with $V\le2^v$ under these rules, for contradiction. Disjoin an arbitrary DNF with at most $k$ Alice and $v$ Bob bits per term, with a part whose falsity uses the following tests. Allow $v$ arbitrary Bob advice bits choosing an Alice filter, one unrestricted comparison and $v$ ordered comparisons, all intersected. Ordered means the Bob score is computed on a tree with nondecreasing leaf values from left to right. Each node reads a list of at most $v$ Bob bits and uses any function to choose a child. Lists may depend on the node. This includes dense superincreasing binary scores in either orientation with complemented digits, independent orders and arbitrary Alice cutoffs. In particular the lower bound holds with one arbitrary dense real inequality plus local width $k$, already with polynomial inputs for fixed $k$. It also permits growing Bob width at fixed Alice width.

**One shot.** Leave bits independently live at rates $p_A=1/(256k)$ and $p_B=v^{-4096}$, freezing others fairly. Set $n_0=2048kd$. Choose the selector matrix so live columns span except with probability $\le2^{-2d}$ per edge. For a random matrix the expected sum over nonzero dual vectors of $(1-p_A)^{\text{weight of its matrix product}}$ is below $2^d e^{-4d}<2^{-2d}$. Choose columns successively minimizing conditional expectation by enumerating all $d$-bit possibilities, averaging future factors as $1-p_A/2$. This is polynomial in the input table size. The sum bounds failure by union. On simultaneous spanning fix representatives using only Alice restrictions, one per address.

Test each DNF by repeatedly querying all fresh bits of its first consistent term until truth or blockage. For any path reaching $v$ queries stop at the crossing batch, $u\ge v$. Freeze all queried bits to the respective charging prescriptions. Record breaks, types, positions among same-type literals and actual answers. Each charging term is recovered as the first fully true one since earlier conflicts persist after restoring previous actual answers. Thus a canonical path gives an injection including this record. Old over new probability per bit is $2p_i/(1-p_i)$. Summing records bounds failure by
$$\sum_{u\ge v}\left(8kp_A/(1-p_A)+8vp_B/(1-p_B)\right)^u=o(2^{-v}).$$
Union over $2^v$ vertices costs $o(1)$. A surviving short binary tree has at most $2^v$ leaves.

**Ordered decoder, also used below.** For a fixed row each ordered cutoff accepts a suffix. Stop at uniform subtrees. At a mixed node at most one child is mixed. Follow constant branches for free under freezing and cached readings. Otherwise read all unknown listed words and cache them across tests. With word alphabet $Q$, live rate $p$, list width $w$, $b$ tests and threshold $t$, the probability of reaching $t$ fresh readings is at most
$$\sum_{u=t}^{t+w-1}\binom{u+b}b(2Qwp/(1-p))^u.$$
Use actual uniform answers. Freeze each charged batch to force a decisive child given preceding actual answers, possible since two children were possible. Record old answers, breaks, fresh positions in lists and charge counts per test. Replay tests with charges until those counts are spent. Previously constant steps before a charge still take mixed children under extra freezing. The first decisive step identifies the charge. Restore actual answers there and continue. The probability ratio is $(p/(1-p))^u$ when actual live answers are part of the sample. The argument allows pre-exposed words. Given fixed flags and frozen values, counts and concatenated live answers also reconstruct the queried assignment **without the row** by following branches to the specified charges, ignoring cutoff stopping.

**Discount the row itself.** For a fixed row require its $K$ words live, paying $p^K$. Bound reaching $t$ other readings in the original algorithm. Freeze only the other readings in each batch to the other part of a decisive assignment. The self words remain live. Decode at the first step where some setting of still unknown self words can give a decisive child, keeping all listed other words fixed (require those known). Earlier constant steps to mixed children cannot qualify. Restore other answers by position and read all fresh self words there from the sample. Even batches reading only self words are located. Encode up to $u+K$ batches by unary counts per test and unary other lengths per batch, at most $2^{3(u+K)+b+2}$ choices including lengths. Thus replace the binomial and $2^u$ factors by this bound. The probability decoder knows the row. The actual transcript for constructing orders still charges at most $K$ extra answers and needs no self labels.

Union over rows, vertices and advice for parity with $Q=2$, $b=w=t=v$. Row cost including masks is $v^{1024K}$, dominated by $2^{O(v)}v^{-4095v}$ from the other readings. Each edge retains $M=v^{1023}$ addresses with high probability by variance at most mean $v^{1024}$. By averaging fix good restrictions and discarded values with conditional success at least $3/4$ on independent kept colors. Use original flags throughout.

Split each internal vertex into copies indexed by false DNF paths, each requiring that path. Keep contradiction as one copy with trivial test and clauses intact (restricted clauses with empty falsifier set are harmless). Below each copy branch through both child DNF trees retaining the copy conditions and adding branch literals. At the end point to the corresponding false copies or clauses, omitting true paths. Coverage persists, and empty states may point to any clause. This costs at most $2^{5v}$ total vertices. Encoding a whole adaptive DNF section directly could cost exponentially many bits.

Specify advice, bank charge counts and bank answers. Put first rows meeting the fixed path and filter and passing the bank for every completion of the recovered assignment with advice fixed, sorted by unrestricted cutoff. Bob path literals must match, else the section is empty. Every member has such a transcript certifying a contained prefix. Thus $U\le2^{8v}$ by $3v$ answers and $2^{4v}$ count vectors. Sections take $C=v^3$ bits since each comparison names a cut among $M^K$ rows. Apply §4 with $J=v^4$, $R<v^6$. Deletion fraction is at most $2^{13v}\sum_{j\ge\tau}v^{-1015j}=o(1)$, proving the theorem.

## 6. Fixed address exponent nine

Let $q=2^e$, $K=q+1$, $G=q^K$. At each position Alice selects one of $q^9$ addresses in binary and Bob supplies $e$-bit colors. Forbid each pair of choices with equal specified color by a clause. Pigeonholing contradicts them. Then $V>G^{1/2}$ even allowing per vertex

* $o(Ke)$ arbitrary Bob advice bits followed by $q^{7/2}$ adaptive Bob word probes,
* a filter on Alice and one unrestricted plus $b\le q^{1/10}$ ordered comparisons of list width $w\le q^{1/20}$, chosen by advice and transcript.

Suppose otherwise. Keep words live with $p=q^{-18/5}$ and freeze actual uniform colors elsewhere. Union over vertices and guessed advice. The probe path is mask-independent, so reaching $.46K$ distinct live probes costs at most
$$\binom{\lfloor q^{7/2}\rfloor}{\lceil.46K\rceil}p^{\lceil.46K\rceil}\le G^{-1.1\cdot.46+o(1)}.$$
Cache those answers. For each row first charge $p^K$ for its words being live and then condition on the adaptive path including visited masks. Unvisited other words retain product law. Apply the discounted decoder to the remaining bank with $t=\lceil2.32K\rceil$. Union costs at most
$$G^{.5+9-3.6-2.55\cdot2.32+o(1)}=o(1).$$
Retain $M=\lfloor q^{5.4}/2\rfloor$ per position by variance and averaging as before. The orders of §5 now specify advice, live probe answers, counts and bank answers, hence $U\le G^{.46+1+2.32+o(1)}$. Successful sections take $C=\lceil(b+5)10Ke\rceil$ bits by probe transcripts and cuts. With $J=16C$ we have $a_0\le(6R/K)^K\le G^{1.1+o(1)}$. Deletion succeeds since $.5+.46+1+2.32+1.1<5.4$.

The port stops at unrestricted pairs. On the unreduced domain, opposite comparisons enforcing equality to Bob's binary integer realize all singleton sections, requiring one order per row for prefix coverage; this observation alone does not rule out a small family on a high-probability restricted set or give small refutations. On raw parity two comparisons plus literals suffice by splitting total incidence count into exact values, then removing vertices by branching on incident bits and subtracting their counts until a violation. The total is even and charges sum odd. Sharing prefix and count is polynomial at logarithmic degree. That count need not be linear on selectors. The parity bound is exponential in graph vertices, not in table length. One comparison on raw XOR and two independent unrestricted scores at nine remain open.
