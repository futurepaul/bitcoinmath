# Seam 84N | Slice amplification, adaptive scores and sparse live edges

Binary logs. PSD rank minimizes real symmetric PSD order under trace pairing. Errors are entrywise with no constraints on approximants beyond tolerance. DAG size counts vertices.

## 1. Oblique gaps and the stationary point obstruction

For $M\ge4$ index rows by $(i,j)\in[M]^2$, columns by $(a,b)\in\{0,\ldots,M-1\}\times[M]$, and put
$$t=ai+j-b,\qquad A=1+8R t(t-1),\qquad N=M^2.$$
Positive integral entries take polynomial time in $\log N$ for $R=1$ or $10\lceil\log N\rceil$. Rank is six. In $1,i,j,i^2,ij,j^2$ coefficients span by independence of $1,a,a^2,2b+1,a(2b+1),b(b+1)$ via grid interpolation. Even simultaneous midpoint folding of two scalar coordinates with arbitrary initial embeddings cannot start from a constant plus two weighted squared cross-distances, even up to row and column scaling. Collecting pure terms gives rank at most four.

**Lower bound ($R\ge1$, integer $t$).** Under additive error $\eta=R/(10\lceil\log N\rceil)$ PSD rank is $\Omega(\sqrt{\log N})$. In particular this holds for relative error $1/(500N^2\lceil\log N\rceil)$ since $|t|\le N$. Use the $a=0$ square subtable varying $j,b$. Suppose order $r$ with $r^2\le(\log M)/10$ works. Write $V_b$ for column factors. Choose a maximum absolute determinant basis in the span of the coefficient vectors of
$$P_b(x,U)=1+8R(x-b)(x-b-1)-\langle U,V_b\rangle$$
in $1,x,x^2$ and symmetric entries of $U$, using fixed coordinates in that span. Every vector has coefficients bounded in modulus by one in the basis by replacing one determinant column. Write $J$ for the basis indices, $h=|J|\le3+r(r+1)/2$. Minimize
$$F=\sum_{b\in J}P_b(x,ZZ^T)^2+\delta(x^6+\sum Z_{ij}^6)$$
with square $Z$, choosing $\delta>0$ so small that at the finitely many row witnesses (integer $x$ and Gram roots) $F\le2h\eta^2$. At $x=b+1/2$ the corresponding residual is at most $-R$, hence $F\ge R^2/h$ by Cauchy-Schwarz. This exceeds the witness values. Coercivity gives interior minima between successive such walls. The gradient expresses every variable's fifth power by terms of degree at most three. Reduction by decreasing total degree spans all polynomial values on any finite set of stationary points by $5^{1+r^2}$ monomials. On a finite point set polynomials give all functions by multiplying affine pair separators. Hence $M-1\le5^{1+r^2}$, impossible eventually.

**Barrier.** Even nondegenerate local minima of such PSD residual objectives can have $2^{\Omega(r^2)}$ distinct abscissae. No negative walls are imposed.

Use $r$ diagonal projectors as columns, common target $A(x)=1+x$, and one extra zero column with target $1+Lx^2-cx$. Use the same sextic regularizer with $\delta=1$. For each sign matrix $S$ put $Z=u(x)S$ where $u>0$ solves
$$1+x=ru^2+3u^4/2$$
near zero. These are stationary in $Z$. The row Hessian is $8zz^T+24u^4 I$ for row vector written as a column $z$, and there are no mixed rows. The reduced objective along these branches has derivative $3ru(0)^4-2c$ at zero. Set $c=3ru(0)^4/2$. For large $L$ the reduced second derivative is positive, so the full Hessian is positive definite by completing squares, and targets are positive nearby.

Fix the first $d=\lfloor r/2\rfloor$ rows with invertible leading square (all ones first row, then individual flips of coordinates $2,\ldots,d$ from all ones). Vary only the first $d$ signs of each remaining row. Cross pairings distinguish all $SS^T$. Add $\tau H$ to the first projector with $H$ positive definite. Minimizing locally in $Z$ changes the reduced objective to first order by
$$-3\tau u(x)^6\langle H,SS^T\rangle,$$
by stationarity. Since $u^\prime(0)>0$, choose $H$ separating the Gram matrices by avoiding finitely many hyperplanes. Implicit differentiation of the row gradient then the reduced derivative gives distinct derivatives of minimizing abscissae (common positive reduced Hessian). Small positive $\tau$ works. Independence of residual vectors persists from the projectors and extra target, even varying one target by a small constant for rank three.

**Countertest.** Uniformly in $R>0$ (integer $t$), fixed relative error $\epsilon>0$ gives bounded PSD rank here and for scalar differences: for $0<R\le1/2$, $8Rd^2+(1-2R)$ is exact at rank $\le4$; for $R>1/2$ with $d=t-1/2$, start from $\sqrt{8R}d$. Add the correction to $\operatorname{sgn}(d)\sqrt{8Rd^2+1-2R}$ computed at the representative modulo even $P$ with $|d|\le P/2$. Each correction has magnitude $\le\sqrt{2R}$ by subtracting roots. Outside that interval error in signed roots is $\le2\sqrt{2R}$ against magnitude $\ge\sqrt{4R}|d|$. Squaring works for $P\ge32/\min(1,\epsilon)$. The correction has only $P^2$ row types and the affine part rank at most three. Entrywise squaring gives PSD factors by outer products. Superlogarithmic explicit constant-rank growth and constant-error divergence stay open.

## 2. Binomial damping and sharp fixed error

Use an integer scale $s\to\infty$, $h\ge1$ integral, integer $T\ge100(h+1)$ and $m=1024T^2s+1$, $b=(m-1)/2$. With $w$ the Hamming weight of $m$ bits set $a=m/2$, $y=(w-a)^2$,
$$f=1+C(w-b)(w-b-1)=1+C(y-1/4),\quad g=C/4-1.$$
Use either of these regimes.

* $C=8$, any fixed $0\le\epsilon<1/3$, first $h$ then $T$ sufficiently large constants.
* $C=8s^2$, $h=1$, $T=200s$, $\epsilon=1-1000/s^2$.

At squared nodes $u=1/4,H_1=(h+1/2)^2,Y_j=(Tj+1/2)^2$ for $1\le j\le s$, use weights $\lambda_u=\prod_{v\ne u}v/(v-u)$. Split each evenly between its two slices, uniform inside each. Relative to uniform bits write the signed density as $D$ (zero elsewhere). Lagrange interpolation at zero evaluates at $a$ the slice average of any multilinear polynomial of degree at most $2s+2$. Indeed an $i$-fold monomial averages to $(w)_i/(m)_i$ in falling factorials, and symmetrizing gives a polynomial of degree at most $s+1$ in $y$.

We need $\|D\|_\infty=O(\sqrt m)$ with $m$ only linear in $s$ at fixed error. The inner weights have signs $+,-$ and absolute values at most two, since the outer multiplier is at most $\exp(4H_1/T^2)$ using $\sum j^{-2}\le2$. In the outer product excluding the inner nodes put $\alpha=1/(2T)$. Relative to unshifted squares the multiplier is at most
$$\exp\left(2\alpha\sum_{i\ne j}(1/i-1/(i+j))+2\alpha^2\sum_i1/i^2\right)
\le 2j^{1/T}.$$
Indeed the individual ratio is $(1+\alpha/i)^2/(1+2\alpha/(i+j))$, and the telescoping sum including $j$ is at most $1+\ln j$. The unshifted product is
$$\frac{2(s!)^2}{(s-j)!(s+j)!}\le 2\exp(-j^2/(2s))$$
by multiplying $(s-i+1)/(s+i)$ for $1\le i\le j$. Including the inner nodes gives
$$|\lambda_{Y_j}|\le 4H_1 j^{1/T}Y_j^{-2}\exp(-j^2/(2s)).$$
A mode has probability $\ge1/(5\sqrt m)$ by variance $m/4$ and counting the weights within $\sqrt m$. At distance $d+1/2$ from center the ratio to the upper mode is $\prod_{i=1}^d(1-2i/((m+1)/2+i))\ge\exp(-8d^2/m)$ for $1\le d\le Ts$, by $\ln(1-z)\ge-2z$ here. Thus the damping pays for all slice denominators.

The positive weight against $f$ is at most
$$P_+\le\frac{H_1}{H_1-1/4}\exp(4H_1/T^2)+24CH_1/T^2$$
using $f(Y_j)\le2CY_j$ and $\sum j^{-2+1/T}\le3$. Since $\mathbb E D f=-g$, we have $\mathbb E|D|f=g+2P_+$. Hence $\mathbb E D\widetilde f\le-\rho$ for every allowed perturbation with some fixed $0<\rho\le1$. In the first regime the bound on $P_+$ approaches one in the indicated choice of constants, and in the second $P_+<3$ and $\rho=1$ works eventually. At $\epsilon=(C-4)/(C+4)$ the square $(1-\epsilon)Cy$ already works by $y\ge1/4$, giving precisely the fixed threshold at eight.

**Positivity.** For $\deg p\le s$, $\mathbb E Dp^2\ge0$. On bits reduce powers to multilinear form. In homogeneous degree $j$ split coefficients orthogonally into the kernel of the down map summing over one-element extensions and the image of its transpose. The transpose on degree $j-1$ acts by multiplication by $w-j+1$. Iterate, writing $p$ as sums of kernel forms times univariate factors of degree $\le s-j$, with constants kernel. For kernel coefficients $h_J$ all sums over supersets of a smaller set vanish by iterating down. Pair the form with a monomial on $I$, $|I|\le j$. The slice pairing sums $h_J$ against a function of $|J\cap I|$. Expanding in $\binom{|J\cap I|}{l}$ by triangular inversion kills all $l<j$ by those vanishing sums. Only a scalar times $h_I$ remains at $|I|=j$. Test the kernel product $\prod_{i=1}^j(x_i-x_{i+j})$ against its first monomial. Specifying the ones and zeros gives scalar $(w)_j(m-w)_j/(m)_{2j}$. The identities hold polynomially by interpolation at $0,\ldots,m$ as degrees are at most $2s$. Thus at $a$ different kernel degrees are orthogonal and each contributes this positive scalar times the squared norm of its combined coefficient vector there.

## 3. A Chebyshev amplifier and its exponent

Take $n=\lceil K_0 s^{11/4}\rceil$ in the fixed regime, $\lceil K_0 s^{37/4}\rceil$ in the growing one, with sufficiently large fixed integer $K_0$. On both sides use $\{0,1,2,3\}^n$, $N=4^n$, and
$$M_{xz}=1+C(x\cdot z-b)(x\cdot z-b-1).$$
Positive integer entries take polynomial time in index length by integer roots and arithmetic. Rank $d=\binom{n+2}2$ follows by diagonal monomial coupling through degree two and grid interpolation. The endpoint square has PSD order $\le n+1$ by outer products.

**Theorem.** Every allowed approximant has PSD rank above $2^s$, giving $2^{\Omega(d^{2/11})}$ at every fixed error below $1/3$, and $2^{\Omega(d^{2/37})}$ in the second regime.

Suppose $r\le2^s$ works. Keep Boolean rows and columns indicating uniform $m$-sets $S\subset[n]$. Compress to the support of the column mean (containing every column image) and conjugate by its inverse square root, transforming rows inversely. Write factors $B_x,A_S$ with $\mathbb E A_S=I$, using $r$ for compressed order. For $B'_x=B_x/\rho$ we have
$$\mathbb E_x\operatorname{tr}B'_x\le H=4Cm/\rho,\qquad
\max_x\operatorname{tr}B'_x\le H_*=4Cm^2/\rho$$
by averaging entries and using variance $m/4$ on uniform bits. Replace columns of trace above $2r$ by zero to get $A'_S$, retaining at least half. Put $Z(x)=\mathbb E_S D(x_S)A'_S$ and $L=\max(1,\|D\|_\infty)$. Then $-LI\preceq Z\preceq LI$ and $\mathbb E\operatorname{tr}(B'_x Z)\le-1/2$. With $\gamma=1/(4H)$, some eigenvalue is $\le-\gamma$ with probability at least $\pi=1/(4H_*L)$, since elsewhere the negative contribution averages at most $1/4$.

Map $[-\gamma/2,L]$ affinely in decreasing order to $[1,-1]$ by $\phi$. Take
$$l=\lceil 8\sqrt{L/\gamma}\ln(64rL/(\pi\gamma))\rceil,\quad
P=T_l(\phi(Z)),\quad W=\mathbb E\operatorname{tr}P^2.$$
Here $T_l(\cos t)=\cos(lt)$ and $T_l(\cosh t)=\cosh(lt)$ by the same recurrence $T_{j+1}=2xT_j-T_{j-1}$ starting at $1,x$. At $-\gamma$ the argument is $\ge1+\gamma/(2L)$, so $|T_l|$ there and farther left is at least $\exp(l\sqrt{\gamma/(2L)})/2$ by $\cosh t\le1+t^2$ for $0\le t\le1$ from the series. Thus $W>0$ and the fraction of expected squared trace weights above $-\gamma/2$ is at most $r/W\le\gamma/(8L)$. Consequently $\mathbb E\operatorname{tr}(ZP^2)\le-\gamma W/4$.

Each entry has Boolean degree $\le d_0=ml=O(s m^{7/4}\sqrt C)$, using the mean bound in the gap. Expand in orthonormal products of $1-2x_i$ (complete by dimension). Delete terms using more than $s$ positions in $S$, giving $P_S$. Union over $s$ positions within each product and use $(s!)^{1/s}\ge s/3$ by integrating $\ln$ to get
$$\mathbb E_{x,S}\|P-P_S\|_F^2\le W(3d_0m/(sn))^s\le W 2^{-8s}.$$
Indeed $m^{11/4}\sqrt C$ has the indicated exponents, so choose $K_0$ last. Conditional on outside bits $\operatorname{tr}(A'_S P_S^2)$ is a sum of squares of degree-$\le s$ polynomials by taking a Gram root. Its signed average is nonnegative by §2. Replacement by $P$ costs at most $4rLW2^{-4s}$ by expanding the difference into two products, Frobenius Cauchy-Schwarz, $\|A'_S\|\le2r$ and $\mathbb E\|P_S\|_F^2\le W$. This contradicts the preceding negative bound.

**Exact scope of optimality.** Consider the fixed-error version of this scalar interval argument with uniform bits, central evaluation normalized on constants, bounded absolute weighted error norm $\mathbb E|D|f=O(1)$, gap $\Theta(1/m)$, degree budget $ml$ and the displayed union estimate charged against $r$. Necessarily $L=\Omega(\sqrt m)$ since at least half the absolute mass is on $O(1)$ central slices by quadratic growth, and the mode has probability $O(1/\sqrt m)$ by the ratio estimate in §2 on the first $\lfloor\sqrt m/16\rfloor$ steps. For $u=\log r$ the interval filter bounded by one on $[-\gamma/2,L]$ and required to attain $\sqrt r$ at $-\gamma$ needs $l=\Omega(u m^{3/4})$. Indeed $T_l$ maximizes magnitude outside $[-1,1]$ among such normalized polynomials on that interval after rescaling. Otherwise scale the competitor down to match $T_l$ at the exterior point. The difference changes sign between successive cosine extrema and has the additional exterior zero. Now use $\cosh t\ge1+t^2/2$. Thus the budget requires
$$n\gtrsim (u/s)m^{11/4}2^{2u/s}\gtrsim u^{11/4},$$
since $s\le m$ and $2^{2z}z^{-7/4}$ has positive infimum for $z>0$. This pins down $2/11$ only for these estimates. Sharper tails and other SOS transfers remain open.

## 4. An adaptive stage before the ordered bank

At $a=9$ let $q=2^e$, $K=q+1$, $G=q^K$. Alice selects one of $q^9$ addresses in binary at each of $K$ positions. Bob gives each labeled address an $e$-bit color. For each pair of positions, addresses and common color a clause forbids those choices and colors. This polynomial CNF contradicts pigeonholing. In semantic DAGs from contradiction to clauses, each internal line’s falsifiers are covered by those of at most two children. Sections are falsifying rows at fixed Bob input. Disjoined inequalities yield intersections of comparisons $h(x)\le g(y)$.

**Theorem.** For sufficiently large $e$, size $V>G^{1/2}$ under the following per-vertex rules, with arbitrary correlations.

1. Use $o(Ke)$ arbitrary Bob advice bits (uniform bound). Run any deterministic adaptive Bob computation with at most $q^3$ word probes. It need not respect any order.
2. The advice and transcript may impose an arbitrary filter on Alice and select all subsequent functions. Intersect with one unrestricted comparison and at most $k\le q^{1/32}$ ordered comparisons. Alice functions are arbitrary. Each ordered Bob score uses a finite ordered branching tree whose leaves give nondecreasing values from left to right. At a node any function on a list of at most $w\le q^{1/32}$ words chooses the child. Locations depend on the node and rereading is allowed.

Use one full order at the root. Pad $k,w$ to at least one.

Suppose $V\le G^{1/2}$. Leave whole words active independently with probability $p=2q^{-9/2}$ and otherwise freeze their actual independent uniform colors. Fix vertex and guess advice without conditioning. The adaptive path is mask-independent. The probability that $\lceil .21K\rceil$ distinct actives occur is at most
$$\binom{q^3}{\lceil .21K\rceil}p^{\lceil .21K\rceil}\le G^{-2.5\cdot .21+o(1)}.$$
Union over vertices and advice costs $G^{1/2+o(1)}$. Given the path including its answers and masks, all unvisited inputs retain the product law. Cache the path's answers.

Fix also an Alice row. Evaluate the ordered comparisons in turn, even after rejection. For each test accepting a suffix of leaves, stop when the current subtree is uniform in outcome. At a mixed node at most one child is mixed. If the branch is constant after freezing and earlier readings, follow it for free. Otherwise read all unknown words of its list, caching across tests, then follow the actual branch.

Here is a general encoding bound with alphabet size $Q$ ($q$ now, two later). To reach $t$ new readings stop at the first batch crossing that threshold with total $t\le u<t+w$. Freeze those $u$ words batch by batch to values forcing a decisive child at each charged node given earlier **actual** readings. At least two branches were possible, so this can be done. Record the old colors, batch breaks, charged node counts per test and indices in the lists of newly read words, at most $Q^u 2^u(u+1)^k w^u$ records for fixed $u$. Decode each test with charges from its root. Until the next charge previously constant branches stay constant under extra freezings, leading to mixed children. The first decisive branch locates the charged node since its whole list is now known. Restore its actual answers, track active status, and continue with actual branch while charges remain. Skip suffixes with no charges. This recovers the sample. Its probability relative to the image is $(p/(1-p))^u$ by uniform colors. Conditional path data from the first stage are unchanged.

Thus with $t=\lceil 2.75K\rceil$ the probability of any such cost is at most
$$G^{9.5+o(1)}\sum_{u=t}^{t+w-1}(u+1)^k(2qw p/(1-p))^u=o(1)$$
since $(3.5-1/32)2.75>9.5$. The active count per position has mean $2q^{9/2}$ and variance at most this, so by squared deviations all positions retain $m=\lfloor q^{9/2}\rfloor$ words except with probability $o(1)$. Fix masks with enough actives, keep the first $m$ in each position, and fix all other colors so conditional success probability is at least $3/4$ by averaging. Use the original mask for the protocol, supplying discarded active values when asked. The kept colors before conditioning are independent uniform.

For each vertex there are
$$U\le G^{.21+2.75+o(1)}$$
fixed row orders giving, on success, a contained prefix through every row of the actual section. Indeed specify advice, active answers of the adaptive computation, counts per ordered test and concatenated active answers of that bank. There are only $(t+1)^k$ choices of counts up to integer rounding. The transcript reconstructs the partial Bob assignment without Alice. Within each test follow branches until the specified number of nonconstant gates have been read, ignoring cutoff stopping. Skip zero counts. Put first all rows passing the filter and ordered tests for every completion of the partial assignment with advice held fixed, sorted by increasing unrestricted Alice cutoff. Append other rows. Every actually passing row has its own transcript certifying it, and predecessors pass at the actual input by sorting. For the successful executions only, the number of different **sections** is at most $2^C$, with
$$C=\lceil(k+4)(5Ke+2)\rceil.$$
Indeed first-stage active answers and advice specify the filter and functions, then each comparison names a cut among $m^K$ rows. Include leaves by the same bound. No restriction on sections of exceptional samples is needed.

### Strictness even for linear tests

Make $K$ disjoint groups of $q^2/2$ Bob words, using one bit each. Encode group sums as digits in radix $q^2$ to form $z$. Require Alice’s binary integer to equal $z$ by opposite linear comparisons. Each section is a singleton and $<q^3$ words suffice.

Suppose the old bank alone, including its unrestricted comparison and $o(Ke)$ advice, could give these sections. Fix all unused Bob bits to zero. Apply the encoding above on the remaining independent bits with $Q=2$, $p=q^{-1/2}$, $t=32K$. Union over all advice and $G^9$ rows succeeds with probability $1-o(1)$ since $(1/2-1/32)32>9$. By the variance bound all groups retain at least $q^{3/2}/4$ active bits with probability $1-o(1)$. Fix such a mask and frozen bits with conditional success at least half. There are now at most $2^{o(Ke)}(32K+1)^k2^{32K+1}=G^{o(1)}$ orders. A singleton must be the first row of some order. Yet each sum vector has probability at most $(O(q^{-3/4}))^K$ by independence and the mode bound of §3 (for even length also use averaging from the preceding odd length). This contradicts success. Thus even alternate representations with advice cannot remove the adaptive stage in general. Six arbitrary independent scores at nine stay open.

## 5. The sweep with exceptional samples

Set $J=16C$, $L=\lceil\log(K+1)\rceil$, $R=2^{16}qJL$ and $c_h=\prod_{i=1}^h\lceil R/i\rceil$.

**Rainbow test.** Fix a core of $K-h$ labeled addresses with $1\le h\le K$. Suppose a law on extending rows gives inclusion probability $\le2(h/R)^i$ for any $i\ge1$ specified extra addresses. Designate a proper subrow per row. Conditional on any distinct coloring of the core, the probability no designated subrow has all colors distinct is $\le2^{-J}$.

Draw a row and prescribe on the free addresses of its designated subrow a uniform injection avoiding its fixed colors, elsewhere on its free part use independent uniform colors. If there are any injection addresses there are $Q\ge h-1$ available colors, enough since the subrow is proper, so $Q\ge h/2$. Specifying $j>0$ injection colors costs at most $1/(Q)_j\le(3/Q)^j$ by geometric means. Any $i$ specified address-color literals therefore occur with probability $\le(12/R)^i$.

Give each free address independent uniform labels in $[J]\times[L]$. For one first label expose its $L$ batches with actual colors in sequence. Start with the law on prescriptions. Carry subprobability masses on fragments using only unexposed addresses, each a subset of the original draw carrying that mass, so the absolute literal bounds persist. Each fragment together with exposed literals must contain some original prescription, possibly different from that draw.

Given earlier batches the next batch $W$ takes each remaining address independently with probability $p$ between $1/(JL)$ and $2/(JL)$, with uniform color. Let $\mu$ be incoming masses with lengths bounded by $w$, initially $h$. Discard every fragment $S$ touched at an address, expected loss $\le wp$. For untouched $S$ seek any incoming supported $T\subseteq W\cup S$ with $|T\cap S|\le w/2$. Replace by $T\cap S$ if possible, otherwise discard. This preserves both invariants and halves the bound rounding down.

For the second loss put $b=p/q$. Forcing $S$ into a fresh batch $Z$ by overwriting its addresses gives density $f_S(Z)=\mathbf1[S\subseteq Z]b^{-|S|}$. For untouched samples this gives the union. Let $D_Z$ sum $\mu(S)f_S(Z)$ over contained fragments having no contained supported fragment of overlap at most $w/2$. Thus expected second loss is at most $\mathbb E D_Z$. Squaring gives
$$\mathbb E D_Z^2\le\sum_{S,T:|S\cap T|>w/2}\mu(S)\mu(T)b^{-|S\cap T|}
\le2^w z^{\lfloor w/2\rfloor+1},\quad z=12/2^{16}.$$
Incompatible literal pairs contribute zero. For each $S$ sum over possible intersections using the absolute containment bound. Total expected loss is bounded by
$$4K/(JL)+(1+\sqrt z)\sum_{i\ge1}(2\sqrt z)^i<1/8$$
by Cauchy-Schwarz and grouping nonrepeated positive bounds $w=2i-1,2i$. Positive final mass certifies realization. Some fixed partition therefore has sum of failure probabilities over first labels at most $J/8$. At least half fail with probability at most $1/4$ each, independently by disjoint colors. This proves the test.

**Deletion.** Process children first. At each internal vertex scan each order separately on rows still present at its start. Select a row unless some proper subset of its addresses already has $c_h$ selected extensions with $h$ positions missing. In that case record this core and the $c_h$ witnesses. Each subset stays within cap including full rows with cap one. Globally delete this vertex's selections after its scans. The total deleted is at most $VUc_K<m^K/2$ eventually, since
$$c_K\le(6R/K)^K\le G^{1+1/32+o(1)},\qquad 1/2+2.96+1+1/32<4.5.$$
Here $R>K$ and $K!\ge(K/3)^K$. Uniform witnesses obey the rainbow bound by $c_{h-i}/c_h\le(h/R)^i$.

For each section possible on success choose a canonical covering order per surviving member. Its witnesses precede it and belong to the section. At leaves delete nothing, recording the two clause addresses as core. Use fixed ties. Fix parent, surviving member and three such sections (repeat a lone child) with the witnesses covered by the child sections. Each witness survived both children. Assign it to a covering child and designate its recorded child core. The probability of a rainbow parent core and no rainbow designated core is at most $2^{-J}$ by the test, without conditioning on the sections occurring. Union over at most $V m^K2^{3C}$ choices. On success outside these events, induction from leaves excludes every rainbow recorded core of actual surviving members, since clause violations repeat a color. But globally surviving rows have uniform inclusion costs $\le2m^{-i}\le2(K/R)^i$, and their root records are fixed independently of colors by using one full order. At empty core the test forces some rainbow root record except with probability $2^{-J}$. All exceptions including restriction failure sum to less than one. This proves §4.

## 6. TRY 83S.twocostflag to unrestricted semantic CP | SPLIT PORT

Use the cube on $v=2^l$ vertices, $b=w+1$ bits per edge, $w\ge1$. Require XOR of incident blocks' parities equal to one at one vertex and zero elsewhere. Forbid each violating pattern by a clause. Summation contradicts parity. Size is polynomial in $v$ for fixed $w$.

**PORT.** Allow arbitrary disjunctions of terms prescribing $w$ or fewer bits plus up to $k$ whole edges per term, including $k=0$. This includes any true certificates of that form by expansion. For $k+1=o(l/\log l)$, unrestricted depth costs
$$\log(2S)=\Omega(v/(k+1)).$$
At $k=0$ we also get $D\log(2S)=\Omega(v^2/w^2)$ for $w\le\sqrt v/100$. Indeed from a partial assignment blocking a parent on all completions, follow a blocked child if available, else query blocks of a compatible first-child certificate. Every surviving second-child certificate had to conflict on a fresh bit by coverage, so loses one open bit. Within $w$ rounds one child blocks (a fully fixed true second certificate blocks the first). This costs $\le w^2$ edges per step. Keep a toggle in the giant as below for up to $v/8$ deletions by cube expansion.

**Two costs.** Keep edges live independently at rate $p=1/(256(k+1))$. On each live block hide one uniform bit. Flag all remaining bits. With probability $1-o(1)$ every cut with both sides at least $v/4$ retains at least $pv/8$ edges. Indeed every smaller side of size $s$ sends at least $s$ edges out. Split into halves of size $h$ with side counts $a\le b'$ summing to $\le h$. Induction gives $\min(a,h-a)+\min(b',h-b')+b'-a\ge a+b'$. A cut of size $d\ge v/4$ retains below $pd/2$ with probability $\le e^{-pd/8}$ by applying Markov to $2^{-\#retained}$. A uniform spanning tree crosses in expectation $\le2d/l$ times by edge symmetry. Thus at least half the trees cross $\le4d/l$ times. Each such subset of tree edges determines the cut up to complement. Hence at most $4\sum_{i\le4d/l}\binom vi=\exp(O(d\log l/l))$ candidates by binomial bounds (use $2^v$ for $4d/l>v/2$). Union proves the claim.

Also the expected number of components is at most $(2-p)^l=o(pv)$, counting vertices with no live edge decreasing Hamming weight. After $<pv/8$ further deletions a giant above half persists, else group components into a forbidden cut.

**Lazy test.** Give all visible bits independent fair values for now. Repeatedly take the first term compatible on ordinary Boolean completions and query all its hidden bits. Stop on truth or blockage (no such term). A path crossing $t=\lfloor pv/64\rfloor$ queries ends its crossing batch at $u\ge t$. Choose one such path per bad restriction. Fully freeze these $u$ edges to the values satisfying the respective chosen terms. Record batch breaks, positions within terms of the hidden bits (at most $w+bk$ choices each), and actual path answers. Recover each term as the first fully satisfied one, since earlier conflicts persist with previous batches restored to actual answers. Undo that batch using the record and continue. Thus for each line bad probability is at most
$$\sum_{u\ge t}(8(w+bk)p/(b(1-p)))^u\le 2^{-3t},$$
using old over new mass $2p/(b(1-p))$ per bit. This replaces the hidden observer by reversible exposure under product measure.

For masks as above with $\le t$ components (probability tending to one), require the visible bits extend to equations with charge toggled at a giant vertex. This costs at most $t$ bits of probability. Each component requires just its total parity on fixed boundary edges by solving remaining hidden bits on a spanning tree from leaves. These affine conditions are consistent by solving first on the whole cube. Hence if $S\le2^t$ some such flags make all tests short.

Keep a partial assignment extendible with that toggle anywhere in the current giant. Moving it along live paths by flipping hidden bits preserves feasibility. Start blocked at contradiction. Run one child's test then if necessary the other's with consistent feasible answers. Coverage prevents two hits. Forget all queries except the blocking test's own path. Blockage persists on all completions and feasibility persists by nesting. At most $3t$ edges are needed simultaneously. A blocked clause would isolate its vertex outside the giant, contradicting feasibility. This contradicts acyclicity.

**STOP already at two dense comparisons plus literals.** Use falsifier sets. Split the total count of ones over vertex incidences of bits into exact values by binary interval splits. It is even by doubling, hence has wrong parity for all vertices together. Maintain a wrong exact prefix count. Branch on the last vertex's incident bits by literals, retaining the equality. If its parity is wrong go to its violated clause. Otherwise subtract its count and jump to the corresponding shorter wrong prefix state. Empty states may point to any clause. Intervals and equalities use two comparisons, all weights at most two. Sharing by prefix and count gives polynomial size for fixed $w$ since local branching costs $2^{bl}$ per state. Even one arbitrary Boolean advice bit suffices if allowed as a whole line, by grouping clauses in a binary tree and testing whether any grouped clause fails. One dense comparison plus locals stays open.
