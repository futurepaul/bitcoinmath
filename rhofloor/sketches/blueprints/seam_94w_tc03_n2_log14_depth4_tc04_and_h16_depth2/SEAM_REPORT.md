# 94W | Restrictions with two sides

**PROVED** throughout with binary logs, for sufficiently large lengths. A gate is a real affine threshold, ties accepting. Layers use longest paths, skips allowed. Size is polynomial in n unless a size parameter is given. Count wires with multiplicity. IP is inner product mod two. 93W denotes PREV_93W_REPORT.md.

## 1. PROVED | Near-quadratic bottom wires

Use two n-bit strings and a binary selector naming k in [1,n], default 1. With b=floor(n/k), partition the first kb bits on each side into k consecutive blocks of b. Output IP of the two lists of block parities. This one explicit family needs
$$\Omega(n^2/\log^{14}n)$$
wires entering layer one at depth three. Choose $k=\lceil C\log^6 n\rceil$ for C large depending on the polynomial size bound. Fix it and unused data first.

Use k pairs of b-bit blocks, k polylogarithmic in b, $N=kb$, $L=\lceil\log(4N)\rceil$, with arbitrary bit offsets on the parities. If layer one has $W\le c b^2/L^2$ data wires for a sufficiently small absolute c, a restriction leaves one free bit per block. Every bottom depends on at most one side, possibly on many bits there.

### A margin lemma

On a cube of bits V take a list of strict affine scores a, each with positive integral power $u_a\ge 100L$, and at most $2N$ variables. Write $D=\sum_a u_a (1+\lfloor\log |V|\rfloor)$, taking V nonempty. For $D\le N$ there is a vertex and a set of at most $20D$ exceptional positions outside which simultaneously
$$|w_{ai}|<40|a|/u_a$$
for every coefficient, allowing zeros. Strict means nowhere zero on the cube.

Give each score a slot at each power of two $r\le |V|$. It buys r nonzero positions or none, with all purchases disjoint, and uses $b'=u_a\min |w_{ai}|/20$ on the purchase, zero otherwise. Over the finite allocations maximize
$$\log\sum_v P(v)-\sum_{\rm buying}u_a,\qquad
P(v)=\prod_{\rm slots}(a(v)^2+b'^2)^{u_a}.$$
Under mass proportional to P, removing a purchase gives expected new/old ratio at most $2^{-u_a}$, adding any feasible purchase at most $2^{u_a}$. Consequently a buyer has $|a|\le 2b'$ except mass $(5/8)^{u_a}$, and a feasible addition has $|a|>b'/2$ except mass $(2/5)^{u_a}$, by bounding the ratio on failure.

For each slot use the real vector of real and imaginary parts of
$$(z^{u-j}\bar z^j)_{j=0}^u/\sqrt{u+1},\qquad z=a+ib',\quad u=u_a.$$
Tensor the vectors to get degree at most D and squared length P. The sum over vertices and bits of squared flip distances is at most $4D\sum P$. Indeed products of distinct bit signs form an orthogonal basis by cancellation, and a degree D monomial after reduction to this basis changes on at most D flips. On buyer success a purchased flip of magnitude d changes the argument by t with
$$1/|\sin t|=|z||z'|/(b'd)\le 5b'/d+\sqrt5\le(u+1)/2$$
by area and triangle inequality. The factor cosine is $\sin((u+1)t)/((u+1)\sin t)$ by geometric summation. Tensor cosines multiply, so projection perpendicular to the new vector costs at least $3P/4$. Each purchased position thus costs at least $(2/3)\sum P$, giving at most $6D$ purchased positions.

Exclude these and for each score the heaviest unsold positions up to twice its largest purchase size (one if none, truncate if necessary). This excludes at most $19D$. Use the addition guarantee simultaneously for every off slot buying the heaviest r unsold nonzero weights when feasible, by union over at most D slots. For each surviving nonzero weight of unsold rank in $(r,2r]$, this r slot was off and feasible, proving the lemma.

### Choose only the left representatives first

Pick X, one uniform position independently per left block. For a bottom of support d write T for the number of hits and H for hits among its first min(b,d) positions by decreasing magnitude, with fixed ties. Ignore gates with T zero. For every touched gate enumerate the $2^H$ assignments of the hit positions in this head. Set the other hits provisionally to zero. Each resulting affine score on the remaining $V=[2N]\setminus X$ receives power
$$u=\lceil 1000(L+T+d/b)\rceil.$$
Shift original thresholds slightly to be strict on all inputs, preserving their functions.

The expected sum of powers is $O(LW/b)$. Indeed $E2^H\le e$ by independence and expected head hits at most one. Conditional on hitting any specific left position this bound becomes $2e$ by omitting its block first. Thus $E[T2^H]\le 2ed/b$, which also bounds the contribution of the touched indicator times $2^H$. For the d/b term use the unconditional bound. Fix a choice with D at most $O(L^2W/b)\le b/100$. Apply the lemma. Each hit outside the head is dominated in magnitude by a surviving position of V in the head since $b>k+20D$. It therefore satisfies the same margin bound for every enumerated score of its gate, even though it was absent from those scores.

Choose Y independently, one uniform nonexceptional position per right block. For any touched gate its number Z of Y hits has mean at most $2d/b$ and $E2^Z\le\exp(2d/b)$ by independence. Simultaneously $Z\le 10(L+d/b)$ is possible by union over at most D gates. Fix V outside Y at the lemma vertex. For any assignment to the head hits use its own score. Restoring the remaining X hits and varying Y spends less than $40(T+Z)/u<1$ of the margin. Thus touched gates are functions of X alone. Untouched gates are functions of Y alone. Empty lists require no restrictions on the choices.

The remaining target is IP on k bits after separate bit complements. Each layer-two gate compares an arbitrary row value to a column value, and any direct one-sided input at the top is also a comparison. Loop 3 contradicts polynomial size for C large enough. This proves the bound.

**EXACT OBSTRUCTION** for the displayed budget. Put m distinct cuts on the first left block, each using all b positions. Every X incurs exactly
$$D=2m\cdot1000(L+2)(1+\lfloor\log(2N-k)\rfloor).$$
Thus the first m exceeding the $b/100$ test already costs $\Theta(b^2/L^2)$ wires. This limits that test. For fixed k consider a second obstruction. Put the b cuts at odd levels $1,3,\ldots,2b-1$ on the combined count in each block pair, costing $2kb^2$ wires. Every two-bit face with one bit on each side in that pair crosses one such cut as AND or OR, since two consecutive integers contain an odd one. In fact the fixed-k target has a depth-three circuit with $6kb^2$ bottom wires. Take all positive count cuts on each of the two blocks and their union. Alternating sums give parities. Half the sum of the two separate parities minus half the union parity gives their product. Layer two tests the sum of products at levels 1 through k and the top takes parity by another alternating sum.

## 2. PROVED | Depth four

For the same selector family, wires entering layers one and two together number
$$\Omega(n^{7/6}/\log^{14/3} n).$$
Use the same k. Set $N=kb$, and write the wire count as at most AN with $A\ge1$. We may take $A=c_0 N^{1/6}/\log^{14/3}N$ with sufficiently small fixed $c_0$ in a contradiction. Keep each data bit independently with probability $p=\gamma/(A\sqrt N)$, otherwise fix it uniformly. Constants below are absolute.

A threshold on d bits survives with probability at most $2p\sqrt d$. Negate bits to make it increasing. Setting live bits to extremes gives the difference of means at independent biases $(1\pm p)/2$. At bias q differentiation gives covariance with bit sum divided by $q(1-q)$, at most $\sqrt d/(2\sqrt{q(1-q)})$ by Cauchy.

If S counts live support positions, then
$$E[S\,1_{\rm nonconstant}]\le C_1(1+pd)p\sqrt d.$$
Indeed weight by $(1+z)^S$ with $z=1/(1+pd)$. This dominates $zS$, has mean $(1+pz)^d\le e$, and changes p to $p(1+z)/(1+pz)\le2p$.

For $d>B A^2$ delete all live positions of every nonconstant bottom. Expected deletions are at most
$$C_1 p AN(1/(\sqrt B A)+p\sqrt{2N})$$
by summing the preceding estimate. Take B large and then $\gamma$ small to make this below $pN/1000$. For smaller gates with $S\ge2$ delete their live support too, at expected cost at most $p^2 B A^2 AN=o(pN)$ by counting ordered pairs. All remaining bottoms are constants or literals. After substitution, the second layer has expected surviving wire cost at most $p(1+2\sqrt B A)AN$ counting direct inputs and charging each wire from a small bottom when that bottom was nonconstant before deletions. Fix deleted bits arbitrarily.

With positive probability deletions are below $pN/20$, the latter cost is $O(pN A^2)$, and every block started with at least $pb/2$ live bits, by Markov and variance at most pb with $k/(pb)=o(1)$. At least $k/2$ block pairs retain $\lfloor pb/4\rfloor$ positions on both sides. Trim to this size and fix all other bits, keeping $\lceil k/2\rceil$ pairs. Fixed pairs may complement the answer. Loop 1 applies since
$$pNA^2\log^2 N/(pb)^2=O(A^3 k^2\log^2 N/\sqrt N)$$
can be made arbitrarily small after choosing C. Bottom skips become literals even at the top. The comparison contradiction proves the claim.

**OPEN** Superlinear gate count, the exact optimal wire growth, and a stronger depth-four bound by a second simultaneous margin argument.

## 3. PROVED | Geometric search budgets

Any real threshold of s comparisons $[a_i(x)\ge b_i(y)]$ agreeing with $\mathrm{IP}_h$ on uniform inputs with fixed positive advantage has $s=2^{\Omega(h^{1/6})}$. Comparisons allow arbitrary local functions. Take h even by fixing the last pair favorably and correcting a constant. Write $H_{xy}=(-1)^{x\cdot y}$.

**PROVED in 93W, II (Certificate) through V, imported interface.** Put $\epsilon=2^{-260}$. For large even h and the power of two t just above $4l/\epsilon$ for polynomially bounded search length l as below, set $d=t4^h$. Index operators across $(x,\mathrm{ancilla})|y$ with ancilla dimension t. Separation rank counts sums of products of a local operator on each side. There is an integer $g=O(\sqrt h)$ and, for arbitrarily large N, a homogeneous form G of degree 3N with $2^{gN}G$ integral in entries,
$$|G(HI)|\ge1,\qquad |G(M)|\le64^N\|M\|^{3N}$$
in operator norm, where HI has diagonal blocks $H_{xy}I_t$. It vanishes to order at least N/2 on sums of a separation rank $\le2^{\sqrt h/3}$ operator and an ordinary rank $\le\epsilon d$ operator. Order q means all Taylor terms of degree below q vanish. Only block diagonal operators and directions are needed. We may enlarge g to a sufficiently large fixed multiple of $\lceil\sqrt h\rceil$.

### Make the comparisons numerical

Order the joint row and column values of each comparison with ties merged, using $h+1$ bits for zero-based ranks. Write the accepting indicator as equality plus first differing bit tests with equal prefix and the accepting bit order. In every equality check replace the strings by independent uniform labels per distinct string from a polynomial-size alphabet, using the same assignment on both sides. A false equality has probability inverse alphabet size. Take this below half the advantage divided by the number of checks. By union and averaging there is a fixing preserving constant advantage. Each product term has rank at most the alphabet size by grouping equal labels.

Choose top coefficients with unit signed slack on the Boolean vote cube after shifting ties and scaling, oriented to H. They may be taken integral of magnitude at most $(s+1)!$. Indeed the constraint normals span since all Boolean patterns with bias one span. Move along a null direction of tight rows to the next boundary, choosing the sign giving a finite endpoint. This increases tight rank until spanning. Solve there and clear the determinant by expansion. Double the score on the modified sums and add one. The matrix P has rank at most $R=(2sh)^{O(1)}$ and magnitudes between 1 and $2^B$, $B=(2sh)^{O(1)}$, even on errors, by integrality and the number of terms.

Use m independent uniform XOR translates of P, correcting each by row and column signs since the translated IP differs by two linear forms and a constant modulo two. For large constant odd m the majority of translated signs errs on fraction below $\epsilon/8$ for some choice, by variance at each entry and averaging. Denote the matrices by $P_i$.

### Give coarse boundaries wider gaps

Write $L=\log(2sh)$, assume $L\le c h^{1/6}$ with c small, and put $w=\lceil h^{1/4}\rceil$. For each log magnitude search an interval of length $2^q Cw$ starting at $-U$, with U uniform on $[0,2^{q-1}Cw]$, $q\ge1$ least with half-length at least B. Bisect down to width Cw. At scale j, from $q-1$ down to zero, the cut points are odd multiples of $2^j Cw$ minus U. For any value the probability of distance less than
$$w_j=w2^{j/2}$$
from one of these cuts is at most $6\cdot 2^{-j/2}/C$ by counting the intervals intersecting the shift range. Sum over j and m. For C large fix offsets leaving at most another $\epsilon/8$ fraction bad. Good entries satisfy all gaps and have correct majority. Search each matrix in sequence, $l=mq=O(L)$ levels.

At each level of scale j allow a loss in order of $\delta_j N$, $\delta_j=c_1 2^{-j/8}$ with $m\sum_{j\ge0}\delta_j\le1/4$. Set
$$p_j=\lceil 10g/\delta_j\rceil,\quad
D_j=\lceil(p_j+g+4)/(2w_j)\rceil,\quad
b_j=\min(t,2^{\lceil\log(C_1 2^{j/8})\rceil}).$$
Choose the fixed power of two $C_1$ so large that $m\sum_{j\ge0}2^{-j/8}/C_1\le\epsilon/8$. The sum of $1/b_j$ over all levels is at most $\epsilon/8+l/t$. Including all ceilings gives
$$\sum_{\rm levels} b_jD_j
=O(lt+(g/w)\sum_{j\ge0}2^{-j/4})=O(L^2+h^{1/4}).$$
The 1 from rounding each degree is charged at most t, while the precision term uses $b_j\le 2C_1 2^{j/8}$.

### Transfer vanishing down the tree

At each depth give each vertex a block diagonal part of separation rank at most
$$R_*=(R+2)^{\lceil A w\rceil+\sum_{\rm remaining}(2b_jD_j+2)}.$$
Use its blocks only on good entries reaching that vertex. Additionally permit arbitrary error of rank at most
$$t\epsilon/4+\sum_{\rm remaining}t/b_j$$
per good block and free blocks on bad entries. Both rank budgets are integral. At the root the total error including bad blocks has rank at most $(1/4+1/8+1/4+2/8)\epsilon d<\epsilon d$. Also $\log R_*=O(L^3+Lh^{1/4})\le\sqrt h/3$ for fixed large A then small c. Hence the initial order is at least N/2.

Parameterize the next depth by integer polynomials, using sums of products of independent t by t row blocks and column scalars (diagonal projection of each local factor suffices), independent rectangular factors for rank errors and entries for free blocks. On the complex unit polydisc their resulting matrix M and separated parts have norms at most $2^g$, since block norms are bounded by $t(R_*+t+1)$.

For a parent cut $|P_i|<a$, the indicator on good entries differs by at most $2^{-2D_j w_j}$ from $1/f$, $f=1+(P_i/a)^{2D_j}$. On a block of order b the matrix $I_b/f$ is arbitrarily close to a polynomial of degree below b in f plus rank one. Indeed take the rank-one matrix with entries $(f/z)^{i-i'}/f$ and subtract its strictly lower triangle, a polynomial, then let positive z tend to zero. Repeat diagonally in subblocks of size $b_j$. Interpolate the two child separated parts by adding to one their oriented difference multiplied on the left by this approximation. A degree d polynomial in $P_i$ with matrix coefficients costs at most $(R+1)^d$ local products by expanding d factors with an extra constant option, absorbing coefficient matrices on the row side. Thus multiplication fits the parent budget. The extra error has rank at most $t/b_j$ on each good block. Keep the chosen child's original error. Thus for every parameter choice there is a previous-class $M'$ within $2^{-p_j}$ of M, taking z sufficiently small on the finite domain. Bad blocks can be copied freely.

If previous order is Q, expand
$$G(M'+v2^{p_j}(M-M')+uY)$$
for arbitrary block directions Y with entries in the unit disc. Coefficients in u,v are bounded by $2^{4gN}$ by averaging on unit circles using the norm bound. Total degrees start at Q. For each u degree below $Q-\delta_jN$, setting $v=2^{-p_j}$ yields magnitude below $2^{-gN}$ by a geometric sum. These coefficients of $G(M+uY)$ times $2^{gN}$ are integer polynomials in the parameters and Y. Every coefficient has modulus less than one by averaging over their unit circles, hence vanishes. This proves the transfer at all parameter values. In particular the final order is at least N/4.

### Finish on a leaf

Rescale each score by the lower magnitude endpoint there. On $1\le |s'|\le 2^{Cw}$ approximate its sign by
$$\frac{Q(s')-Q(-s')}{Q(s')+Q(-s')},\qquad Q(s')=\prod_{i=0}^{\lceil Cw\rceil}(s'+2^i)^a$$
with a large even constant a. For positive arguments the negative-to-positive ratio is at most $3^{-a}$ by a scale within factor two, other ratios at most one. Apply the multilinear extension of majority (mean on independent signs with given expectations). Error is at most the sum of individual errors by union. For any chosen small constant e this gives error below e/2 at common fraction degree $O(w)$ since m is constant. Use the same inverse construction on subblocks of order $4/\epsilon$ for the denominator and multiply by the numerator. This uses rank $t\epsilon/4$ and fits leaf separation rank by expansion for large A. Copy bad entries exactly. Some leaf-class matrix is within e of HI. Expand toward HI in a norm-one direction. Coefficients are bounded by $(64\cdot27)^N$ on the unit circle since the matrix norm is at most two. Thus $|G(HI)|\le(3N+1)(64\cdot27)^N e^{N/4}<1$ for e sufficiently small and N large, a contradiction.

**EXACT OBSTRUCTION** for this rank accounting. For l inverse steps on subblocks of orders $b_i$ each costing relative error rank $1/b_i$, a total budget $\rho$ forces $\sum b_i\ge l^2/\rho$ by Cauchy, with equality at equal sizes when admissible. This limits only that charge.

**PROVED** For cyclic shifted IP, 93W I gives a constant-or-literal bottom restriction to IP on at least k/2 pairs for $W\le c n^{3/2}/k$ bottom wires, $\log^2(32n)\le k\le n^{1/4}$, small c. Thus $k=\lceil C\log^6 n\rceil$ gives $W=\Omega(n^{3/2}/\log^6 n)$ at depth three by the comparison bound.

## 4. PROVED | Parity inputs to the comparisons

For cyclic shifted IP on two n-bit words with a binary shift, real THR of THR of parities requires $\Omega(n^2/\log^6 n)$ data wires into parities, even with skips or a majority top.

Pick $k=\lceil C\log^6 n\rceil$ left positions meeting at most $kW/n$ parity gates, possible by averaging for W wires. If this is at most $n/4$, require every touched parity's right linear form to vanish over the binary field. Elimination leaves at least $3n/4$ freely assignable right coordinates, others linear functions of them. Some cyclic shift pairs at least $3k/4$ selected left positions to free coordinates by averaging. Fix that shift. Keep just these paired left and free right positions, setting other left and other free right coordinates to zero. The target is IP, touched parities are left functions and untouched ones right functions. Direct inputs remain local. Apply Loop 3 with C large. This also permits arbitrary additional one-sided inputs to the middle and top.

**EXACT OBSTRUCTION** for this one-sided projection. All $n^2$ two-input parities $x_i\oplus y_j$ cost $2n^2$ wires and include a mixed function whenever either side has a nonconstant coordinate and so does the other. Conversely for each shift test all positive count cuts on $\sum_i(x_i+y_{i+s}-(x_i\oplus y_{i+s}))/2$ in the middle, subtracting $n+1$ per mismatching selector bit. Sum alternatingly over levels at the top.

**OPEN** General weight reduction and improved gate counts.

## 5. PROVED | Deterministic counting with a common low-dimensional part

On n uniform bits take polynomially many halfspaces under SYM or THR. All supplied numbers are rational with polynomial bit lengths. Split bits into balanced halves x,y. Supply r common rational affine forms $z=z(x,y)$ and express each bottom score as
$$a_i\cdot z+c_i+R_i,$$
where $R_i$ is affine on just one half, chosen separately per gate. Supply polynomial-size lists covering each residual range on Boolean inputs. Then exact counting takes
$$2^{\lceil n/2\rceil} n^{O(r+1)}$$
bit operations. In particular $r=o(n/\log n)$ permits arbitrary polynomial size with time $2^{n/2+o(n)}$, even with high total rank. Examples of residuals include counts on arbitrary subsets of one half. Ordinary low row rank uses zero residuals and a basis found by elimination.

Make a test for every listed substitution into each score. After clearing denominators make tests strict by doubling and adding one to integral scores. Let m be the number of tests. Regard them as affine in formal real z and use only points avoiding zeros. The attainable strict sign patterns number at most $\sum_{j\le r}\binom mj$. Indeed products of up to r positive-test indicators, including the empty product, span all functions of a pattern. Initially all products suffice by expansion of pattern indicators. For a larger product take a minimal dependence of some of its normals. The same linear combination of scores is constant, so one strict sign assignment on those tests is impossible (force all terms of the opposite sign to the constant, either choice at zero). Expand that impossible indicator as zero. Its full product has coefficient plus or minus one, reducing degree after multiplication by remaining factors. This proves the dimension bound.

Enumerate patterns incrementally trying both extensions. Clear denominators (including in common forms) so specialized scores are integral on Boolean inputs; enumerate strict cells intersecting a closed box containing all Boolean images (from sums of absolute coefficients plus one). This may retain extra cells whose indicators vanish at every input pair. Require each signed test at least t, $0\le t\le1$, and ask for positive t. If possible a maximum exists by compactness and one has spanning tight constraints. Otherwise move in a null direction of tight normals, preserving optimality since both small displacements are feasible, until a new inequality binds. Enumerate intersections of $r+1$ independent boundaries. Solve by rational elimination to express each listed pattern indicator as a combination of short products. All these costs are $n^{O(r+1)}$ in bits. Indeed elimination with pivots has remaining entries ratios of bordered minors by subtracting the pivot block via row operations, and determinant expansion bounds bit lengths polynomially in dimensions and entry lengths.

For each pattern evaluate bottom votes on each half separately using that half's residuals and the listed signs. Accumulate two partial totals, weighted for a threshold. Conditional on the pattern these give the correct top test. Count pairs satisfying that test times each short product and combine linearly. For SYM sum over accepting counts using differences of adjacent threshold tests. Each count asks for at most $r+1$ inequalities of left value versus right value. Rank each coordinate by sorting. Split each query suffix into at most two dyadic intervals per level by following its boundary. Form products across coordinates and join by sorting to right points copied into all their ancestor boxes, multiplying multiplicities per box. This costs $2^{\lceil n/2\rceil} n^{O(r+1)}$ since each point uses one ancestor per level per dimension. Sum over patterns.

## 6. EXACT OBSTRUCTION | Projective symmetrization cannot be realized

Take the two distinct weight sets of 93W VI, with equal power sums of orders 0 through 3 in every residue modulo each $j\le n$. At least one set contains a weight $w>(n+1)^2$ for large n. Indeed the nonzero difference of their generating polynomials has roots of multiplicity at least four at every j-th root of unity, by applying the operator $z\,d/dz$ zero through three times, then solving successively for ordinary derivatives. The number of distinct roots is the number of reduced fractions $a/b$ with $1\le a\le b\le n$. Of all ordered pairs in $[n]^2$, the noncoprime fraction is at most
$$1/4+\sum_{i\ge1}(2i+1)^{-2}
\le 1/4+1/9+1/25+1/49+1/14 < 1/2,$$
by a common prime divisor and integration from i=3 for the tail. At least half the remaining pairs are in the triangle. Four times this lower bound exceeds $(1+c)n^2$ for fixed $c>0$. The degree bound follows by successive linear division.

Here is the geometric obstruction. Suppose a list of columns of weight w on m positions, $1\le w\le m/2$, has uniform single and ordered distinct pair incidences under the uniform column law. If these columns occur among the vote outputs of m affine halfspaces on n bits then
$$(n+1)^2\ge w(m-1)/(m-w)\ge w.$$
Use signs of dot products of m row vectors and column vectors in dimension $r=n+1$ by adjoining a constant and making ties strict on the finite list. Assume $m>r$, else immediate. Perturb rows $v_i$ into general position preserving strict signs. Each new row avoids finitely many proper spans of earlier independent sets, possible in every ball since a nonzero product of linear forms cannot vanish on a ball by univariate root counting successively in coordinates.

One may change coordinates and normalize to unit rows $u_i$ with $\sum u_i u_i^t=(m/r)I$, keeping signs by the inverse transpose on columns. To see this minimize
$$\log\det A,\qquad A=\sum_i 2^{s_i}v_i v_i^t,\quad\sum s_i=0.$$
The determinant is the sum over r-subsets of squared basis determinants times $2^{\sum s_i}$ on that subset, by expanding columns multilinearly and grouping distinct indices (repeats vanish). It grows to infinity since the top r entries have strictly positive sum on the compact unit sphere of the zero-sum space. At a minimum all partial derivatives are equal. Factoring A out of a rank-one update and expanding the remaining determinant gives derivatives $2^{s_i}v_i^t A^{-1}v_i$, summing to r. Write $A^{-1}=T^tT$ by completing squares in the positive definite form. Thus $u_i=\sqrt{m2^{s_i}/r}\,Tv_i$ works.

Put $p=w/m$ and center a random column by subtracting p to give entries $a_i$. For its transformed unit column direction v,
$$\|\sum_i a_i u_i\|\ge\sum_i a_i(u_i\cdot v)\ge p\sum_i(u_i\cdot v)^2=pm/r.$$
The expected squared norm is at most $p(1-p)m^2/(m-1)$ since diagonal covariances are $p(1-p)$ and off-diagonals $-p(1-p)/(m-1)$ by symmetry and fixed sum. Rearranging proves the claim.

In the final nested identity branch of 93W, each weight in its chosen set has a full innermost orbit on a prime-plus-one block. Ordered pairs are uniform since the projective permutations act transitively on ordered pairs (choose representing vectors of the two lines as a basis, then map bases). Here $m>M/\log^2 M$, $M=\lceil n^{3+\delta}\rceil$, $0<\delta<1$, whereas $w\le\lceil n^2\log^2 n\rceil<m/2$. Restricting to those vote positions and those columns contradicts the bound in at least one of the two worlds. Arbitrary embeddings of batch rows as cube points and padding do not help.

### EXACT OBSTRUCTION | Smaller adaptive masks with actual halfspaces

Let D be the next power of two at least $8n^2\log n$, and B the largest power of two with $4BD\le M$. Even on the full uniform n-cube there are indistinguishable threshold layers for each deterministic reader exposing fewer than B positions in total, in arbitrarily many rounds. At every round it may read all joint histograms of the exposed votes and any three others with weight modulo any single $j\le n$. The SYM gap is at least $1/(16(BD)^4)$ and weights at most $4D$.

Use four groups. Independently per group choose a uniform band in [B], an address $a\in[0,D-1]$ by binary bits, and a private uniform sign. Provide D votes per band indexed by $u=0,\ldots,D-1$. Outside the chosen band all vanish. Inside it vote if $a>u$ or if $a=u$ and a specified sign is positive. The reference sign at all sites in a group is its private sign. These are individual halfspaces even if the sign is replaced by a signed majority of three bits. Test $4(a-u)$ plus the signed score of magnitude at most three, subtracting $8D$ per mismatching band bit. Pad unused votes by zeros. Only $O(\log n)$ input bits are needed.

Run the reader on the reference. In each group choose a band missed by every mask. Choose a nonzero vector $(\sigma_u)$ over $\{-1,0,1\}$ with sums zero in every residue bin for all $j\le n$. Indeed subset bin counts use at most $\sum_{j\le n}j\log(D+1)<D$ bits of information, so subtract two distinct colliding subsets. In each missed band at sites with nonzero coefficient replace the private sign by $\sigma_u t_i$ for group i. Here the four $t_i$ are majorities of three fresh common signs with respectively no negations or any two negations. They are uniform on the eight tuples of product minus one. For input all plus the output has one plus, and flipping an even number permutes the location of this plus through all four choices. Overall negation supplies their opposites. Hence every triple is independent uniform.

Conditional on addresses and bands, only the tie sites use signs. Unless all four ties are switched their joint law is unchanged. When all switch, write their positive indicators as bits $b_i$. The difference of modified and reference probabilities at a bit tuple is
$$-2^{-4}\prod_i \sigma_{a_i}(-1)^{b_i}$$
by the parity law. All masked bits are then zero. Some group is missed by the three additional probes. Summing its address and bit for the weight generating polynomial contributes
$$(1-z)\sum_a \sigma_a z^a,$$
zero after reducing exponents modulo j. This proves equality of all specified readings and hence inductively of adaptive choices. Without probes the full weight difference polynomial is minus the fourth power of that factor divided by $16(BD)^4$. A nonzero coefficient proves the gap by accepting its weight alone.

**OPEN** The general full-budget adaptive collision problem for realizable votes, unrestricted CAPP or corresponding complexity class separations beyond the stated 7/2 and 5/2 frontiers, and further improvements of the comparison exponent.
