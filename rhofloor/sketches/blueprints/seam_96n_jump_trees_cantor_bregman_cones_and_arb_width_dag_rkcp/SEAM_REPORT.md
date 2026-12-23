# 96N | Ordered jumps, spectral layers and sparse semantic errors

**PROVED.** Logs binary except $\ln$. For finite entrywise nonnegative $M$, $\rho_e$ is minimum real PSD order giving traces within $(1\pm e)M$, $0<e<1$. An entrywise sum of squares costs $\le$ their total rank via outer products in separate blocks.

## 1. PROVED | Compressing an ordered jump tree

Take a finite binary search tree of distinct real locations $u_v$, with positive jumps $m_v$. All left descendants precede the node, all right descendants follow it. Write $T_v$ for its subtree. Assume fixed $C\ge1$, $0<\theta<1$ and

* the total mass $l$ generations below each $v$ is at most $C\theta^l m_v$,
* for any strict ancestor $a$ of $v$ and $w\in T_v$,
  $|u_w-u_v|\le C|u_v-u_a|$.

For a sample $x$ put $b_v(x)=1_{x>u_v}$ with either bit allowed at equality, representing a chosen slope before or after the jump. Then
$$S(x,t)=\sum_{b_v(x)\ne b_v(t)}m_v|x-u_v|,\qquad
\rho_e(S)\le C'(C,\theta,e).$$
Expand each hinge of $\sum m_v(x-u_v)_+$ to get this slack. Mix column factors for intermediate slopes.

**PROVED (one coordinate curve).** On any finite set there is $V$ of dimension $p(e)$ with
$$\left|\|V(x)-V(y)\|^2-|x-y|\right|\le (e/4)|x-y|.$$
Use dyadic Haar functions ($\pm h^{-1/2}$ on successive halves of length-$h$ cells, $h=2^j$, zero elsewhere). Differences of primitives based at 0 integrate over an interval of length $D=|x-y|$. Their squares sum to $D$ by telescoping squared norms of cell averages of its indicator. Orthogonality gives the gain per refinement, coarse norms squared are $\le D^2/h$, fine averages err only in two boundary cells.

At $D>0$ only two coefficients per scale can be nonzero, bounded by $\min(\sqrt h,D/\sqrt h)$. Outside $2^{-J}D\le h\le2^JD$ their absolute sum is $\le20\cdot2^{-J/2}\sqrt D$ geometrically. Sum primitives by $j\bmod(2J+2)$ and cell index $\bmod(2^J+4)$. Sums converge absolutely by comparison to 0. Central coefficients occupy distinct coordinates as endpoint indices differ by $\le D/h+1$. Norm changes by $\le2$ times the tail. Choose large $J(e)$, giving also $\|\Delta V\|\le2\sqrt D$.

**PROVED (signs with a uniform tail bound).** Give nodes any finite coloring. For each depth, color and bucket $2^{b-1}<m_v\le2^b$ order the nodes by location. Choose signs $\xi_v$ greedily to oppose the current signed sum of $\sqrt{m_v}$, keeping its absolute value $\le2^{b/2}$. Any consecutive portion has all its partial sums bounded by $2\cdot2^{b/2}$. Use the vector with blocks indexed by colors
$$H_c(x,t)=\sum_{v:\,c(v)=c}\xi_v\sqrt{m_v}\,(b_v(x)-b_v(t))(V(x)-V(u_v)).$$
Each scalar coordinate has rank at most four by expansion. On the active interval of nodes the bit differences have common sign.

Consider active nodes of $T_v$ exactly $l$ levels below $v$, all within $D$ of $x$. In a bucket and color they are consecutive above. For $s>0$ such nodes, summation by parts gives norm $\le$
$$2\cdot2^{b/2}(2\sqrt D+2\sqrt{(s-1)D})\le8\sqrt{s2^bD}.$$
Indeed successive location gaps sum to $\le D$ on this one side of $x$. Squaring and summing over colors bounds the bucket norm by $8\sqrt{2D M_b}$ for bucket mass $M_b$. For $T=C\theta^l m_v$, buckets $2^b>2T$ are empty. On $T2^{-2l}\le2^b\le2T$ Cauchy gives $\sum\sqrt{M_b}\le\sqrt{(2l+3)T}$. Below that, summing $\sqrt{2^l2^b}$ geometrically costs $\le4\sqrt T$. Thus generations $l\ge P$ with the same distance bound have norm $\le$
$$F_P\sqrt{m_vD},\quad F_P=12\sqrt C\sum_{l\ge P}(\sqrt{2l+3}+4)\theta^{l/2}\longrightarrow0.$$
The scalar slack is $\le C\theta^P m_vD/(1-\theta)$. Both estimates are independent of color count.

**PROVED (two roots suffice).** For a nonempty active interval take its shallowest node $a$. It is unique and contains the interval in its subtree, since the least common ancestor of two nodes lies between them. Suppose $x\ge t$. Group $a$ with the active nodes to its right, each within $D_a=x-u_a$ of $x$. If any active nodes are to its left, let $b$ be their shallowest. They all lie in $T_b$ and are within $D_b=(1+C)(x-u_b)$ of $x$ by the ancestor assumption. The path from $a$ to $b$ is left then only right steps, since a further left step would put its parent in the active left portion. For $x<t$ reflect the order and distances. Equal locations give zero slack and vector. In either orientation $\sum_{v=a,b}m_vD_v\le(1+C)S$, omitting missing roots.

Color so the first $P$ generations (depths $0\ldots P-1$) of each root in any such pair get distinct colors on their union. Join two distinct nodes if they coexist in any such union or single neighborhood. Process by increasing depth. For a node $w$, $\le P$ roots' first $P$ generations contain it. If that root is the lower $b$, $\le2$ upper roots exist (by last left or right step to $b$). If it is the upper $a$, a lower root whose neighborhood has an earlier node lies within $P$ steps below $a$ ($\le2^{P+1}$ choices). Each neighborhood has $\le2^P$ nodes. Greedy coloring uses $\le1+P(3+2^{P+1})2^P$ colors.

Keep the first $P$ generations per group. Their squared vector norm approximates their slack within relative $e/4$ by distinct colors. Discarded slack is $\le(1+C)C\theta^P S/(1-\theta)$ and discarded norm $\le F_P\sqrt{2(1+C)S}$. Choose $P$ so these are $\le eS/4$ and $e\sqrt S/10$. Squared norm changes by $\le(2\sqrt{1+e/4}+e/10)eS/10$, proving the claim including zeros.

## 2. PROVED | Continuous singular curvature and limits

Uniform order passes to finite limits. Compress to row ranges' span and maximize determinant on the row convex hull (positive at their average for nonzero families). Congruence and inverse congruence normalize the maximizer to identity preserving traces. Differentiating toward each row bounds its trace by order. Column traces are bounded by maximum output since identity is a row mixture. Pad and pass to a convergent subsequence. Hence summable bounded trees follow by truncation.

In particular split every interval of a Cantor construction into two endpoint children, with an open middle gap. Assume each child length is positive and $\le r<1/2$ times its parent length and both child probabilities conditional on the parent lie in $[\delta,1-\delta]$, $\delta>0$. Start on $[0,1]$ with probability one. The limit law of the nested point exists by shrinking lengths and has no atoms since path masses vanish. Its cumulative function $g$ is continuous. For $f(x)=\int_0^x g(s)\,ds$ on $[0,1]$,
$$\rho_e\big(f(x)-f(t)-g(t)(x-t)\big)=O_{r,\delta,e}(1).$$
Indeed place an inverse jump at the constant value of $g$ on each gap with mass equal to gap length. This is a binary search tree in probability coordinates. Depth-$l$ descendant lengths total at most $(2r)^l$ times the node interval length, itself at most the node gap length divided by $1-2r$. In its probability interval the jump lies at distance at least $\delta$ times the interval width from either end, with all ancestor jumps outside the interior. This verifies both assumptions.

The gaps exhaust Lebesgue length since total remaining length tends to zero. The original slack integrates $|g(s)-g(t)|$ between $x,t$. Each gap contributes its traversed length times the distance of its jump from $g(t)$. This is exactly the transposed jump formula with row $g(t)$ and column $g(x)$, using the fraction of a gap traversed up to $x$ as the bit at equality. A gap containing $t$ has zero integrand. This proves the assertion, including gap endpoints and arbitrary biased branching.

**EXACT OBSTRUCTION.** If all atoms are equal their number is at most $C/(1-\theta)$ under the tree hypothesis by summation. For a separate barrier take $x=0,t=2^{h+1}$ and masses $2^{-i}$ at $2^i$, $1\le i\le h$. The slack diagram of strips of width $2^{-i}$ and height $2^i$ has area $h$. An inscribed axis-parallel rectangle starting in strip $j$ has area $\le2^j\sum_{i\ge j}2^{-i}=2$. Even half coverage needs $\ge h/4$ rectangles.

**PROVED.** For the literal closed-interval integral include both endpoint-slope copies of each atomic column $t$ in Loop 1 and average their PSD column factors (strict-interior atoms count twice, an atom at $t$ once for $x\ne t$, and $x$ zero). Append $R(x,t)=\sum_v1_{t=u_v}\sqrt{m_v/2}(V(x)-V(u_v))$: at most one term per column, so each coordinate has rank $\le2$ (extra order $\le2p(e)$), recovering the missing half within $e/4$ while preserving exact zeros. Truncation handles summable trees.

**OPEN.** Arbitrary curvature and the universal rank-three dichotomy remain unresolved.

## 3. PROVED | A range-free test on the entire column cone

For any nonzero rank-$d$ input write $M=UZ$ with $U$ of full column rank. Form the finite list $w$ of rays from independent sets of $d-1$ rows of $U$ by taking a nonzero common null vector and retaining a sign with $Uw\ge0$ if possible. Use one representative per ray. Define $D_*$ as the infimum over positive row scalings of the worst within-vector ratio of positive coordinates of the scaled $Uw$. Equivalently the entries before scaling are absolute determinants obtained by appending a row to the defining set, up to ray scaling, by cofactor expansion. Then
$$\log(1+\rho_e(M))=O(\sqrt{D_*}\log(2/e)\log(2d)).$$
Separate ray palettes can use separate scalings and add orders. Thus polynomially many palettes of $D_*=O(d)$ preclude $2^{\Omega(d^\alpha)}$ at fixed $e,\alpha>1/2$.

Indeed the slice $Uz\ge0,\ \sum_i(Uz)_i=1$ is compact by injectivity. At fewer than $d-1$ independent tight rows there is a nonzero direction preserving them and the sum. Move in both directions to the endpoints, gaining an independent tight row at each. Recursing expresses every slice point as a convex combination of listed normalized rays. Hence it suffices to factor the ray matrix, mixing column factors with the same nonnegative coefficients. For multiple palettes allocate each ray once and undo row scaling separately. Take ratios within twice the infimum and rescale columns to minimum positive 1.

**PROVED (polynomial used here and below).** For $D\ge2$ put $j=\lceil\sqrt D\ln(32/e)/2\rceil$. There is a polynomial $P$ of degree $\le j$, $P(0)=0$, with $|P(u)^2-u|\le eu/4$ for $1\le u\le D$. Set $z(u)=(D+1-2u)/(D-1)$. The cosine recurrence gives the polynomial $T_j(\cos t)=\cos(jt)$ and $T_j(\cosh t)=\cosh(jt)$. Integrate
$$P(u)=\frac{2u}\pi\int_0^\infty\frac{1-T_j(z(u))/T_j(z(-v^2))}{u+v^2}\,dv.$$
Cancellation gives polynomial integrands including at removable roots. Coefficients are integrable by interpolation at $j+1$ points in $[1,D]$. The uncorrected integral gives $\sqrt u$ there by arctangent. The relative correction is at most $2\exp(-2j/\sqrt D)\le e/16$ since $\operatorname{arcosh}z(0)=\ln((\sqrt D+1)/(\sqrt D-1))\ge2/\sqrt D$. Squaring proves the claim. Entrywise polynomial evaluation on a rank-$d$ matrix costs rank at most $(1+d)^j$ by expanding products, proving the cone test.

For $d\ge2$, $U$ listing binary words and $Z$ permuting $(1,T,\ldots,T^{d-1})$, $T>1$, transposition differences and one column span. Singletons force the orthant so $D_*=1$, yet two singleton rows against reversed permutations give scaling-invariant cross ratio $T^{2d-2}$.

## 4. PROVED | Signed spectral layers with no global range bound

Suppose on every entry of a rank-$d$ matrix
$$M_{xy}=\sum_{l=1}^m \lambda_l\operatorname{tr} H_l(x,y),\qquad
H_l(x,y)=\sum_{a=1}^p u_{la}(x)V_{la}(y)$$
with real symmetric $q$-square pencils, $\lambda_l>0$, and all spectra in $[-h,0]\cup[1,D]$, $D\ge2,h\ge0$. For each pair the first nonzero matrix must be PSD. No common eigenbasis is required. Let
$$A=4(j+1)\sqrt D\exp(2j\sqrt{(1+h)/(D-1)}),\qquad
\lambda_{l+1}/\lambda_l\le\beta=\frac{e}{32q(1+h+D+A^2)}.$$
Then $\rho_e(M)\le m q^2 (1+p)^j$. In particular $D=O(d)$ and polynomial $m,p,q$ rule out exponents above $1/2$ for this model even for $h=O(d)$ and arbitrarily fast grading. For bounded $h$ a polynomial scale separation suffices at fixed error.

Expand $P$ in $T_i(z(u))$. On $[1,D]$ its magnitude is $\le2\sqrt D$. Cosine orthogonality on $[0,\pi]$ bounds each coefficient by $4\sqrt D$. For $-h\le u\le0$, $\operatorname{arcosh} z(u)\le2\sqrt{(1+h)/(D-1)}$ via $\cosh t\ge1+t^2/2$, so $|P(u)|\le A$. Replace each trace by $\|P(H_l)\|_F^2$. Diagonalization gives relative error $\le e/4$ on the leading trace $s\ge1$. In its weight units, absolute true and approximant tails together cost $\le q(h+D+A^2)\beta/(1-\beta)\le e/16$. The true sum is $\ge s-e/16$ in those units, giving relative error $<e$; all-zero pairs stay zero. Each matrix coordinate of $P(H_l)$ expands in ordered products with scalar row factors and matrix column products, of rank $\le(1+p)^j$, proving the bound.

**PROVED.** On binary words of length $m\ge3$ take $b_i=x_i\oplus y_i,b_0=0,H_i=b_i-b_{i-1}(1+x_i y_i),\lambda_i=\beta^{i-1}$. Here $p\le6,h=D=2$, leading value 1 off diagonal. Rank is $O(m)$ and $\ge m-1$ since row monomials $x_{i-1}x_i$ have independent coefficients $-\lambda_i(1-2y_{i-1})y_i$ by distinct quadratic terms (extract coefficients by bit differences). Rows $0^m,10^{m-1}$ against their last-bit flips give diagonals $\lambda_m$, off-diagonals $\ge1-e/16$, forcing rescaled range $\ge(1-e/16)/\lambda_m$ by cross ratio even inside one block.

**OPEN.** Unrestricted growth above the square-root exponent.

## 5. PROVED | Uniform control of exceptional sections

For infinitely many edge counts $n$ construct bounded-occurrence 3-CNFs of size $N=\Theta(nL^6)$, $L$ any sufficiently large power of four. Loop 6 excludes binary semantic DAGs of $\le2^n$ nodes modeled per node by exhaustive disjoint partitions into $\le2^n$ row parts, each with $\le2^n$ column classes, one comparison per product, allowing joint uniform error $\le M^{-37}$, $M=2^{10n}$ (including $M^{-40}$ per row). Fixed $L$ gives $2^{\Omega(N)}$, $L=\Theta(n^4)$ gives $2^{\Omega(N^{1/25})}$.

**PROVED (formula and local laws).** Put $\eta=10^{-4},d_0=\lfloor\eta n\rfloor$. On $v$ vertices take 16 independent uniform permutations, making an undirected edge per image and dropping loops. Some choice has at least $j$ outgoing edges for every set of size $j\le v/2$. The failure union bound at $j$ is
$\binom vj\binom{16j}j(j/v)^{15j}\le(16\exp(2)/2^{14})^j$
by sampling without replacement, summable to less than one. Replace each vertex by a 32-cycle with separate ports for incident edges. This connected degree-2-or-3 graph has $32v\le n\le48v$ edges. After deleting $\le d_0$ edges there is a component with over half the vertices. Indeed discard cycles damaged internally and omit the deleted external edges. At most $33d_0$ original edges are lost. If each remaining component had $\le v/2$ cycles, original exits summed over them would be at least $v-d_0>66d_0$, impossible.

Assign binary vertex charges of odd total and demand incident edge XOR equal the charge. For each set $I$ of at most $d_0$ edges, toggle the charge at one vertex in the giant after deleting $I$, solve on the full graph uniformly, and project to $I$. Solutions exist by assigning non-tree bits freely and eliminating spanning-tree leaves. Moving the toggle within that giant flips a path off $I$, bijectively. Nested giants give consistent marginals. Safe patterns are those of positive probability, each of mass at least $2^{-|I|}$ by uniformity on an affine binary space. They extend safely to any larger allowed set. With $\chi_S(z)=(-1)^{\sum_{i\in S}z_i}$ let
$$D(z)=\sum_{|S|\le d_0}\mathbb E_{\rm local}\chi_S\,\chi_S(z).$$
Orthogonality gives those marginals under density $D$ against uniform bits, and $|D|\le2^n$.

Fix a power of two $K$ with $K^{\eta/2}>2^{700}$. The private grid has independent uniform inputs. Per edge Alice has $(\kappa,l,p,r)\in[K]\times[L]^2\times\{0,1\}$ and Bob bits $y_{c,l,p}$ for all addresses. The edge bit is $z=r\oplus y_{\kappa,l,p}$. For each vertex and incident address tuple Alice computes its active indicator and her incident parity of $r$ bits. Bob computes the incident addressed XOR for that tuple. Forbid each inconsistent combination of active indicator 1 and these two parities by a clause. Use private AND, XOR and copy gates encoded by forbidding each incorrect truth-table row, clauses of width at most three. Decode each address by a binary prefix tree of $O(KL^2)$ gates. Copy trees bound fanout at linear cost in uses. There are $\Theta(n)$ degree-three vertices by expansion on singletons, giving the stated size. Gate consistency forces the contradictory XOR system. On the private grid evaluate all gates honestly, so each initial failure set is empty or forces one named violation.

**PROVED (cells).** A random frame chooses independent marks $p^*_{i,c,l}\in[L]$ and bits $m_{i,c,l}$ for each $L$-bit array $(i,c,l)$ in group $(i,c)$ sharing label $\sigma_{i,c}$. Given selector $\kappa$, row cell $R(s)$ leaves each $l$ free and sets $p=p^*_{i,\kappa_i,l},r=m_{i,\kappa_i,l}\oplus s_i$. Column cell $C(\sigma)$ fixes each marked bit to $m_{i,c,l}\oplus\sigma_{i,c}$, leaving others free. Write $[f]$ for the uniform cell mean. Under independent uniform frame, labels and selector each side keeps its original marginal, and $z=s\oplus\sigma_\kappa$ on products.

**EXACT OBSTRUCTION.** At fixed frame two marks in different arrays of one group $(i,c)$ have deterministic XOR even after mixing labels.

**PROVED (high moments).** Set $q=(\log L)/2$, $r_*=101/100$. For every Bob event of probability $p$,
$$\mathbb E_{F,\sigma}[1_E]^q\le p^{q/r_*}.$$
In one array $(i,c,l)$ the averaging operator conditions on a uniform coordinate of a uniform $L$-bit string and its value. For nonnegative input of mean one let $u_i$ be its first parity coefficients. The outputs are $1\pm u_i$. Under the input density the relative entropy $H$ against uniform is at least $\sum_i u_i^2/2$. Indeed the difference from the sum of marginal entropies relative to uniform is the relative entropy against the product of marginals, nonnegative by Jensen, and $((1+u)\ln(1+u)+(1-u)\ln(1-u))/2$ has second derivative $\ge1$. Thus the output $q$-moment is $\le1+2^{q+1}H/L$ by binomial expansion. The input $r_*$-norm to power $q$ is $\ge\exp(q(r_*-1)H/r_*)$ by Jensen under the density. This proves contraction for large $L$ by homogeneity. Tensorize by applying the bound in one array, swapping outer $q$ and inner $r_*$ norms by the $L^{q/r_*}$ triangle inequality and iterating; observed values are independent uniform across arrays over random masks, even given labels.

Delete initially any row whose error section exceeds $M^{-36}$ at any node, losing at most $2^n/M$. For every remaining row and node simultaneously, except on frame probability $<2^{-5n}$,
$$\|[1_{E_x}]\|_{L^2(\sigma)}\le M^{-33}.$$
Indeed use monotonicity of norms and Markov, costing at most $(2KL^2)^n2^n M^{-(36/r_*-33)q}$ in total. This is below the stated bound for $L$ large compared to $K$. No union over selectors remains.

**PROVED (small positive certificates).** Write $B=M^{100}$. Choose a constant $c>0$ so $4c<\eta/3$ and at most $2^n$ partial assignments on $Kn$ bits have width $\le2k$, $k=\lfloor cn\rfloor$. This follows by bounding the count by $u^{-2k}(1+2u)^{Kn}$ for small fixed $u>0$ then small $c$. Increase the lower bound on $L$ so
$$\sum_{i>k}\binom{Kn}i(2/\sqrt L)^i\le 2^{Kn}(2/\sqrt L)^{cn}\le B^{-50}.$$

For $A=M$ or $B$ and a list of $t$ nonnegative functions $f$ on one side there is a common weight $0\le w\le1$ with $\Pr(w<1)\le t/A$. For each $g=wf$ there is a nonnegative sum $J_g$ of width-$\le k$ label cylinders, coefficients depending on frame (also selector on rows), with $J_g\le[g]$ everywhere. Except on random cell probability $\le2/A$ per function,
$$[g1_U]\le A^2[g][1_U]^{1/12}\quad\text{for all subsets }U,\qquad [g]\le(1+4/A)J_g.$$

To see this minimize $\sum_f\mathbb E\ln(\xi+[wf])-A\mathbb E\ln w$ over $0<w\le1$, $\xi>0$. The penalty ensures attainment. Differentiating in $\ln w(x)$ gives the sum of conditional means given member $x$ of $g(x)/(\xi+[g])$ at most $A$, equality at deficits. Averaging gives the deficit bound. Pass to a convergent subsequence as $\xi\downarrow0$, keeping the bound since strict deficits persist. Each quotient $g/(A[g])$ now has both conditional means at most 1 (zero quotients set to zero).

Conditional on any shared selector the coupling is a product of lookups plus independent extras. Rows look up $(p^*,m\oplus s_i)$ at $l$ in the shifted frame tables, column cells look up Bob bits at marks. Shifted symbols are independent of labels. Arrange indices in squares modulo $\sqrt L$. Reveal horizontal, vertical or slope-one lines through indices with their symbols jointly across blocks as $W_1,W_2,W_3$. Given the index end these are jointly independent by disjointness elsewhere, given tables pairwise independent by uniform offset pairs. Given one reveal the ends are independent by uniform indices on lines.

For factors $a,b\ge0$ on index and table with both conditional means of $ab$ bounded by 1 let $a_i,b_i$ be their means given $W_i$. Then $Q=a^3b_1b_2b_3$, $P_i=ab/(a_ib_i)$ (0 when $a_ib_i=0$, where $ab=0$ a.s.) and $R_{ij}=b^2a_ia_j$ ($i<j$) have means $\le1$. For $P_i$ condition on the reveal. For $Q$ condition on the index end, where each $b_i$ averages to the conditional mean of $b$ by conditional independence given $W_i$. For $R_{ij}$ reverse ends. Hölder on $(QP_1P_2P_3)^2R_{12}R_{13}R_{23}=(ab)^{12}$ gives $\mathbb E(ab)^{12/11}\le1$. Apply to the quotient and use Markov at $A$ on its conditional moment in the cell. Hölder within the cell gives the first certificate inequality except with probability $1/A$.

Split $g$ into bins $g_j$ at $2^{j-1}<g\le2^j$. Average one fresh label block at a time. For values $u_0,u_1$ of the two conditional averages retain $\min(u_0,u_1)$ free and each excess fixing its label. Group by set of positions fixed, keeping their bit values as variables on disjoint cylinders. A free step contracts root mean square by Jensen. A fixed step costs at most $2/\sqrt L$ times the prior root mean square since each excess is bounded by $|u_0-u_1|$. On rows this difference averages $L$ independent centered differences over marks and masks, each second moment at most four times the corresponding input second moment. On columns expand the input in orthonormal bit parities. Only subsets of marks survive averaging and odd subsets survive differencing with factor two. Distinct surviving characters are orthogonal over masks and each nonempty set survives with probability at most $1/L$. These arguments condition on earlier frame blocks and untouched inputs, then average, including row selectors.

Discard paths fixing more than $k$ bits. Their summed root mean square per bin is at most $B^{-50}\|g_j\|_2$ by the displayed binomial bound. Combine retained equal cylinders into $J_g$. At positive mean, bins with $2^j>A^{36}[g]$ together cost at most $2[g]/A$ by within-cell Markov and the first inequality. Except with probability at most $B^{-100}A^{78}\sum_j2^{-2j}\|g_j\|_2^2\le1/A$, every discarded bin amount is at most $2^jA^{-39}$ by squared Markov. For remaining bins sum this geometrically to $2A^{-3}[g]$. This proves the second inequality for large $n$, with zero means automatic.

## 6. PROVED | First witness with errors

Assume a DAG as in Loop 5 of $\le2^n$ nodes, final failure full, leaves initial, each inference failure covered by its two premises. Replace the final model by $1>0$. Process premises first. On each model product use scores $-a(x),b(y)$ for failure $a(x)>b(y)$, masked to the corresponding parts intersected with pre-node survivors. For each score separately apply the certificates at $M$ to $f=F^{-i}$ on its $i$th distinct increasing value, zero outside, $F=2^{3n}$ times side cardinality $H$. Delete deficits after each node on both sides.

In a successful cell a masked survivor of index $i$ gives $[g]\ge F^{-i}/H$. On rows some satisfied term contributes $\ge F^{-i}/(2H2^n)$ by the cylinder count. Fixing its $\le k$ bits ensures a pre-node masked row of index $\le i$ in every agreeing cell since worse indices contribute at most $F^{-i-1}$. On columns the pre-node prefix through $i$ has cell mass $\ge M^{-25}$ by the first inequality since it contributes at least half the mean.

Mark column thresholds at first crossings of multiples of $M^{-60}$ of whole-side mass, including an empty sentinel. Open gaps including the tail have mass $\le M^{-60}$, hence cell mass $<M^{-26}$ except with probability $\le2M^{60}M^{-(60/r_*-26)q}<M^{-2}$ per score by Loop 5. Keep these prefixes $P$ and their intersections with pairs of premise column classes over both premise row parts. There are $\le2^{7n+1}(M^{60}+1)<M^{61}$ tests. Scale all indicators together at $B$ with weight $\pi$, writing $A_P=[\pi1_P],J_P=J_{\pi1_P}$.

A good column cell satisfies all column certificate and gap bounds and $[1_{\pi<1}]<M^{-26}$. Failure probability is $<2^{-6n}$ by union over $\le2^{3n}$ products and $<M^{61}$ tests and Markov since $\Pr(\pi<1)\le M^{-39}$. Row success requires all row bounds at every $s$ and a final survivor in $R(0)$, failing with probability $<2^{-5n}$ by union and total deletions. Fix a frame satisfying Loop 5's section bounds, with good labels $G$ of mass $\ge1-2^{-4n}$, row success on over half the selectors and fraction $\le2^{-3n}$ of column labels having no final survivor. This follows by Markov since expected depleted fraction is $\le2^{3n}/M$.

In uniform label $L^2$ project by $\Pi$ onto the span of
$$1_G w1_T\chi_U,\quad w\in\{1,A_P,A_P/J_P\},$$
using all tests (ratio 1 at zero denominator), width-$2k$ or smaller cylinders $T$ and sets $U$ selecting one bit per edge on fewer than $n-d_0/2$ edges. Dimension is $\le2^{614n}K^{n-d_0/2}$ by counting. The space ignores selectors, so orthonormality of full selector characters $\chi=\chi_{\{(i,\kappa_i)\}}$ gives mean squared projection at most this dimension over $K^n$, below $2^{-10n}$. Choose a successful selector with $\|\Pi\chi\|_2\le2^{-4n}$. Put
$$L_s(h)=\mathbb E_\sigma 1_G\chi(\chi-\Pi\chi)D(s\oplus\sigma_\kappa)h.$$
This annihilates $w1_T$ when selected bits of $T$ induce unsafe outputs. Indeed multiply $D$ by the selected restrictions. Fourier coefficients through degree $d_0-2k$ vanish by local consistency. Multiplying by $\chi$ complements remaining selected frequencies into projection range, retaining unselected restrictions. Conversely each term of $J_P$ safe on its selected bits contributes at least half its coefficient times $2^{-k}$ to $L_s(A_P)$. Expand on $G$ using the ratio. Before ratio, restriction to $G$ and projection correction, local laws and independent unselected bits give at least $2^{-k}$ per unit coefficient. Change is bounded by $2^n(4/B+2^{-4n}+2\|\Pi\chi\|_2)$ by Cauchy. Unsafe terms vanish.

A witness is a pre-node surviving row $x\in R(s)$ with $a(x)>t$ for a marked prefix through $t$ in its product and $L_s(A_P)>M^{-30}$. At a witness-free node take any post-node surviving $x\in R(s)$ (at the chosen frame and selector) and column class; its row certificate fixes edges $I$. No post-node surviving $y\in C(\sigma)$ ($\sigma\in G$ safe on $I$) in that class can give model failure. Otherwise the marked prefix through the largest marked threshold $t\le b(y)$ has $A_P\ge M^{-25}-2M^{-26}$ there; some satisfied term has coefficient $\ge M^{-27}$. Extend the safe pattern to its selected edges plus $I$, adjusting $s$ off $I$. The row certificate yields a pre-node row $x'$ with $a(x')\ge a(x)$ (weakly smaller $-a$ index), giving a witness. This replacement concerns only the model. The full final node thus has a witness since safe labels for its survivor's certificate have mass $\ge2^{-k}$, exceeding bad plus depleted fractions.

At the earliest witness partition $P$ by both premise classes for that row. On each intersection retain only labels safe on the union of the two corresponding row certificates. This preserves the functional by annihilation on unsafe patterns of at most $2k$ bits. At a leaf instead retain safety on the named incident edges, which forces satisfaction since the isolated vertex lies outside the giant. On retained good cells every member of the intersection must be exceptional at conclusion or either premise. Indeed the conclusion model fails, while both premise models hold by witness-freeness and survival through the premises. At leaves actual failure is impossible. Summing retained indicators **before estimating**, disjointness bounds their weighted cell mean by the sum of at most three error section means. Cauchy bounds the functional by $2^n(1+2^{-4n})3M^{-33}<M^{-30}$, a contradiction.

**PROVED / EXACT OBSTRUCTION.** A failed pair of affine inequalities splits on private inputs into two comparisons. Within each chain of column score pairs failure is a prefix, hence one comparison. Width bounds chain count by sorting lexicographically and grouping by longest strictly decreasing second-coordinate subsequence ending there. Equality on $L^n$ labels needs $\ge L^n/b$ classes somewhere with $b$ row parts by nesting of column neighborhoods. As private scores, use Alice's $l$ word and Bob's $\log L$ disjoint bit-pair XORs per edge in one array (uniform in every cell as each pair has a free bit); raw-variable affine scores either use $\log L$ raw Bob bits per edge (same row error and width) or add $O(n\log L)$ private XOR gates to the formula. Equality uses opposite label comparisons with half-unit shifts and has row mass $L^{-n}\le M^{-40}$ for large $L$, so even the empty model suffices.

Even-power sampling alone cannot detect equality of integer labels from forms $1/2\pm(i-j)$ by concentrating on matches. Every product of nonnegative even powers is minimized on matches, so under uniform independent labels reweighting by any normalized such product or mixture gives match probability at most $L^{-n}$. This concerns only direct sampling.

**OPEN.** Unrestricted semantic DAG $R_2(\mathrm{CP})$ and more general power-based reductions remain open.
