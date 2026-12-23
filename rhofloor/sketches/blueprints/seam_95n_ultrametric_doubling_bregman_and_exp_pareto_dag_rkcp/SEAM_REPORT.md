# 95N | Directed scales and two-premise partitions

**PROVED (conventions).** Write $\rho_e(M)$ for the least real PSD order giving entrywise traces in $(1\pm e)M$ ($0<e<1$, finite inputs). A real matrix $H$ of rank $r$ with $|H-\sqrt M|\le e\sqrt M/3$ entrywise suffices for order $r$. Factor $H_{ij}=u_i^Tv_j$ and take outer products, since $2e/3+e^2/9<e$. Logs are binary unless marked.

## Loop 1 | Directed trees

**PROVED.** Index leaves by $h$ bits in numerical order, level 1 least significant. For top differing bit $l$ let $U_{ij}=M^{2l+[i<j]}$, diagonal zero, $M\ge1$. For $h\ge1$ its ordinary rank is $2^h$. For every $m>1$,
$$\sup_{h,\ M\ge m}\rho_e(U)<\infty.$$
For $M\downarrow1$ and $h\to\infty$ the order diverges.

**Proof.** For the two identical diagonal blocks $V$, off-blocks $a11^T,b11^T$, $a=Mb,\ b=M^{2h}$, let $s=1^TV^{-1}1$. At height one the inverse exists and $1^TU^{-1}1=1/M^2+1/M^3$. Inductively $s>1/M^{2(h-1)}$ so $as,bs>1$. A null vector's half sums solve $X+asY=Y+bsX=0$, forcing both halves zero. For input all ones both right sides become $s$, giving
$$1^TU^{-1}1=s((a+b)s-2)/(ab s^2-1)>1/b$$
by $(bs-1)^2>0$. 

Put $d_l=j_l-i_l$. For $M$ large use
$$H=\tfrac{1+\sqrt M}2\sum_{r=0}^1\left(\sum_{l\equiv r\bmod 2} M^{l/2}d_l\right)^2+
\tfrac{\sqrt M-1}2\sum_l M^l d_l.$$
At top difference $l$ divide by $M^l$. The parity containing $l$ has normalized tail at most $1/(M-1)$, the other at most $\sqrt M/(M-1)$. Thus for $M\ge4$ the total square differs from 1 by at most $2/(M-1)+(1+M)/(M-1)^2\le6/M$. The signed sum differs from $d_l$ by at most $1/(M-1)$. Error is at most $8/\sqrt M$ against target 1 or $\sqrt M$. Rank at most 8 follows by expansion. Take $M\ge B=(24/e)^2$.

For $m\le M\le B$, take $P$ large, residue $r\bmod P$, and word $w$ of the next $P-1$ more significant bits (zero-padded). For $n=2,3$ set $f^{(n)}_{r,w,a}(x)=\sum_{t\equiv r} M^{t/n}1_{\{x_t=a,\,w_x(t)=w\}}$, $\Delta_a^{(n)}=f^{(n)}_{r,w,a}(j)-f^{(n)}_{r,w,a}(i)$, $A=(1+\sqrt M)/2$, $C=(\sqrt M-1)/2$, and
$$H_{ij}=\sum_{r,w}\left[-A\Delta_0^{(2)}\Delta_1^{(2)}+C(\Delta_0^{(3)})^2\Delta_1^{(3)}\right].$$
Each $\Delta_a^{(n)}$ has rank $\le2$, so $H$ has rank $\le2+6P2^{P-1}$ and diagonal zero. At top differing level $l$, all-top terms give $M^l(A+Cd_l)=\sqrt{U_{ij}}$; levels $l-P<t<l$ vanish; earlier same-level and mixed $n$-tuple terms sum to relative root error at most $\frac{\sqrt B}{1-m^{-1}}[m^{-P}+2((1-m^{-P/3})^{-3}-1)]$. Choose $P(m,e)$ making this $\le e/3$.

For $M\to1$ restrict to $t=\min(h,\lfloor1/\log M\rfloor)$ bottom bits ($t=h$ at 1). Entries off diagonal are between 1 and 8 eventually. Approximant rows of sup norm at most 16 have mutual distance at least $1-e$ by a diagonal coordinate. Disjoint open balls of radius $(1-e)/2$ in their linear span fit in radius $16+(1-e)/2$. Comparing volumes gives rank at least $t/\log(1+32/(1-e))$, at most $r(r+1)/2$ for PSD order $r$ by expanding traces. $\square$

## Loop 2 | Sharp Bregman approximation

**PROVED.** Uniformly in height, $U$ admits one-dimensional Bregman approximation with error $O(M^{-1/2})$ for large $M$. For height at least two this rate is optimal within that class.

**Proof.** Trace a monotone staircase in coordinates $(x,g)$, recording its leaves as sample points, with $f=\int g\,dx$. At a split of height $l$ give the central connector budgets $X,G$ with $XG=(1+M)M^{2l}$. Traverse the left subtree, then go horizontally $MX/(M+1)$, vertically $G$, horizontally $X/(M+1)$, then traverse the right subtree. Give the left child budgets $(X/\sqrt M,G/M^{3/2})$, the right $(X/M^{3/2},G/\sqrt M)$. Height zero has no motion. Extend linearly at both ends. The slopes increase and every leaf has its recorded derivative.

Between leaves across this split, forward slack (row right) counts ordered vertical-before-horizontal products and backward counts horizontal-before-vertical, by integrating $g-g_{\rm start}$ and $g_{\rm end}-g$. Central contributions are exactly $M^{2l}$ and $M^{2l+1}$. Write $q=M^{-1/2}\le1/4$. Each subtree's total spans are at most twice its own budgets by $q+q^3\le1/2$. The flanks have spans at most $(2qX,2q^3G),(2q^3X,2qG)$. Forward extras divided by $XG$ are at most $8q^4+4q^3+4q^6$ (internal, connector interactions, cross), backward extras at most $(1+2q+2q^3)^2-1$. Dividing by the respective central fractions $q^2/(1+q^2),1/(1+q^2)$ proves the bound.

**EXACT OBSTRUCTION.** Take leaves 1,2,3 of a bottom quartet. For Bregman entries,
$$(S_{13}-S_{12}-S_{23})(S_{31}-S_{32}-S_{21})=(S_{12}+S_{21})(S_{23}+S_{32})$$
by expansion, since the left factors are $(x_1-x_2)(g_2-g_3)$ and $(x_3-x_2)(g_2-g_1)$. With error $u<1$ the two factors have magnitudes at most $M^5D,M^4D$, $D=2u+(1+u)/M^2$, and the right side is at least $(1-u)^2(M^3+M^2)(M^5+M^4)$. Thus $D\ge(1-u)(1+1/M)/\sqrt M$. $\square$

## Loop 3 | A scale-local bound independent of global range

**PROVED.** Label rows and columns by arbitrary reals $x,y$ (repetitions allowed). Let $A\ge0$ have rank $d\ge1$, zero when $x=y$. Give all real centers $x$ positive gauges $E_s(x)$ at dyadic lengths $s=2^j$. Suppose for fixed $C\ge1,\ 0<a\le b$,
* $C^{-1}(t/s)^a\le E_t(x)/E_s(x)\le C(t/s)^b$ for $t\ge s$,
* $E_s(z)/E_s(x)\le C$ if $|z-x|\le16s$,
* for $s\le |x-y|<2s$, either $A_{xy}=0$ or $E_s(x)\le A_{xy}\le R E_s(x)$, $R\ge1$.

Off-diagonal support agrees with a rank-$w$ Boolean mask. Each row and column carries a fixed vector $u,v$ of dimension $p$ with coordinates in $[-1,1]$. In each pair of intervals of radii $\delta s$ around centers distance $[2s,10s]$ apart, for $0<\delta\le1/4$, there is a matrix $K$ with
$$\|K\|_{\max}\le H E_s(z),\qquad |A_{xy}-u^TKv|\le H\delta^\theta E_s(z)$$
on positive entries in the box, $z$ the first center, $\theta>0$, $H\ge1$. Assume $p,H,w\le(2d)^c$ for fixed $c$. Then
$$\log(1+\rho_e(A))=O_{C,a,b,c,\theta}\big(\sqrt R\log(2/e)\log(2d)\big).$$
In particular at fixed $e$, $R=O(d)$ excludes $2^{\Omega(d^\alpha)}$ for every $\alpha>1/2$ even with unbounded optimally rescaled range.

**Proof, local roots.** On $\{0\}\cup[1,F]$ there is a polynomial $P$ with $P(0)=0$, $|P(u)-\sqrt u|\le e\sqrt u/9$, degree $j=O(\sqrt F\log(2/e))$. At $F=1$ use $u$. Otherwise put $z=(F+1-2u)/(F-1)$ and $T_j(\cos v)=\cos(jv)$, a polynomial by the cosine recurrence, also $T_j(\cosh v)=\cosh(jv)$ by the same recurrence. At $u=-v^2$ its value is at least $\exp(2j/\sqrt F)/2$ since $\operatorname{arcosh}z(0)=\ln((\sqrt F+1)/(\sqrt F-1))\ge2/\sqrt F$. Choose $j=\lceil\sqrt F\ln(18/e)/2\rceil$. Integrate
$$\frac{2u}{\pi}\frac{1-T_j(z(u))/T_j(z(-v^2))}{u+v^2}$$
over $0\le v<\infty$. Cancellation gives degree at most $j$ and evaluations at $j+1$ distinct points of $[1,F]$ are integrable, hence so are coefficients by interpolation. The integral without the Chebyshev correction equals $\sqrt u$ on the interval by arctangent. The relative correction is bounded by $e/9$.

**Proof, partition.** Write $h_i^s(x)=(1-|x/s-i|)_+$,
$B_s=\sum_{|i-j|\le3}h_i^s(x)h_j^s(y)$. For $x\ne y$, $\sum_s(B_{2s}-B_s)=1$ by telescoping. Refine $B_{2s}$ on the fine grid by bilinear interpolation, exact because all coarse knots are fine knots. At grid indices $i,j$ with difference at most 3 all active coarse indices differ by at most 3. At difference above 8 none qualify. Thus
$$B_{2s}-B_s=\sum_{4\le|k|\le8}\sum_i c_{ik}h_i^s(x)h_{i+k}^s(y),\qquad 0\le c_{ik}\le1,$$
where $c_{ik}=B_{2s}(is,(i+k)s)$.

Refine again to mesh $\delta s$ with dyadic $\delta\le1/4$. New coefficients are samples of $B_{2s}-B_s$, in $[0,1]$ and nonzero only for center distances in $[2s,10s]$. At a nonzero coefficient put $E=E_s(z)$. On positive data in its open hat rectangle, $E/D\le A_{xy}\le DR E$ for $D=C^2 16^b$. Take the largest allowed $\delta$ with $DH\delta^\theta\le e/30$. Then $2D u^TKv/E$ lies in $[1,4D^2R]$. Use $\sqrt{E/(2D)}P(2D u^TKv/E)$ with $F=4D^2R$. Root error is at most $e\sqrt A/5$ by $|\sqrt{1+t}-1|\le |t|$ for $|t|\le e/30$. Average by partition weights.

After expansion including the sampled coefficient this local expression is a sum of $N\le(1+p^2)^j$ fixed monomial products in $u,v$ times $\sqrt E\,a_{s,i,k}$, $i$ the fine row index, $k$ the fine offset. Coefficients are bounded by $L=(C_1 H)^{O(j)}$ with $C_1$ depending on $D$. Indeed interpolate $P$ at $1+l/j$ for $0\le l\le j$ (the interval reaches 2). The sum of absolute coefficients is at most $3\cdot3^j j^j 2^j/j!$ by the Lagrange formula and $|P|\le3$ there, and $j!\ge(j/\exp(1))^j$ by integrating $\ln$. Use ordered products and zero padding.

**Proof, finite-rank folding.** Work on the finite span of scales needed for all distinct data pairs. Fix a monomial, offset and residue $i\bmod Q$, $Q>40/\delta$. At scale $s$ let $h_i$ be the fine hat and $b_i$ its plateau (1 up to radius $\delta s$, linear to zero at $2\delta s$). For $m$ an even integer $>b+2$, use two products with $n=m,m+1$ factors respectively. Take differences at $x,y$ of these functions (repeat the last)
$$\sum_i E_i^{1/(2n)}a_{s,i,k}h_i,\quad
\sum_i E_i^{1/(2n)}h_{i+k},\quad
\sum_i E_i^{1/(2n)}b_i,\qquad E_i=E_s(i\delta s),$$
summing over the color with nonzero partition coefficient (keep even zero monomial coefficients). Reverse the subtraction for the second factor. Average the two products. For $|x-y|<Q\delta s/2$ a nonzero product requires hitting opposite hats of one pair by spacing. In forward order the plateau differences are 1 before weighting, yielding the desired contribution. In reverse order the products have opposite signs and cancel. All products vanish on the diagonal.

To fold, for each log-scale residue mod $P_0$ sum each factor separately over that residue, multiply the $n$ sums, then sum over residues. Each sum is a single difference, so rank costs at most $2^n P_0$ per product. Write $r\le|x-y|<2r$ with dyadic $r$. For $s=2^l r$ each difference is bounded by
$$C_2 L\delta^{-1}E_r(x)^{1/(2n)}2^{-\lambda |l|},\quad
\lambda=\min_{n=m,m+1}\{a/(2n),1-b/(2n)\}>0.$$
For $s\le r$ bound each endpoint separately using its nearby center, growth to $r$ and comparability at $r$. For $s>r$ use the slope bound on the segment, whose active centers lie within $16s$ of $x$. For a fixed pair and offset at most four colors have nonzero first difference at any one scale. Thus the erroneous same-level products summed over colors, confined to $s\le4r/(Q\delta)$ where the intended contribution is zero, cost at most
$C_3(L/\delta)^{m+1}(Q\delta/4)^{-\lambda}\sqrt{E_r(x)}$
by summing a geometric series. For mixed levels two indices differ by at least $P_0$, so at least one has $|l|\ge P_0/2$. Summing that geometric tail and the other full series, even counting all $Q$ colors, costs at most
$C_4 Q(L/\delta)^{m+1}2^{-\lambda P_0/2}\sqrt{E_r(x)}$.
There are at most $21N/\delta$ monomial-offset pairs with monomials bounded by one. Choose $Q$ then $P_0$ making each total at most $e\sqrt{E_r(x)}/20$. Take
$\log Q,P_0=O(\log(2NL/(e\delta)))$.
Multiply by the support mask entrywise, costing a rank factor $w$ by expansion. This fixes all off-diagonal zeros, and on positives $E_r(x)\le A_{xy}$. Total root error is below $e\sqrt A/3$. Multiply the rank costs. $\square$

## Loop 4 | Doubling curvature and large range

**PROVED.** If the locally finite nonzero curvature measure $\mu$ on the line is doubling, $\mu(2I)\le D\mu(I)$ for all concentric doubled intervals, asymmetric Bregman slacks have $\rho_e=O_{D,e}(1)$. Indeed every open interval has positive mass by iteration. A ball of radius $2s$ contains a disjoint additional ball of radius $s/4$ centered $3s/2$ from its center, with mass at least $D^{-4}$ times the original radius-$s$ mass by inclusion after four doublings. Hence masses grow by at least $1+D^{-4}$ per doubling, implying no atoms. Use $E_s(x)=s\mu([x-s,x+s])/(2D^4)$. Growth and nearby comparability follow by iteration. In $S(x,y)=\int_{[x,y]}|x-u|d\mu(u)$ (unordered endpoints), distances $[s/2,s]$ toward $y$ have mass $\ge D^{-4}\mu([x-s,x+s])$ by inclusion, yielding the lower bound. The upper bound is $2sD\mu([x-s,x+s])$.

For the local approximation use the central slack as constant $K$ with $p=1$. Moving either endpoint by $\delta s$ changes the integral by at most the displacement times the mass in radius $16s$, plus $12s$ times the mass in the two endpoint neighborhoods of radius $\delta s$. Reverse growth bounds the latter masses by $O_D(\delta^{\log(1+D^{-4})})$ times the radius-$16s$ mass by concentric iteration. This verifies Loop 3 with constant parameters. The slack has rank at most three by expanding $f(x)-f(y)-f'(y)(x-y)$.

**PROVED (graded examples).** Take $(x-y)^2(1+[i=j])$ at $x_i=i$ and $y_j=j+\tau$, $1\le i,j\le n$, $n\ge4$, $\tau=2^{-2n}$. Use $E_s=s^2$, constant and unit label coordinates, and central squared distance times identity for $K$ (variation $O(\delta s^2)$). Rank is between $n-3$ and $n$ by the rank-three part plus $\tau^2 I$. The cross ratio $A_{12}A_{21}/(A_{11}A_{22})=(1-\tau^2)^2/(4\tau^4)$ survives all positive diagonal scalings, forcing range at least its square root. Thus polynomial order suffices at fixed error despite $A_{12}\ne A_{21}$.

**EXACT OBSTRUCTION / OPEN.** The scale theorem forces bounded ratios of opposite positive entries at equal unordered positions for fixed parameters. A single unit slope jump at 0 on $-1$ and $t>0$ gives directed values $1,t$. Universal rank-three collapse and unrestricted higher-rank growth remain open.

## Loop 5 | Certificates

**PROVED.** Write $n=n'$ for edge count. Set $M=2^{10n}, B=M^{100}$, $\eta=10^{-4}$, $K$ a fixed power of two with $K^{\eta/2}>2^{700}$, $L$ the smallest power of four above $(16Kn^2)^2$, $k=\lceil100000n/\log n\rceil$. Work for sufficiently large $n$ so $4k<\eta n/2$. There are $2^{o(n)}$ partial assignments of width at most $2k$ on $Kn$ bits by $\binom Ni\le(\exp(1)N/i)^i$.

Alice has $(\kappa_e,l_e,p_e,r_e)\in[K]\times[L]^2\times\{0,1\}$ per edge. Bob has bits $y_{e,c,l,p}$, and the output is $z_e=r_e\oplus y_{e,\kappa_e,l_e,p_e}$. All coordinates start independent uniform. Draw a frame of independent uniform marks $p^*_{e,c,l}\in[L]$ and bits $m_{e,c,l}$. For a selector $\kappa$ the cell $R(s)$ fixes that selector, leaves $l_e$ free and takes $p_e=p^*_{e,\kappa_e,l_e}$, $r_e=m_{e,\kappa_e,l_e}\oplus s_e$. Cell $C(\sigma)$ fixes every marked bit to $m_{e,c,l}\oplus\sigma_{e,c}$, leaving the rest free. Hence $z=s\oplus\sigma_\kappa$. Write $[g]$ for uniform cell average. With independent uniform cell labels and frame, a uniform member has the original law. Bob's cells ignore $\kappa$.

**PROVED (scaling).** For any list of $t$ nonnegative functions on one side and $D>1$ there is a common weight $0\le w\le1$, $\Pr(w<1)\le t/D$, such that for each $g=wf$,
$$\mathbb E(g(x)/[g]\mid x)\le D$$
under the random member-cell coupling (zero quotients taken as zero). Minimize
$\sum_f\mathbb E\ln(\xi+[wf])-D\mathbb E\ln w$ over $0<w\le1$ for $\xi>0$. A minimum exists since the penalty diverges at zero. Derivatives in $\ln w(x)$ give the sum of the conditional ratios with denominator $\xi+[g]$ at most $D$, equality when $w<1$. Average and take a convergent subsequence as $\xi\downarrow0$. Strict deficits persist along it and positive denominators pass to the limit.

**PROVED (flatness).** For nonnegative factors $a,b$ on the two ends of either member-cell coupling with both conditional means of $ab$ at most 1, $\mathbb E(ab)^{12/11}\le1$. For Alice condition on selector. The index in each block is $l$, the observed symbol $(p_l^*,m_l\oplus s_e)$, the table the full list. For Bob the index in each $(e,c,l)$ is $p^*$, the symbol the marked value and the table Bob's bits. Shifted masks are independent of labels, so these are product lookups with independent extras.

Arrange each index set as a square modulo $\sqrt L$. Reveal the horizontal, vertical or slope-one line through each index along with its table entries, jointly over blocks, obtaining $W_i$, $1\le i\le3$. Given the index end the three reveals are jointly independent because the lines are disjoint outside the known entries. Given the table they are pairwise independent because any two line offsets are independent uniform. Given one reveal the ends are independent since the index is uniform on each revealed line. With $a,b$ on index and table let $a_i,b_i$ be their means given $W_i$. Then
$$Q=a^3 b_1b_2b_3,\quad P_i=ab/(a_i b_i),\quad R_{ij}=b^2 a_i a_j$$
have means at most 1. For $P_i$ use conditional independence. For $Q$ condition on the index end, where each $b_i$ averages to the conditional mean of $b$ by the reveal property. Likewise for $R_{ij}$ on the table end. Hölder on $(Q P_1P_2P_3)^2 R_{12}R_{13}R_{23}=(ab)^{12}$ proves the assertion.

**PROVED (positive approximation).** Use the scaling with $D=M$ or $B$. Except with probability at most $2/D$ per function over a random cell,
$$[g1_A]\le D^2[g][1_A]^{1/12}\ \text{for every subset } A,\qquad
J_g\le[g]\le(1+4/D)J_g,$$
where, given the frame (and selector for rows), $J_g$ is a nonnegative sum of indicators fixing at most $k$ label bits. The lower bound $J_g\le[g]$ holds everywhere. Indeed apply flatness to $g/(D[g])$ factored across the coupling, then Markov at $D$ for its conditional $12/11$ moment given the cell, and Hölder within the cell. This gives the first bound except with probability $1/D$.

To construct $J_g$, split $g$ into $g_j$ on $2^{j-1}<g\le2^j$ and average one label block at a time, grouping descendants by fixed-position set (retaining labels as variables; disjoint supports, $|u_b-\min(u_0,u_1)|\le|u_0-u_1|$). Given averages $u_0,u_1$ keep $\min(u_0,u_1)$ free and each excess fixing that label. Free steps contract RMS by Jensen; fixed steps scale RMS by $\le2/\sqrt L$. For rows the difference averages $L$ independent centered differences over marks/masks (each second moment $\le4\times$ input). For columns expand in orthonormal parities of the $L^2$ bits: only subsets of marked positions survive averaging and odd ones survive differencing ($\times2$); distinct characters are orthogonal over masks, each nonempty surviving with prob $\le1/L$. Condition on other inputs and prior frame blocks. Discarding terms fixing $>k$ bits costs RMS at most
$$\|g_j\|_2\sum_{i>k}\binom{Kn}i(2/\sqrt L)^i\le\|g_j\|_2\sum_{i>k} n^{-i}\le B^{-50}\|g_j\|_2.$$
Include selectors in row RMS. Keep the remaining terms for all $j$, combining identical indicators. If $[g]>0$, bins with $2^j>D^{36}[g]$ contribute at most $2[g]/D$ by the first bound and Markov inside the cell. For the others, except with probability at most
$B^{-100}D^{78}\sum_j 2^{-2j}\|g_j\|_2^2\le1/D$
by squared Markov, every discarded bin part is at most $2^j D^{-39}$. Their geometric sum is at most $2D^{-3}[g]$. Zero means are automatic.

**PROVED (ordered deletion).** For a masked score in increasing order, use $f=F^{-i}$ on its $i$th distinct value, zero outside, $F=2^{3n}N$ with $N$ the whole side's cardinality. Scale this single function at $M$, deleting members with $w<1$. In a successful cell containing a surviving masked member of index $i$, $[g]\ge F^{-i}/N$. On rows some satisfied term of $J_g$ contributes at least $F^{-i}/(2N2^n)$ since there are at most $2^{o(n)}$ terms. Fixing its at most $k$ label bits guarantees a pre-deletion masked member of index at most $i$ in every agreeing row cell, since worse values contribute at most $F^{-i-1}$. On columns the pre-deletion prefix through $i$ has cell mass at least $M^{-25}$, since it contributes at least half the mean and flatness applies.

**PROVED (prefix discretization).** For each such column score mark thresholds at the first value where cumulative mass in the whole column universe crosses each multiple of $M^{-60}$ up to the masked mass, including an empty prefix. Open gaps including the tail have mass at most $M^{-60}$. Except with probability $<M^{-2}$ per score all these gaps have cell mass below $M^{-26}$. Indeed for indicator $f$ of mass $p$, $\mathbb E([f]^2)$ is $\sum_S L^{-|S|}\widehat f(S)^2$ or smaller by the marked-subset calculation. This is at most $p^{2/r}$ for $r=1+1/L$. To see this, the one-bit inequality is
$$((|a+b|^r+|a-b|^r)/2)^{2/r}\ge a^2+(r-1)b^2.$$
Differentiate twice in $b$. The outer second derivative term is nonnegative and the remaining term is at least $2(r-1)$ by Jensen on the negative power $(r-2)/r$ of $|a\pm b|^r$. The first derivative is continuous and zero at 0. Tensorize by induction on the bits, applying the one-bit inequality in the last bit after damping the other Fourier coordinates by $L^{-1/2}$ per degree, moving the inner $r$-norm outside the 2-norm by the triangle inequality in $L^{2/r}$, then using induction. Now sum squared Markov over at most $2M^{60}$ gaps using $2/r\ge1.92$. Thus the preceding grid prefix at or below a survivor's score has cell mass at least $M^{-25}-M^{-26}$.

## Loop 6 | Two-premise partitions

**PROVED.** There are bounded-occurrence 3-CNFs of size $\Theta(n^{25})$ with no binary semantic refutation of at most $2^n$ nodes in the following model. On the private grid the final failure set is full, each inference failure is covered by its two premises, and each initial failure forces one named vertex violation. Per node allow at most $2^n$ disjoint row parts and, per part, $2^n$ disjoint column classes. On each product failure is one comparison $a(x)>b(y)$ with arbitrary scores. This covers $R_2(\mathrm{CP})$ at maximum product-order antichain width $2^n$. Splitting private contributions makes each failed inequality a comparison. Sort column threshold pairs lexicographically. Label each by length of a longest strictly decreasing subsequence of second coordinates ending there. These lengths are bounded by antichain width, and within a label both coordinates are nondecreasing. Two simultaneous failures form a prefix, so compare its length to zero-based position.

**Proof, formula.** Take 16 independent permutations on $v$ vertices as undirected edges with multiplicities, dropping loops. With positive probability every set of size $j\le v/2$ has at least $j$ exits. Indeed the union probability for failure at $j$ is at most $\binom vj\binom{16j}j(j/v)^{15j}\le(16\exp(2)/2^{14})^j$ by sampling without replacement, summing to $<1$. Replace vertices by 32-cycles with incident edges at separate ports. This connected graph has $n\le48v$ edges and degrees 2 or 3. After $\le\eta n$ edge deletions a giant holds over half the vertices. Removing damaged cycles costs at most $33\eta n$ original edges including those incident to them. If all intact components had at most $v/2$ cycles the sum of their original exits would be at least $v-\eta n>66\eta n$, impossible.

Impose XOR constraints on incident outputs with vertex charges of odd total. Encode by clauses using Alice's private one-hot indicators of incident address tuples and her incident parity of $r$ bits. Bob privately computes the corresponding XOR of addressed table bits for each tuple. Forbid each inconsistent combination of active tuple, parity and table XOR by a clause of width three. Implement local binary AND, XOR and copy gates by forbidding their invalid truth-table rows, using copy trees for bounded fanout. Decode addresses by binary prefix trees with copied input bits, using $O(H)$ gates per address, $H=KL^2$. This costs $\Theta(nH^3)$ since the original connected graph contributes $\Omega(v)$ degree-three ports. Odd total gives contradiction by summing parities, and on the private grid all gate clauses hold.

**Proof, consistent local laws.** For any edge set $I$ of size at most $d_0=\lfloor\eta n\rfloor$, take the uniform solution with the charge toggled at one vertex of the giant after deleting $I$, projected to $I$. Solutions exist by eliminating a spanning tree from the leaves inward. Moving the toggle within that giant by flipping a path preserves $I$ and bijects the solution sets. Nested giants therefore give consistent marginals. Call a pattern safe if it has positive probability, at least $2^{-|I|}$ by uniformity on an affine binary subspace. It extends safely by consistency. Put $D(z)=\sum_{|S|\le d_0}\mathbb E_{\rm local}\chi_S\,\chi_S(z)$ with $\chi_S=(-1)^{\sum_{i\in S}z_i}$. Orthogonality gives the specified laws on all such projections under uniform probability, and $|D|\le2^n$.

**Proof, simultaneous tests.** Assume such a DAG; process premises first. Normalize the final full node to one constant comparison $1>0$ from the outset, so product count is $\le T_*=(2^n-1)2^{2n}+1$. Per product run ordered deletion on negated row score and column score masked by product sides intersected with pre-node survivors, unioning deletions after the node. Keep all grid prefixes $P$ of masked column scores and their intersections with each pair of premise column classes per premise row-part pair ($\le2^{7n+1}(M^{60}+1)<M^{61}$ tests for large $n$). Jointly scale all indicators at $B$ with weight $\pi$; set $A_P=[\pi1_P]$ and positive approximant $J_P$.

Call a column cell good if all deletion, discretization, and test-approximation bounds hold and $[1_{\pi<1}]<M^{-26}$ (failure prob $<2^{-6n}$ by Markov, $\Pr(\pi<1)\le M^{-39}$). Row success (all deletions at every $s$ and a final survivor in $R(0)$) fails over frame and selector with prob $<2^{-5n}$. For the depleted-cell label fraction $b(F)$, $\mathbb E_F b(F)\le T_*/M$, so $b(F)\le2^{3n}/M$ holds on fraction $\ge1-T_*/2^{3n}=2^{-n}-2^{-3n}>2^{-2n}+2^{1-5n}$ of frames. Fix a frame with $b(F)\le2^{3n}/M$, good mass $\mu(G)\ge1-2^{-4n}$, and row success prob $>1/2$ over selectors.

**Proof, correction.** In uniform label $L^2(\sigma)$ let $W$ span $1,A_P,A_P/J_P$ for all tests (ratio 1 at zero denominator). Project orthogonally by $\Pi$ onto the span of
$$1_G w1_T\chi_U,\qquad w\in W,$$
where $T$ fixes at most $2k$ bits and $U$ uses at most one bit per edge on fewer than $n-d_0/2$ edges. Dimension is at most $2^{614n}K^{n-d_0/2}$ by counting subsets and choices. This space is selector independent. Full selector characters $\chi=\chi_{\{(e,\kappa_e)\}}$ are orthonormal, so mean squared projection is at most dimension divided by $K^n$, below $2^{-10n}$. Fix a successful selector with $\|\Pi\chi\|_2\le2^{-4n}$. Put
$$L_s(h)=\mathbb E_\sigma 1_G\chi(\chi-\Pi\chi)D(s\oplus\sigma_\kappa)h.$$
For $w\in W$ and a cylinder $T$ fixing at most $2k$ bits, this vanishes on $w1_T$ if the selected bits fixed there induce an unsafe output pattern. Indeed multiply $D$ by the selected portion of $1_T$. Its Fourier coefficients through degree $d_0-2k$ vanish by local consistency. Multiplication by $\chi$ complements the remaining selected frequencies into the projection range, with unselected restrictions retained.

Also $L_s(A_P)>0$ whenever some term of $J_P$ fixes a pattern safe on its selected bits. For each cylinder term $T$ evaluate $L_s((A_P/J_P)1_T)$. Unsafe terms vanish. Safe terms give at least $2^{-k}$ before inserting the ratio, good restriction and projection correction, by the local law and independent unselected bits. The change is at most $2^n(2^{-4n}+4/B+2\|\Pi\chi\|_2)$ by Cauchy-Schwarz and the good-cell bounds. Sum over terms since $A_P=0$ on good cells with $J_P=0$.

**Proof, first witness.** A witness at a node is a pre-node surviving row $x\in R(s)$ in its row part with $a(x)>t$ for a grid prefix $P$ through threshold $t$ of its product and $L_s(A_P)>0$. At a witness-free node take a post-node survivor $x\in R(s)$ and any column class. Its row certificate fixes edges $I$ of size at most $k$. No post-node survivor $y\in C(\sigma)$ in that class with $\sigma\in G$ and $z_I$ safe can fail with $x$. Otherwise the preceding threshold at $b(y)$ gives $t\le b(y)<a(x)$ and $A_P(\sigma)>0$ by discretization. A term of $J_P$ holds there. Extend $z_I$ safely to the selected edges of this term together with $I$, changing $s$ off $I$ accordingly. Positivity now holds and the row certificate supplies a pre-node row in that part of score at least $a(x)$, a contradiction. The final node has a witness. Use one constant comparison for its full set from the outset. For the survivor in $R(0)$ the single certificate admits safe labels of mass at least $2^{-k}$, exceeding bad-cell mass plus the fixed-frame depleted-cell bound $b(F)\le2^{3n}/M$.

Take the earliest witness. At a leaf positivity gives a good cell meeting $P$ safe on the named incident edges, since otherwise summing over their unsafe patterns gives zero. The toggle lies outside the isolated vertex, contradicting forced violation. At an inference partition $P$ by the two premise column classes for the witness row's two premise parts. By linearity one intersection has positive functional. Now take just those two row certificates. Annihilation gives a good cell meeting the intersection safe on their union. Any such member there survives both premises because $P$ uses pre-node survivors. Both premises are witness-free and therefore neither fails, contradicting cover. $\square$

**EXACT OBSTRUCTION / OPEN.** Equality of $m$ different row and column labels needs $m$ chains with one row part, since nonempty column neighborhoods in a chain must nest. With $b$ row parts some part still needs $\lceil m/b\rceil$ chains, attainable by balanced partition (empty neighborhoods can join any chain). Equality is two comparisons using opposite integer scores shifted by half. If each of $n$ coordinates has $L$ labels, XORs of $\log L$ disjoint pairs of table bits within one array give arbitrary-score equality preserving all $L^n$ column labels under any marks, since each pair has a free bit. Row $l$ labels are also uniform in every cell. After fractional deletions $r,c$ (measured on the chosen uniform populations) at least $(1-r-c)L^n$ matches remain by counting. Arbitrary-width DAG size remains open.
