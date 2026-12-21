# Seam 81W · Depth budgets and moments

Unconditional proofs, with promises stated locally. Logs are binary except ln. Sign at zero is positive. In A (1–3) each side has at most $2^n$ inputs. In B,C (4–6) $n$ counts all bits. Rank error means expected squared error. Comparisons are $[a(x)\ge b(y)]$, including any threshold on raw bits. IP has signs $(-1)^{x\cdot y}$.

## Loop 1 · One-sided sparse bound

Sign-rank minimizes rank at fixed strict signs. For an $R\times C$ sign matrix $F$ of sign-rank $r$, take unit factors $u_x,v_y$ in dimension $r$ with those inner-product signs and
$\sum u_xu_x^T=(R/r)I$. Factor through a column basis. Perturb rows to general position keeping signs (the product of the determinants is a nonzero polynomial, hence vanishes on no ball by univariate induction). If $R=r$ map them to the coordinate vectors. Otherwise minimize $\prod_x\|A u_x\|$ using the initial rows, over $|\det A|=1$. For each $t$, any $r-t+1$ rows include one projecting to length at least $c>0$ on any $t$-space, by dimension and compactness, uniformly over subsets and $t$. For singular values $\sigma_1\ge\cdots\ge\sigma_r$, project onto the first $t$ right directions. The $(r-t+1)$-st smallest transformed length is at least $c\sigma_t$. Thus the product is at least $c^R\sigma_1^{R-r}$, giving a compact sublevel and a minimum. Apply the inverse transpose to columns and normalize both sides. Differentiating log product at the minimum under left multiplication by $\exp(sH)$ for symmetric traceless $H$ gives $\sum u_x^THu_x=0$, proving the identity.

Write $M_{xy}=u_x^Tv_y$. Then $\mathbb E_{\rm unif}|M|\ge\mathbb E M^2=1/r$, and summing $FM$ entrywise gives at most $\sqrt{RC}\|F\|_{\rm op}$ by Cauchy on the factor arrays. Thus $r\ge\sqrt{RC}/\|F\|_{\rm op}$.

**Sparse refinement.** Suppose every column has negative fraction at most $p$. Under *any* coupling with uniform rows supported on negatives,
$$\mathbb E|M|\le a+p(1+2/a)^r,\qquad 0<a<1.$$
Indeed take a maximal $a$-separated set among column vectors. Disjoint radius $a/2$ balls fit inside radius $1+a/2$. Outside their negative rows entries are at least $-a$.

On $[Q]^d$ per side, put minus for any coordinate equality. Take $Q=2^{16d2^d}$ and $a=1/(16\cdot3^d)$, $d\ge1$. Then **$r\ge2^{d-1}$**. Otherwise $p\le d/Q$ gives $p(1+2/a)^r\le a$ (use $1+2/a\le2^{8d}$). For $S\subseteq[d]$ let $m_S$ average $M$ on independent uniform rows and columns conditioned to match on $S$. Thus $|m_S|\le2a$ for nonempty $S$, while $m_\emptyset\ge1/r-2p$. Independently project vector functions in each coordinate onto constants by averaging or onto their orthogonal complement by subtracting that average. The resulting $2^d$ products of projections sum to identity and are pairwise orthogonal. With $T$ marking complement projections let $b_T$ be the mean inner product of the corresponding two components on one common input. Then $\sum|b_T|\le1$ by Cauchy, and $m_S=\sum_{T\subseteq S}b_T$ by averaging outside $S$. Consequently
$$1\ge\sum_T(-1)^{|T|}b_T=\sum_S(-1)^{|S|}2^{d-|S|}m_S
\ge2^d(1/r-2p)-2a3^d>1,$$
where the identity follows by expanding on each coordinate.

Yet $1-2\sum_i[x_i=y_i]$ has unit-vector margin at least $1/(1+2d)$ by concatenating a constant and signed $\sqrt2$-scaled one-hot blocks then normalizing. And equality is $[x_i\ge y_i]-[x_i>y_i]$ using binary integers. So just $2d$ raw comparisons and unit top weights (bias $1/2$) suffice. Even one comparison can have full ordinary rank by triangularity. Hence exponential separation from inverse margin, yet easy THR of THR on $16d^2 2^d$ bits per side.

## Loop 2 · Linear dyadic mass

**Depth lemma.** On $s\le2^h$ indexed rows the conjunction of $j$ comparisons is a sum of at most $\binom{h+j}j$ matrices each a disjoint matching of rectangles (both projections disjoint). Sort on the first coordinate with fixed tie order. Split into balanced halves. A suffix starting in the left emits the right and recurses left, otherwise recurse right. Emit qualifying terminal singletons. Empty suffix emits nothing. At each depth the possible emitted sets are disjoint and a column selects at most one. Within each emitted set repeat on the next coordinate. Depth $d$ emits sets of size $\le2^{h-d}$, hence depths sum to at most $h$. For each fixed tuple the disjointness persists by induction. Count tuples by distributing $h$ units including slack. List possible row sets without columns by branching over emissions.

Budget counts absolute coefficients of products of unit-bounded local functions. A matching costs one by averaging independent common random signs on corresponding sets, zero elsewhere. Budgets add and multiply. Budget $B$ gives squared error $\le B^2/L$ at real rank $\le2L$ for a real function under any law. Sample $L$ terms independently in proportion to absolute coefficients, restoring phases and mass, average and take real parts (variance bound). Uniform IP correlation per unit product is at most $2^{-n/2}$ by Cauchy and orthogonality of the rows (pair opposite signs on any differing coordinate).

Take
$$S=A(x)+B(y)+\sum_{i=0}^{t-1}2^i\sum_l c_{il}h_{il},\qquad \sum_l|c_{il}|\le m,$$
integer $c$, comparison bits $h$, real offsets, $m\ge1$. Split into signed unit copies. Floor both offsets, add a comparison for fractional carry and add $1/2$ to preserve sign. Clamp the sum of floors to $[-R,R]$, $R=m2^t+3$ (take integer $m$). This preserves sign, with resulting score $U$ satisfying $1/2\le|U|\le4R$. The clamped offset phase costs $O(n+1)$ by three intervals using differences of comparisons and local phases.

Take powers of two starting at the next power at least $16R$, descending by $q=2^u$, $u\ge1$ integral, through the first period $\lambda\le2q$. Write $v_j=\sin(2\pi U/\lambda_j)$, $1\le j\le l$. Through the last index $j_*$ with $|U|/\lambda_j\le1/4$, signs agree, and $|v_{j_*}|\ge1/q$ by concavity and the stopping rule.

For a product of $b$ harmonics on any periods with integer frequencies of absolute value $\le K$, **expand all gate factors together**. A unit copy $h$ at distance $s\ge1$ bits below a period contributes $1+ch$ with $|c|\le7K2^{-s}$, higher bits disappear. A term selecting $j$ copies costs at most
$\binom{n+j}j\le(1-z)^{-n-1}z^{-j}$ for $0<z<1$ by the geometric series to power $n+1$. Treat the carry as one more copy at bit zero. Therefore log budget is at most
$$ (n+1)\log(1/(1-z))+O\big(b\log(2n)+b(m+1)\log^2(2K/z)\big). \tag{1}$$
Indeed sum $\log(1+7K2^{-s}/z)$ by splitting at $\lceil\log(7K/z)\rceil$. This also covers products of fixed polynomials in the $v_j$ of degree $K$ and constant coefficient mass, adding $O_K(b)$ since sine costs one in harmonics.

**Common smoother.** For odd $k\ge3$, integer $r\ge1$ put
$$L(z)=\frac{\int_0^z(T_k(v)/v)^{2r}dv}{\int_0^1(T_k(v)/v)^{2r}dv},\quad K=2r(k-1)+1.$$
Here $T_0=1,T_1=z,T_{i+1}=2zT_i-T_{i-1}$ gives $T_i(\cos x)=\cos(ix)$. Thus $L$ is increasing odd, unit-bounded on $[-1,1]$. The denominator is at least $k^{2r-1}/(2\sqrt r)$ by $v=\sin x$ up to $1/(k\sqrt{2r})$, where $|\sin kx|/\sin x\ge k(1-1/(12r))$ and $\cos x\ge35/36$. Integrating $v^{-2r}$ gives $1-L(z)\le2/(kz)^{2r-1}$ for $0<z\le1$. Coefficient mass is $\le3^{2rk}\le6^K$ by recurrence. Clearing integrals by $K!$ gives common bit length $O(K\log(2K))$.

**Exact.** For $t\le Cn$ choose fixed $u$ so $l\le n/16$ eventually for $m\le n$. With $k\ge8q,r=2$ fixed, $\sum_j4^{-j}L(v_j)$ has signed margin $\ge4^{-l}/2$ since later weights sum to at most a third of the decisive weight. Take $z$ a sufficiently small constant then $m\le c_C n$ for sufficiently small $c_C>0$. By (1) log budget is below $n/4$ eventually, contradicting IP correlation. Thus exact IP requires **$\Omega_C(n)$** mass.

**Approximation.** For $t=O(n),m=o(\sqrt n)$ and fixed $0<\zeta<1$, sign has rank $2^{o(n)}$ at error $\zeta$ under **any law**. Set $q=2$, $e=\zeta/100$. Independently hit with probabilities $x_j=1-(1-v_j^2)^R$ (reuse $R$ here for a fixed integer with $(3/4)^R\le e$). Report $L(v_j)$ at first hit, zero by default. Choose fixed $\tau>0$ with $4R\tau^2\le e$ and fixed smoother with $1-L(\tau)\le e$. Through $j_*$ the chance of hitting where $|v_j|<\tau$ is $\le e$ by $x_j\le Rv_j^2$, sine argument at most $\pi\tau/2$ there in magnitude and geometric summation backwards. Missing the decisive trial costs probability $\le e$. Expected report differs from sign by $\le5e$.

Replace the first-hit indicator at each hit by
$$Q(s)=\left(\frac{1-T_D(1-2s/l)}{2D^2 s/l}\right)^2,\qquad D=\lceil\sqrt{l/e}\rceil,$$
where $s$ counts earlier hits. This polynomial has $Q(0)=1$ by the cosine limit and $0\le Q(s)\le e^2/s^2$ at $1,\ldots,l$. On each realization the added error sums to at most $2e^2$ since hit counts are distinct. In formal earlier hit bits, the Chebyshev argument has mass $\le3$. Recurrence gives mass $\le7^D$ before subtraction, division by the indeterminate $s$ before substitution costs at most a factor $l$ (expand in $s/l$ of mass $\le1$). Squaring, reducing positive powers of bits to one and taking expectations gives mass $2^{O(D)}$ in the $x_i$. Multiply each by $x_jL(v_j)$ and sum. Apply (1) with $b=O_\zeta(\sqrt n)$ and fixed $K$ enlarged for these polynomials. For every fixed $z$ all but the first cost are $o(n)$, then let $z\downarrow0$. Sampling to error $\zeta/4$ proves the claim by triangle inequality.

Linear mass still defeats general *local* rank compression. For radix $B$ a power of two above $2n+4$, incoming carries zero and one yield different outgoing carries exactly at residue $B-1$. The block $(B/2)\sum x_i y_i+B/2-1$ thus tests odd parity by propagation. Its sign encoding needs rank $\ge(1-\zeta)2^n$ at uniform error $\zeta$, since projection onto each unit column direction captures fraction $2^{-n}$ of IP energy. This local obstruction does not settle final signs.

## Loop 3 · Arbitrary weights

**IP requires $\Omega(n^2)$ wires.** Order $N$ raw threshold gates by decreasing input fan-in $w_i$. If $N$ is exponential the wire claim follows after discarding constants, so take $N<2^{n/8}$. On current rows and columns fix a comparison while retaining at least half of each. Cut rows at a median of $a$ and keep the high half if at least half the columns have $b$ at most the median, otherwise keep the low half and columns above it. Repeat $p$ times. On the remaining rectangle IP has sign-rank at least $2^{n/2-p}$ by Loop 1 since restriction cannot increase operator norm $2^{n/2}$. For $p<N$ the remaining score has rank $\le1+N2^{w_{p+1}/2}$ since each gate depends on at most half its fan-in on one side. Perturb bias positively to resolve ties on this finite set. Exhaustion leaves rank at most one. Thus $p=\lfloor n/8\rfloor$ forces more than $p$ gates and $w_{p+1}\ge n/2-O(1)$. Indeed at least $p+1$ gates must individually have rank $\ge(2^{n/2-p}-1)/N$ by fixing the largest ranks first. Thus even at polynomially many wires arbitrary top weights and arbitrary real bottoms on $p$ gates cannot help when all other bottoms have polynomial integer weights (only polynomially many partial sums).

**Real top residuals of low dimension.** Allow the top score to be any real linear combination of $a$ integer scores each of bias plus absolute weight mass (counting bias absolutely) at most $P\ge1$, on arbitrary comparisons. IP is excluded if $a\log(2aP)=o(n)$. Include constant one and break ties. Scale to signed constraints $\ge1$ on the integer feature vectors. Restrict to independent feature columns, say $b\le a+1$. From any feasible point with tight rows of rank below $b$, move orthogonally to tight rows, choosing sign to decrease some other constraint until a new one binds. Full column rank guarantees such a direction. Solve the final system and clear by absolute determinant. The resulting integer coefficients are at most $b!P^b$ by determinant expansion and retain margin one. Budget $\le b!P^{b+1}b(n+1)$ contradicts IP correlation. Thus polynomial integer heads admit $o(n/\log n)$ independent real directions of polynomial integer mass, including dense ones. Bounded magnitude alone places no restriction on arbitrary reals by rescaling. Unrelated real residuals at general polynomial size and a superquadratic wire lower bound remain open here.

## Loop 4 · Orthant integration

On independent uniform bits integrate $j$ conjoined raw thresholds within $\eta\in(0,1)$ in
$$2^{O(j)}\,{\rm poly}(n,b,1/\eta) \tag{2}$$
bit time and space (with rational gate entries and $\eta$ encoded in $b$ bits).

Maintain $M=2^h$ equal-weight partial sum vectors, starting at zero, where $h=32(j+\lceil\log(2n/\eta)\rceil+1)$. Double for each new bit by the two translations. On these $2M$ indexed rows form all features of the depth lemma for $j$ coordinate suffixes, one indicator per possible final row set per tuple, with tuple count $T=\binom{h+1+j}j$. Each row belongs to at most $T$ features. Every upper orthant is a disjoint sum of at most $T$ such indicators. Ties cause no problem since each query is still a suffix.

Pair rows arbitrarily. For feature vectors $f_i$ maintain a running sum adding either sign of $f_{2i}-f_{2i+1}$, keeping the row with positive coefficient. Choose nonpositive cross term. Its final squared norm is at most $2MT$ by summing squared increments. The change of feature means is this vector divided by $2M$, hence every orthant changes by at most $T/\sqrt{2M}$ by Cauchy. This is $\le\eta/n$ since $T\le 4^j(4/3)^{h+2}$ by the depth series and $\log(4/3)<7/16$. Translation mixtures cannot increase supremum orthant error, so $n$ steps cost $\le\eta$. Sorting recursively per tuple and storing even a dense feature array take polynomial cost in $M,n,j,b$ since there are at most $2MT$ features and partial sums use $O(nb+\log(2n))$ bits after clearing per gate. Output denominator $M$.

## Loop 5 · Compress powers

For $N$ raw threshold bits $h_i$ write $Z=(w_0+\sum w_i h_i)/(2W)$, integer weights of at most $b$ bits, $W=\sum|w_i|>0$, $|w_0|\le W$ (other biases are trivial). Use $n$ fair independent bits. For rational $0<\delta,\varepsilon<1$ take $e=\varepsilon/64$, $r=\lceil\log(128/\varepsilon)\rceil$, least odd $k\ge64/\delta$, and $K,L$ from Loop 2. Estimate the two means of $L((Z\pm\delta/4)/2)$ within $e$, obtaining $u_\pm$. Return
$$[u_- -2e,\ u_++2e]. \tag{3}$$
This also works with sine applied inside $L$. Indeed wrong-side excursions past the sign are at most $e$, since the relevant argument has magnitude $\ge\delta/16$ using $|\sin t|\ge|t|/2$ for $|t|\le1$. Outside $|Z|\le\delta/2$ both tests are within $e$ of truth. Thus (3) always contains the mean sign and has radius $\le4e+\Pr(|Z|\le\delta/2)$, below $\varepsilon$ under the promise that this probability is $\le\varepsilon/8$.

For the ordinary tests the deterministic bit cost is
$$ (N+1)2^{O(K)}{\rm poly}(n,b,\log(2N)) \tag{4}$$
including accuracy bit lengths in $b$. In fact any supplied degree-$K$ polynomial of mass $\le6^K$ with common coefficient bit length polynomial in $K,b$ works.

A mixture of signed conjunctions of length $\le K$ (allow constants and zero) with mean function $v$ can be compressed to $m$ equally weighted atoms within $\sqrt{2/m}$ in $L^2$. Obtain pair inner products within $\gamma=1/(16m)$ by (2) at dimension $\le2K$. At step $t$ choose $f$ minimizing the estimated
$$\|f\|^2+2\langle f,\sum_{i<t}f_i-tv\rangle$$
with deterministic ties. Each estimate errs by at most $4t\gamma$. Under a fresh mixture draw, expected updated squared error of the unnormalized sum about $tv$ increases by at most one by variance. Chosen increase is at most $1+8t\gamma\le2$, proving the bound.

Express $Z$ as a mixture using absolute masses, padding with zero. Compress on a balanced tree with $H=\lceil\log(N+2)\rceil$ levels or fewer, mixing child lists in original mass proportions, ignoring empty branches. Call the root $V$, with norm error at most $H\sqrt{2/m}$ by convexity. Starting with one, multiply the current empirical list by $V$ via all pairs then compress once, through order $K$. Products remain signed conjunctions. By unit bounds, error from $Z^t$ is at most $t(H+1)\sqrt{2/m}$ by telescoping. Choose
$$\rho=e/(2\cdot6^K),\qquad m=\lceil2K^2(H+1)^2/\rho^2\rceil.$$
Integrate each output list to $\rho$ by (2) per atom. Coefficient mass after either affine substitution is at most $6^K$, giving error $\le e$.

Per merge or power step use ${\rm poly}(m)$ operations and calls to (2). Tree probabilities have denominators dividing $m$ times node mass, power mixtures use $m^2$, Gram entries and final probabilities share powers of two of bit length $O(K+\log(2nm/\rho))$. Clearing these denominators locally makes objectives polynomial-bit integers. Lists copy atoms only. Affine substitution uses a common denominator to power $K$ times the smoother denominator, with numerator growth bounded by absolute expansion. This proves (4).

For polynomial bit lengths and $N\le2^{\nu n}$, fixed $0\le\nu<1$, **$K=o(n)$** suffices for $2^{(\nu+o(1))n}$ time. Explicit lists need linear reads even for constant accuracy (all gates zero, unit weights and bias $-\lceil N/2\rceil$, versus one unread gate changed to constant one of weight $10N$). Also **without margin**, for $N=o(n)$ sum over all output patterns using (2) with complemented tests and precision $\varepsilon2^{-N}$. This handles any evaluable top including arbitrary rational weights and SYM in $2^{O(N)}{\rm poly}(n,b,1/\varepsilon)$ plus top evaluations. This includes $W=o(n)$ after pruning, leaving unrestricted superquadratic sizes open.

**Sharp degree barrier.** For uniform sign error $\varepsilon<1/4$ on $\delta\le|x|\le1$, $\delta\le1/2$, take the odd part $P$ of a degree-$h$ approximant. Then $1-P(\sqrt x)^2$ has degree $\le h$, equals one at zero and is bounded by $3\varepsilon$ on $[\delta^2,1]$. Thus $1\le3\varepsilon T_h((1+\delta^2)/(1-\delta^2))\le3\varepsilon((1+\delta)/(1-\delta))^h$ by recurrence and interpolation at rescaled cosine extrema (outside, Lagrange weights alternate like the extrema). Hence $h=\Omega(\delta^{-1}\log(1/\varepsilon))$.

## Loop 6 · TRY 80F.readk to 81W.thrreadk — PORT

Use independent bits with arbitrary biases $p_i$, $v(p)=p(1-p)$ and
$W_f(x)=\sum_i\Pr[X_i\ne x_i]|f(x)-f(x^{\oplus i})|$.
For bits $f$, either output contributes half of $\mathbb EW_f$, by conditioning on all bits but the flipped one. For De Morgan trees count $S\ge1$ literal occurrences after pushing negations down and regrouping into binary AND/OR. Put
$$\varphi=(1+\sqrt5)/2,\quad\beta=1-\log\varphi,\quad\eta=\varphi/\sqrt5,\quad q=1/(1-\beta),\quad a=q\eta,\ b=q(1-\eta),\ s=a-b.$$
Here $0<\beta<1/2,\ 1/2<\eta<3/4,\ b<1<a,\ \beta+\eta>1$ by $\varphi^7<32,\sqrt5/\varphi<7/5$ and $\varphi>3/2$.

**Binary inequality.** For $x,y\in[0,1]$,
$y^b(1-x)^a+x^b(1-y)^a\le(1-xy)^a$.
For $xy<1$ divide and substitute $u=(1-x)/(1-xy),z=(1-y)/(1-xy)$. Bound $F=u^s(1-z)^b+z^s(1-u)^b$ on the square. Boundary values are at most one. Multiplying interior critical equations gives odds product $(s/b)^2=\varphi^2$. Parametrize these odds by $\varphi\exp(\pm t)$ respectively, $t\ge0$ by symmetry. The positive to negative term ratios of the partial derivatives multiply to one there, so the derivative along this curve has sign given by the log ratio for $F_u$,
$$(2s-1)t-(s-b)\ln((1+\varphi\exp(t))/(1+\varphi\exp(-t))).$$
Dividing by $t>0$ gives a strictly increasing function since the log starts at zero with decreasing derivative $u+z$ (its derivative is $(u-z)(1-u-z)<0$). Thus no positive $t$ maximizes. At zero the value is $2\varphi^{-q}=1$.

**Assembly.** For an absolute sufficiently large integer $D$ write a moment bound of scale $B$ as
$$\mathbb EW_f^j\le(j!)^D B^j v(\mathbb Ef)^\eta\qquad(j=1,2,\ldots). \tag{5}$$
Assemble independent private pieces, used once, by bare binary gates and substitution into a single monotone hole of a piece. If each fixed-hole version of piece $i$ satisfies (5) at $B_i$, the result has scale $b^{-1/q}(\sum B_i^{1/\beta})^\beta$. Without substitutions omit $b^{-1/q}$.

Charge each piece mass $(b^{-1/q}B_i)^{1/\beta}$ (omit the factor as indicated) and induct with total mass to power $\beta$. Ignore zero variance, when $W=0$ almost surely, and zero total mass. At AND of independent $A,B$ of means $x,y$, $W=BW_A+AW_B$. Complement for OR. At unary $T(Y)$ let $p=\mathbb EY,\alpha=\mathbb ET(0),\Delta=\mathbb E(T(1)-T(0)),z=\alpha+p\Delta$. Then $W=W_{T(e)}|_{e=Y}+(T(1)-T(0))W_Y$ with private flips first.

Let $t$ be first mass fraction, smaller first at AND, private first at substitution. Pure terms after normalization cost at most $Ut^{j\beta}+V(1-t)^{j\beta}$. At AND take $(U,V)=(yv(x)^\eta,xv(y)^\eta)/v(xy)^\eta$, giving $U^q+V^q\le1$ by the binary inequality. At substitution take
$$U=b^{1/q}\mathbb E_{e\sim Y}v(\alpha+e\Delta)^\eta/v(z)^\eta,\quad V=\Delta v(p)^\eta/v(z)^\eta.$$
For $h=\Delta^2v(p)/v(z)$, concavity gives $v(z)\ge\Delta v(p)$ by mixing $p$ with $\alpha/(1-\Delta)$ when $\Delta<1$. Thus $h\le\Delta$ and $V\le h^{1-\eta}$ since $V=\Delta^{1-2\eta}h^\eta$ for $\Delta>0$. Variance decomposition gives $U\le b^{1/q}(1-h)^\eta$. Hence $U^q+V^q\le b(1-h)+h^b\le1$. Hölder proves order one.

At $j\ge2$ pure slack is $\ge c(t+1-V)$ for absolute $c>0$. If $t\le1/2,V\ge1/2$, Young gives
$Ut^{2\beta}\le2^{-\beta}(U^q/q+\beta t)\le2^{-\beta}(1-V+\beta t)$
and $V(1-t)^{2\beta}\le V-\beta t$. Else use compactness at exponent $2\beta$. Inside the pure sum is $\le(t^2+(1-t)^2)^\beta<1$, at zero in the remaining closure $V\le1/2$, at one only unary occurs with $U\le b^{1/q}<1$.

Each mixed term of private or first order $0<i<j$ carries $\binom ji^{1-D}$ by induction. Beyond this, at AND drop indicators and use independence to bound by
$t^\beta((1-x)(1-y)/(1-xy))^\eta\le t+1-x$,
using $\beta+\eta>1$. Here $V\le x^{1-\eta}$. At unary condition on $Y=e$ in the private moment and drop that event in the child bound. Sum over possible $e$ the charges
$t^\beta(v(\alpha+e\Delta)v(p)/v(z))^\eta$.
The ratio is at most one by total variance and $v(p)\le\Pr[Y=e]$. For $\Delta\ge1/2$ it is at most $2(1-\Delta)$ since $v(\alpha+e\Delta)\le1-\Delta$. Thus charges are $O(t+1-V)$ since $V\le\Delta^{1-\eta}$ and $1-u^{1-\eta}\ge(1-\eta)(1-u)$. The binomial powers sum to $\le j^{2-D}$, absorbed by choosing $D$ once. This proves assembly simultaneously at all orders. Literals have moments $\le2v(p)$, giving read one.

**Growing reads.** Put $H=\lceil\log_{3/2}S\rceil$, $G(k,H)=\sum_{i=0}^{k-1}\binom Hi$ with impossible indices zero. Read at most $k$ gives (5) at
$$B_*=C^k G(k,H)^{1-\beta} S^\beta \tag{6}$$
for absolute $C$. In fact replace $S$ in the last factor by distinct variable count. Split a piece of $m>1$ ordinary leaves (an existing hole counts zero) by descending toward the heavier child until size $\le2m/3$, thus $\ge m/3$. Replace it by a hole. If two holes remain together separate their least common ancestor as a bare gate with its two child pieces and the portion above. Suppress empty identities. At most four pieces of size $\le2m/3$ result, each with at most one hole. Recurse, retaining this depth-$H$ hierarchy through conditioning.

Induct on $k$ with any such remaining depth bound. Group singletons together, others by depth $d$ starting at zero of first split separating occurrences. Condition outside one group. Its variables now belong to disjoint private sets of the parents at that depth. In a parent of $m$ distinct group variables every child with hole fixed reads each at most $k-1$ times, hence has scale
$B=C^{k-1}G(k-1,H-d-1)^{1-\beta}m^\beta$.
With parent hole fixed, $W$ is at most the sum over children and both hole settings, since a changing flip reaches a deepest changing piece with substituted input unchanged. Thus $\|W\|_{4j}\le8B((4j)!)^{D/(4j)}=:R$. For rarer output probability $u$ the directed identity and Hölder give $\mathbb EW\le2Ru^{1-1/(4j)}$. Interpolate first and $4j$-th expectations with powers $3j/(4j-1),(j-1)/(4j-1)$ to get $\mathbb EW^j\le2R^ju^{3/4}$. Since $u\le2v(\mathbb Ef)$ for this parent and $(4j)!\le4^{4j}(j!)^4$ by multinomial expansion, its scale is at most $32\cdot4^D B$ with **unchanged $D$**.

Assemble the independent parents and enlarge $C$ once, replacing $m$ by total group count $m_d$ and $C^{k-1}$ by $C^k$. Singletons use read one. Average by concavity of $v^\eta$ to bound each group's contribution to $W_f$. Sum norms by Minkowski and apply Hölder to the group counts and factors, using Pascal's identity
$1+\sum_{d=0}^{H-1}G(k-1,H-d-1)=G(k,H)$.
This proves (6). For $r=k-1\in[1,H]$, $G\le(\exp(1)H/r)^r$ by expanding $(1+r/H)^H$. Thus $k=o(\log S)$ costs $S^{o(1)}$ beyond $S^\beta$. At $k=\lfloor L/\log L\rfloor,L=\log S$ the extra log cost is $O(L(1+\log\log L)/\log L)$, with no $k!$. The power is sharp already on disjoint iterates of $(AB)\lor(CD)$ at bias $p=1/\varphi$. Bias persists since $1-p^2=p$, and $\mathbb EW$ multiplies by $4p^2=4^\beta$ by independence.

**Rank.** Use Loop 5's $Z$ with these formula bits, arbitrary overlap, dropping deterministic coordinates. By triangle inequality $W_Z\le\sum|w_i| W_{h_i}/(2W)$, so take $1\le J=O(B_*)$ bounding $\|W_Z\|_2$ by (5). On the orthogonal basis of products of distinct centered bits let $D$ multiply by degree, $P$ project through degree $d$, $T_s=\exp(-sD)$. This refreshes independently with probability $1-\exp(-s)$ since $D=\sum_i(I-E_i)$ with $E_i$ resampling bit $i$. Sequential refresh changes score in expected absolute value by $\le sJ$. With $s=1/(d+1)$, $F=\mathrm{sgn}(Z)$,
$$\|(I-P)F\|_2^2\le\langle F,(I-T_s)F\rangle/(1-\exp(-1))
\le4(\Pr(|Z|\le\delta/2)+2sJ/\delta)$$
by twice disagreement and Markov. Thus for small-ball probability $\le\zeta/32$, $d=\lceil16J/(\delta\zeta)\rceil$ suffices at error $\zeta$, rank $\le V_d=\sum_{j\le d}\binom nj$ across every split by factoring monomials.

**Counting with rational biases.** Use (3) with sine. For $G=(Z\pm\delta/4)/2$, $L(\sin G)$ has harmonics $|t|\le K$ with rational complex coefficients by expansion, of mass $\le A=3+2\lceil\log(2K)\rceil$ since variation four over one period gives coefficients $\le1/|t|$ by parts. Set $\xi=e/(8A),s=\xi/(KJ),d=\lceil\lceil\log(2K/\xi)\rceil/s\rceil$. For multiplication by $G$ and $|f|\le1$,
$$|[D,G]f|\le W_G,\qquad \|[T_s,G]f\|_2\le sJ$$
by resampling and integrating the derivative of $T_{s-u}GT_u f$ (refresh contracts both norms). Thus $PT_s\exp(\mathrm itG)$ solves evolution from one with generator $\mathrm iPGP$ up to norm error per unit time $sJ+\exp(-sd)$ by commuting refresh through $G$ and dropping high degrees after refresh. Means are preserved. Integrating against the inverse unitary evolution (self-adjoint $PGP$) bounds harmonic mean error by $2\xi$.

To implement this, approximate each formula uniformly within $\lambda=\xi/(Kn)$ by a rational polynomial of degree $l=O(\sqrt S\log(2/\lambda))$. Build a two-terminal network of literal edges open on truth, AND in series and OR in parallel. Start with unit resistance, at series scale child resistances by leaf fractions. True inputs have open paths of resistance $\le1$, false inputs closed cuts of conductance $\le S$ by induction. Series adds scaled paths and needs one false cut divided in conductance by its fraction. Parallel adds cuts and needs one path.

Add an always open external unit edge $v$ (also its coordinate vector). In the resistance inner product project by $\Lambda$ onto zero-divergence flows and $\Pi$ onto open edges. For $U=(2\Pi-I)(2\Lambda-I)$ take the squared norm of $m^{-1}\sum_{j<m}U^jv$, $m=\lceil16\sqrt{S+1}\rceil$. It lies in $[0,1]$ by isometry. A true path with external edge gives a fixed circulation of norm $\le\sqrt2$ pairing to one with $v$, giving value $\ge1/2$. On false inputs take the oriented cut vector divided edgewise by resistance, positive on the external edge. This $w$ has $\Lambda w=0$ by conservation, $\Pi w=v,\|w\|^2\le S+1$, so $(I-U)w=2v$. Telescoping gives value $\le1/256$. Amplify by probability of at least $r/4$ successes in $r$ trials at this value. False acceptance is $\le2^r256^{-r/4}$ and true rejection $\le(2^{1/4}3/4)^r$ by Markov on two to minus the success count. Take $r=O(\log(2/\lambda))$. Only $\Pi$ varies, affinely, proving the degree bound.

Compute $J$ by replacing bit differences in each $W_{h_i}$ by squared approximant differences, changing it by $\le4n\lambda$. Use one plus ceiling square root of the $|w_i|/W$ weighted average of their second moments, sufficient by triangle and Jensen, still $O(B_*)$. Substitution in $PGP$ changes operator norm by $\le\lambda$, costing $\le K\lambda$ by the same integration. Taylor through $O(K+\log(1/\xi))$ adds $\le\xi$ by $j!\ge(j/\exp(1))^j$ and geometric summation for norm $\le2$. Total error $\le4A\xi<e$.

Multiply via $(x-p)^2=(1-2p)(x-p)+v(p)$, project by dropping terms, average by constant term. Bit cost is polynomial in $N,n,b,S,K,V_{d+4l+4}$ ($b$ again bounds input bit lengths). Products involve at most $d+4l+4$ variables. Resistance products have polynomial bit length, projections use rational linear solves on independent bases (cleared minors bounded by factorial times maximum entry to matrix order). Clear a common denominator for all inputs and fixed matrices. Each expanded term uses polynomially many factors including reductions, integer powers and factorial denominators can be cleared uniformly, and log term counts are polynomial by the displayed power constructions.

Since $V_j\le(\exp(1)n/j)^j$ for $1\le j\le n$ by the binomial estimate, rank is subexponential for $B_*=o(n\delta\zeta)$ and counting for subexponential input and
$$K\log(2K)B_*\log(2K/\varepsilon)/\varepsilon+\sqrt S\log(2Kn/\varepsilon)=o(n).$$
Use (6) with the stress cost above in both. **PORT** under the stated promises. Without margin a threshold subtracting all negative-IP point indicators from $1/2$ has read-one bottoms and exponential rank at constant error by Loop 2.

