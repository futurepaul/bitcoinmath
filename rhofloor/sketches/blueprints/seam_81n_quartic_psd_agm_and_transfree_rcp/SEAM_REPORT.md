# Seam 81N | Heights, tangents and semantic coloring

Logs are binary, except $\ln$. Results are unconditional within their stated models. No external results from the shopping notes are assumed. PSD size is the least order of real symmetric positive semidefinite factors with entries $\langle U_i,V_j\rangle=\operatorname{tr}(U_iV_j)$. Orthogonal diagonalization gives Gram roots, nonnegative pairings and orthogonal images for zero pairings.

## Loop 1. The quartic obstruction is real

A rank-three pairing gives a three-dimensional quotient of the column span by its part perpendicular to the rows. Projection need not preserve positivity. In the diagonal square slack representation take row factors the four coordinate projectors and column diagonals the four cyclic shifts of $(1,1,0,0)$. Projection of a row onto the column span subtracts a multiple of $(1,-1,1,-1)$, giving a negative entry. Worse, the square has size at most three by factoring its ordinary rank-three zero-one slack and taking outer squares of the factors. Yet column factors spanning three dimensions must satisfy the relation $V_1+V_3=V_2+V_4$ since pairing is injective there. Compress to the common sum's support and normalize it to identity by inverse square root, conjugating rows inversely. Each row image is then a simultaneous zero/one eigenspace subset for $V_1,V_2$, by zero pairings with them or their complements. All four patterns occur, requiring four orthogonal nonzero vectors. Thus the pure three-matrix model already loses at order three.

**Independent heights theorem.** At order $2(d+1)$, $d\ge4$, put $D=2^d$, $m=d(d-1)/2$, $N=\lfloor m^2/2\rfloor$. There are fixed rational $x_i$ and slopes $s_i$ such that a full open box of heights $y_i$ gives size at most $2(d+1)$ for
$$y_i-y_j-s_j(x_i-x_j).$$
This is a barrier even for fixed contacts and for arbitrary common positive shifts (one extra coordinate).

Write $v(x)=(1,x,x^2,x^4,\ldots,x^{D/2})$, $P(x)=v(x)v(x)^\top$ with indices $0,\ldots,d$. Choose $N$ distinct positive integers $t_i$, $x_i=t_i^{D-1}$. Use
$$F(x,w)=x^D+D xw-w^D+H(P(x),P(w)),$$
where $H$ is bilinear using arbitrary pairs of entries with $1\le a<b\le d$ on each side. At $H=0$ take $w_i=t_i$, $s_i=F_x(x_i,t_i)$ and base heights $F(x_i,t_i)$.

For every nearby height vector solve simultaneously
$$F_w(x_i,w_i)=0,\quad F(x_i,w_i)=y_i,\quad F_x(x_i,w_i)=s_i.$$
Indeed the linearization eliminates $w_i$ by $F_{ww}\ne0$. The remaining map on perturbations $h(x,w)=H(P(x),P(w))$ evaluates $h(x,x^{1/(D-1)})$ and its total derivative at each $x_i$, since the stationary branch has derivative $-F_{wx}/F_{ww}$. In $t$ these are values and rescaled derivatives of distinct powers $t^{(D-1)\alpha+\beta}$, since the two-bit exponents $\alpha,\beta$ are unique and $0<\beta<D-1$. Keep any $2N$ powers. A nonzero combination of $l$ such powers has at most $l-1$ positive zeros with multiplicity by dividing out its lowest power, differentiating and applying Rolle inductively. Thus the square linearization is invertible. Translate to zero and invert the linear part on the output. The map becomes $z+R(z)$ with polynomial remainder of degrees at least two. On a sufficiently small closed ball it has remainder Lipschitz constant below $1/2$ by telescoping products. For targets in half that ball iterate target minus remainder. Successive differences decay geometrically, giving a solution in the ball.

For any polynomial $g(x)=\langle B,P(x)\rangle$ the tangent remainder at $u$ is a quadratic form in $v_{1:d}(x)-v_{1:d}(u)$ with coefficients continuous in $B,u$. Indeed expansion leaves linear remainders for powers $p_j=x^{2^{j-1}}$ and these obey
$$D_{p_{j+1}}=(p_j(x)-p_j(u))^2+2p_j(u)D_{p_j},\quad D_g=g(x)-g(u)-g'(u)(x-u).$$
For $g=x^D$ this gives strictly positive diagonal coefficients at positive $u$. Small perturbations preserve definiteness by bounding each cross term by half the sum of squares. Split the slack at $F(x_i,w_j)$. The first part $F(x_i,w_i)-F(x_i,w_j)$ is the tangent remainder of $-F(x_i,\cdot)$ at $w_i$, the second that of $F(\cdot,w_j)$ at $x_j$. Thus each part pairs a PSD form (pull back differences using coordinate zero) with the opposite rank-one matrix $P(w_j)$ or $P(x_i)$. Take block sums. Off-diagonal slacks are strictly positive. Ordinary rank is three since the points are strictly convex and the supporting lines have distinct slopes and cannot all concur (at the base the intercepts are a strictly concave function of slopes, by differentiating along the stationary branch, and small perturbations preserve a nonzero minor).

In particular no nonzero polynomial in these heights vanishes universally, by univariate interpolation successively. The same holds on rational points by density. This defeats the proposed subquartic shared-parameter elimination via a universal height relation. It gives no uniform radius for these boxes and no upper bound for worst-case PSD size.

## Loop 2. Robust rational matrices and stratification

For integers $N\ge16$, $2\le L\le N$, $1\le r\le N$, set $s=r(r+1)/2+3$. Take nonnegative integer $T$ with
$$25(s+rT)<N\log_N L.$$
A finite deterministic search produces
$$A_{ij}=((i-j)^2+u_i-u_j+\epsilon)/N^2,\quad
u_i\in\{1,\ldots,L\}/(4L),\quad \epsilon=1/(16L),\qquad 1\le i,j\le N.$$
Both feature triples $1,i,i^2\pm u_i$ are independent by second differences and the coupling is invertible. Entries lie in $[1/(16LN^2),1)$ with logarithmic bit lengths. For **every** order-$r$ factorization approximating $A$ to entrywise absolute error
$$\eta=1/(256LsN^2),$$
the sum of the largest $\min(s,N)$ factor ranks on **each** side exceeds $T$. No ordinary rank condition is imposed on the approximant.

Here is the decoder proof. Scale back by $N^2$. Allow either orientation $\sigma=\pm1$ by transposition. Normalize row factors to sum to identity on their support by inverse square root and conjugate compressed columns inversely, padding back. Pairings persist since all row images lie on that support. Compression cannot increase ranks. The columns have traces at most $2N^3$ by column sums. All rectangular Gram roots can therefore have entries in $[-N^2,N^2]$, with column count the rank. For unknown symmetric $U$ use the linear equations in features $1,i,i^2+\sigma u,U_{ab}$ with residual
$$i^2+\sigma u-2ij+j^2-\sigma u_j+\epsilon-\langle U,V_j\rangle.$$
Pick a maximum absolute volume basis of these coefficient vectors in their span. Every vector uses coefficients of modulus at most one by replacing one basis element in the determinant. There are at most $s$ slots. If the indicated rank sum on the column side is at most $T$, encode each used slot by $j,u_j$, rank and a nearest $N^{-20}$ grid Gram root of $V_j$, padding unused slots. The two orientations together have at most $2N^{4s+24rT}<L^N$ descriptions since each scalar grid has at most $N^{24}$ choices.

At row $i$ try all allowed $u$ and all square grid roots in the same box for $U$. Return the least $\sigma u$ passing all encoded equations to tolerance $1/(128Ls)$, translating back to $u$. Discard incomplete arrays. Rounding either or both roots changes pairings by at most $4r^4 N^6 N^{-20}\le4N^{-10}$ by expanding products of four entries. Thus the true value passes ($s\le N^2$). Any passing witness has true basis residuals at most $1/(64Ls)$ and diagonal residual at most $1/(64L)$. Positivity forces $\sigma u\ge\sigma u_i-\epsilon-1/(64L)$, excluding every smaller grid choice. The first lexicographically missing array proves the claim.

With $L=N$, taking $T=sr$ excludes all sizes $r\le cN^{1/4}$ for small absolute $c$ and large $N$, even at error $N^{-4}$. With $L=2$ the ratio is below $32N^2$ and the bound becomes $\Omega((N/\log N)^{1/4})$. With $L=N$ and a rank cap $t$ on one side, take $T=st$ to get $\Omega((N/t)^{1/3})$ under that cap (at error $1/(256N^5)$). These are separately parameterized searches. The first construction also excludes entrywise relative error $N^{-4}$ since entries are below one. No efficient search is claimed.

A span cap $h$ on one side permits replacing $s$ throughout the decoder by $\min(s,h+3)$ since only that many independent equations exist. This yields the proposed square-root bound for constant span. A cap on individual factor ranks alone does not imply small span. The outer products of $e_i$ and $e_i+e_j$ for $i<j$ together span all symmetric matrices by subtraction (include every $e_i$). Conversely both sides may have large ranks and spans even at ordinary rank three. Split order $2l$ into equal blocks. In the first take rows $I+P_i$ with $P_i$ ranging over zero and the preceding projectors, columns identity, and in the second reverse roles. Add one scalar block with positive factors $z_i,w_j$ independent of the respective traces and constants as vectors. The table is a sum of a row term, a column term and $z_iw_j$, hence rank three. Differences projected to the varying blocks span dimension $l(l+1)/2$ and all factors have full rank. This example concerns given factors only. The unrestricted exponent beyond $1/4$ remains open here.

## Loop 3. Exponential tangent slack in doubly logarithmic size

For $0<\epsilon<1/2$ and $x,t\in[0,1]$ put $S=e^x-e^t(1+x-t)+\epsilon$. Write $u=e^x,v=e^t$. Then $S=vD_{-\ln}(u,v)+\epsilon$.

**Upper bound $O(\log\log(4/\epsilon))$, using blocks of size at most two.** Start at $a_0=1,b_0=2^{-p}u$, $p=\lceil\log(2^{20}/\epsilon^2)\rceil$, and simultaneously replace $(a,b)$ by $((a+b)/2,\sqrt{ab})$. Take $n=2\lceil\log p\rceil+2$ steps and $f(u)=\pi/(2a_n)$. We verify the approximation on $[1/2,4]$.

The integral
$$I(a,b)=\int_0^\infty\frac{dz}{\sqrt{(z^2+a^2)(z^2+b^2)}}$$
is invariant. Substitute $w=z-ab/z$ to get the integral on the real line with denominator $\sqrt{(w^2+4ab)(w^2+(a+b)^2)}$, then use evenness and rescale by two. Also $I(a,a)=\pi/(2a)$ by arctangent. The ratio $a/b$ becomes at most its square root, hence is at most two after $\lceil\log(p+1)\rceil$ steps. Thereafter excess $h=a/b-1$ becomes $(\sqrt{1+h}-1)^2/(2\sqrt{1+h})\le h^2/8$. Thus final excess is at most $2^{-3(2p-1)}$ since at least $\lceil\log p\rceil+1$ steps remain. Squeezing by equal arguments and $b_n\ge2^{-p-1}$ gives $|I-f|\le2^{-2p}$.

Differentiating at $b>0$ and setting $z=bs$ gives
$$-b\partial_b I(1,b)=\int_0^\infty(1+s^2)^{-3/2}(1+b^2s^2)^{-1/2}\,ds\in[1-b,1].$$
Differentiation is justified by uniform derivative tail $O(z^{-4})$ on compact positive $b$ intervals and ordinary differentiation on bounded intervals. The estimate uses $1-(1+y^2)^{-1/2}\le y$ and the integrals of $1,s$ against the first weight, both one by elementary antiderivatives. Hence $E=-\ln u-f(u)+I(1,2^{-p})$ has $|E|\le4\cdot2^{-p}$ by integration from one.

The remainder of the geometric mean at $(A,B)$ evaluated at $(a,b)$ is
$$-\tfrac12\big((B/A)^{1/4}\sqrt a-(A/B)^{1/4}\sqrt b\big)^2.$$
For a composition add to this the argument remainders multiplied by the two outer partials at the tangent point, by expanding definitions. Those partials are positive. Thus the negative remainders of both iterates are nonnegative combinations of one such square per step, with coefficients depending only on $v$ (the arithmetic update just averages). For reciprocal the outer remainder is $(a-A)^2/(aA^2)$ and derivative negative. Therefore $D_f$ is nonnegative, proving convexity, and has size at most $2(n+1)$ since each square of a two-term separated sum pairs two outer squares, and nonnegative separate multipliers can be absorbed.

On $[1,e]$ bracket $f'$ by secants of step $2^{-p/2}$ on both sides. Since $(-\ln u)''\le4$ on the enlarged interval, $|E'|\le10\cdot2^{-p/2}$. Add to $vD_f$ the product $v(E(u)+4\cdot2^{-p})$ and the affine-in-$u$ residual
$$\epsilon-v(4\cdot2^{-p}+E(v)+E'(v)(u-v)).$$
It is positive at both endpoints since $e<3$ and by the choice of $p$, hence two nonnegative products suffice by interpolation. This proves the upper bound for the entire kernel.

**Lower bound, also robust.** Allow common diagonal blocks of orders $r_j$ with row ranks at most $t_j$ in those blocks. Put $n=1+\sum r_jt_j$ (omit zero blocks), $D=(8n+3)5^n$, $N=(D+1)^2$. On the common grid $i/N$, $0\le i<N$, even error $\epsilon$ is impossible when $\epsilon<N^{-10N^2}$.

Indeed suppose otherwise. Normalize rows blockwise as in Loop 2. For symbolic $x$ let $F$ be the sum over grid columns $t$ of squares of
$$z-e^t(1+x-t)-\sum_j\langle Z_jZ_j^\top,V_{tj}\rangle,$$
where the $Z_j$ have shape $r_j\times t_j$. At each grid $x$ minimize $F+\epsilon z+\epsilon^2\sum_l w_l^6$ over the $n$ variables $w=(z,(Z_j))$. A minimum exists by growth at infinity. At the true roots and $z=e^x$ the objective is at most $\epsilon e^x+6N\epsilon^2$ since roots have entries bounded by one and slack error from unshifted is at most $2\epsilon$. The diagonal gives $z\ge e^x-\sqrt F$. Hence $F\le\epsilon\sqrt F+6N\epsilon^2$ and $|z-e^x|\le 6N\epsilon$.

At any stationary point replace $w_l^5$ by $-(\partial_l F+\epsilon{\bf1}_{w_l=z})/(6\epsilon^2)$. This lowers variable degree and adds at most two to $x$ degree. Reduce $z$ times each monomial with all exponents below five, obtaining a square table of dimension $5^n$, entries of $x$ degree at most $2(4n+1)$ by counting replacements. The vector of monomial values, including one, is an eigenvector with eigenvalue $z$. The characteristic determinant gives a polynomial monic in $z$ of total degree at most $D$ vanishing at every fitted point.

This contradicts invertibility of evaluation on $x^az^b$, $0\le a,b\le D$. At exact heights columns are $(i/N)^a\lambda_b^i$, $\lambda_b=\exp(b/N)$. Start with powers $i$ at nodes $\lambda_b+jh$, $0\le j\le D$. Their determinant up to sign is the product of differences by alternation, degree and leading coefficient. Replace each column $a$ in each block by its forward difference of order $a$ from zero divided by $h^a$ (triangular with diagonal $h^{-a}$), and let $h$ tend to zero to obtain derivatives by Taylor expansion. Internal differences leave products of factorials, external ones have limits of magnitude at least $1/N$. Changing derivatives to $(\lambda\partial_\lambda/N)^a$ multiplies diagonals by $(\lambda_b/N)^a$. Thus magnitude is at least $N^{-2N^2}$. Perturbation costs at most $N!\,N D\,4^{ND}6N\epsilon<N^{-2N^2}$ by telescoping each permutation product.

Choosing the largest integer variable budget meeting the error test gives $\sum r_jt_j=\Omega(\log\log(1/\epsilon))$ on suitable grids since the next threshold has double log $O(n+1)$ (pad unused variables with sixth-power penalties). Thus bounded block orders or bounded row ranks give a matching total-size lower bound. Unrestricted size still lies between square root and first power of this double log.

## Loop 4. A fractional sweep with random rainbow extensions

Let $q=2^e$, integer $e\ge256$, $K=q+1$, $G=q^K$, $a=8$ or $9$, $m=q^a$, $A=aKe+1$. Rows $X=[0,m)^K$ are binary-encoded integer addresses. Each labeled address $(i,u)$ has a Bob word of a common power-of-two alphabet divisible by $q$. Low $e$ bits give its color. For every two positions, address choices there and common color forbid by a clause that both addresses are chosen and both words have that color. The formula has polynomial size in $q$ and word length, and is contradictory by pigeonholing.

A binary semantic DAG points from the empty clause to input clauses. Each line is a disjunction of linear bit inequalities, width its number of tests. At each internal line the falsifying assignments are covered by those of its one or two children. Thus for fixed words the row section $F$ falsifying it is an intersection of comparisons $h(x)\le g(W)$, and is covered by child sections. Even arbitrary such local scores work. Count all vertices in $V$.

Fix all high bits. A line may designate good sections, provided with probability at least $3/4$ over independent uniform colors **all** actual sections are good. At each vertex allow at most $2^C$ good sections, integer $C\ge A$. Give fixed row orders nonnegative weights totaling at most $U_f\ge1$ per vertex. For every good $F$ and $x\in F$ require weight at least one on orders whose prefix through $x$ is contained in $F$. Take just one full root order of weight one. Leaves can use a single order listing the specified address pair first.

**Sweep.** For $J=16C,\ r=192qJ$,
$$V\le G^{1/2}\quad\Longrightarrow\quad m^K<2VU_f r^K.$$
This saves a factor $K$ in $r$ over single prescribed completions.

Process children before parents with permanent global row deletions. At an internal vertex scan each order separately on rows present at its start. Select a row unless some proper subset $S$ of its $K$ labeled addresses occurs in $r^{K-|S|}$ earlier selections of that order. Otherwise record such a core and those witnesses. Every subset, including a full row, has selection count at most its cap, hence each order selects at most $r^K$. Delete rows of total selection weight at least one, costing at most $U_fr^K$ rows. For each remaining row and each good section containing it fix a canonical unselected covering order and its record. At leaves record the two addresses of the clause. All ties are independent of colors.

We seek a coloring on which every surviving row in the actual section at processing time (after that vertex's deletion) has a repeated color on its canonical core. This holds at leaves. Fix a parent record including its section and two proposed good child sections covering the witnesses. Each witness survived both child scans. Assign it deterministically to a covering child and its canonical record. These choices are fixed before sampling. Condition on arbitrary distinct colors on $S$ and put $h=K-|S|$. A witness succeeds when its assigned child core is rainbow. If that core uses $d$ free addresses outside $S$, they need distinct colors from $Q$ available, where $Q\ge h-1$ and $Q\ge d$ since the core has size at most $q$.

For two witnesses sharing $l$ free addresses their joint success probability divided by the marginal product is at most $(6q/h)^l$. Indeed revealing one witness fixes $i\le l$ relevant colors in the second. For $i>0$ the ratio is at most $q^i/(Q)_i$ with falling factorial, and $(Q)_i\ge(Q/3)^i$ since the initial decreasing factors have geometric mean at least $(Q!)^{1/Q}\ge Q/\exp(1)$ by integrating $\ln$. Also $Q\ge h/2$ when $i>0$. For $i=0$ the ratio is one.

Independently label addresses outside $S$ uniformly in $[J]$. For label $j$ average over witnesses the indicators of success with all $h$ free labels equal to $j$, each divided by its own probability. This variable has mean one and variance at most
$$\mathbb E(6Jq/h)^l-1\le(1+6Jq/(hr))^h-1\le1/31.$$
Here the pair is independent uniform with replacement. Given the first, the second contains any specified $i$ free addresses from it with probability at most $r^{-i}$ by the cap on their union with $S$. Expand the power as a subset sum and bound the binomial series by a geometric series. Some fixed partition has total conditional mean squared deviations from one at most $J/31$. At least half the labels thus have conditional probability of zero at most $2/31$. They use disjoint colors. Failure of every witness therefore has probability at most $(2/31)^{J/2}<2^{-J}$, uniformly over the conditioning on $S$.

Union over at most $V m^K 2^{3C}$ records and child choices. When all sections are good, earlier witnesses lie in the actual parent section and are covered. Thus a rainbow parent core would force a rainbow child core, a contradiction by induction. If at least half the rows survive the whole process, repeat the estimate on all survivors with $S$ empty and their root cores. Now inclusion probabilities for $i>0$ are at most $2m^{-i}$, so variance is at most $2/31$ for $m\ge r$, and failure at most $(4/31)^{J/2}<2^{-J}$. Including this event still costs less than $1/4$ since $C\ge A$. A rainbow root core is impossible. Fewer than half survive, proving the inequality (trivial if $m<r$).

This proof needs genuine containment and nonnegative accounting. Signed total alone fails even for singleton sections on $M>r^K$ rows outside a spare $[r]^K$ grid. Give unit mass to one order starting at each target and mass $1-M$ to an order starting with that grid. All coverage constraints hold at total one, but the grid saturates the empty core, so all $M$ targets are deleted despite signed budget $r^K$. This tests the direct signed substitution only.

## Loop 5. Wider banks and independent comparisons

Each regime below gives $V>G^{1/2}$. Assume the contrary. With $C=4A$ one has $r<q^{2+1/8}$ and with $C=2KA$ one has $r<q^{3+1/8}$ by substitution ($2^{18}e<2^{e/8}$ at 256 and the ratio decreases). A single comparison on rows costs at most $A$ section bits by sending a cut rank.

**Independent Bob scores.** On the fixed color slice allow $t=2,3$ arbitrary comparisons on each line with mutually independent Bob scores within the line. In particular any coefficients on disjoint sets of color bits work. Alice scores can overlap arbitrarily. Dependence across lines is unrestricted. Smaller widths pad with constants.

Represent each threshold by a uniform variable in $[0,1)$ using cumulative probability intervals in increasing score order and fresh uniform tie variables inside the realized intervals. The uniforms are independent within the line. A row passes test $j$ precisely when the uniform is at least $p_j(x)=\Pr[g_j<h_j(x)]$. Omit rows with a cutoff one. For fixed row let $d_j$ be the common initial binary digit count of uniform and cutoff (use terminating expansions at dyadics). Infinite agreement has probability zero. Then
$$\Pr[\sum d_j\ge B]\le(B+1)^t2^{-B},\qquad
B=\lceil(a+1/2)Ke+32\log A\rceil,$$
by union over allocations of $B$ matching digits. Since $B<2A$, union over rows and lines costs less than $1/4$.

For a passing row omit a longest agreement test. Specify for every other test the uniform through the first differing digit. These lengths sum to at most $(1-1/t)(B+t)$. For each such code list first all rows passing those tests for **every** uniform in the indicated intervals, sorted by the omitted Alice score, then the rest. The appropriate prefix covers the row inside the actual section. Designate as good every section covered by these fixed orders. This eliminates the auxiliary randomness because goodness depends only on the section. The order count is bounded by
$$t(B+t+1)^t2^{(1-1/t)(B+t)}\le G^{(1-1/t)(a+1/2)+1/32},$$
using $\log A\le2e$ and $K\ge2^{256}$. For $a=9,t=3$ or $a=8,9,t=2$, take $C=4A$. In the tightest case $2+1/8+1/2+19/3+1/32<9$ with room for $\log_G2$, contradicting the sweep.

**Sharp loss for this exceptional-section method.** Let $M=m^K$, $t=2,3$, and $256\le V_0\le G^{1/2}$ a power of two. Take the largest power of two $T$ with $T^t\le MV_0$ and $S=8^{t-1}T/V_0$, an integer at most $T/4$. Encode independent row fields $x_1,\ldots,x_{t-1}<T/8$ and $z<S$ (nonnegative, product $T^t/V_0\le M$). Compare the $x_i$ and $T/2+z-\sum x_i$ to independent uniform thresholds below $T$ from color bits. All tests are bit-linear. The matching threshold tuples have probability $1/V_0$. Even discarding $1/(4V_0)$ probability leaves some fixed $z$ with at least $3/4$ of its tuples good. Their sums are equal, so no matching row belongs to another such section. A nested order can cover at most one, forcing $\Omega(T^{t-1})$ total weight. This matches the upper exponent up to polynomial factors in $A$ (use $B=\lceil\log(MV_0)+32\log A\rceil$ above for per-line risk $1/(4V_0)$).

**Arbitrary tier dependencies.** Here use $C=2KA$. Besides one unrestricted comparison allow $b$ further tests, $1\le b$, $b(d+2)\le K/2$, integer $d\ge1$. Use word alphabet $D=q^{\lceil4K/b\rceil}$, $1\le P\le q^d$ integral, $T=\lfloor G^{4/b}\rfloor$. Each Bob score has arbitrary finite length $L$ and form
$$\sum_{j=1}^L(2T)^{1-j} u_j\cdot W/(PD)+(2T)^{-L}\xi,$$
with integral vectors of one-norm at most $P$, $|\xi|\le1$, and joint tail range at most $G^2$ per line. No tier direct sums or isolated scans are required, even at eight.

Choose high words $W^0$ independently uniformly on multiples of $q$ below $D$, writing $W=W^0+y$ for colors $y$. For each row scan signs then tiers in fixed order. Subtract exact earlier terms of this sign from its threshold and divide by the current coefficient to get $c$. Outside
$$|c-u_j\cdot W^0/(PD)|\le R=1/T+(q-1)/D$$
decide the sign immediately since the remaining geometric tail is below $1/T$. Inside, recover the full dot using earlier requested vectors if spanned, otherwise request the signed low dot $u_j\cdot y$ and append the vector. At the end of the tiers decide using the tail. Allow early rejection.

For any run, the requested vectors are determined by just the list of requested sign names. On each named sign take the first still unprocessed vector independent of earlier requests. An earlier independent vector could only have been skipped by finishing that sign, after which it cannot be named again. Skipped dependent tiers of a named sign are spanned at their visit. Thus for fixed names and proposed low answers each new $c$ is determined by earlier requested high dots, answers and the row. Unnamed finished signs have no effect on it.

For $n=4b$ requests fix all but $n$ pivot coordinates of $W^0/q$ using a nonsingular minor of the independent vectors. Each successive integer dot of this lattice lies in an interval of length $2PDR/q$ fixed by earlier dots. Each tuple determines at most one pivot tuple. Relative cost per request is at most $2PR+q/D\le8PqG^{-4/b}$. Hence probability of any such run on **any** low completion is at most
$$G^a V[b(2P(q-1)+1)8Pq]^nG^{-4n/b}
\le G^{a+1/2+4-16}<1,$$
since the bracket is at most $q^{2(d+2)}$. Fix good high words. For each padded transcript of names and answers and joint tail value, list the rows replaying it and passing the bank first, sorted by the unrestricted score. Replaying tests answers only where requested. With the actual tails and answers consistent with the reconstructed vectors every row of the first block really passes the bank. Every passing row has such a transcript. Thus
$$U_f\le (1+b(2P(q-1)+1))^{4b}G^2\le q^{4b(d+2)}G^2\le G^4.$$
The section bits fit by sending all cuts. Since $3+1/8+4+1/2<8$, the sweep contradicts the size hypothesis. This allows linear width for fixed $d$.

At nine one may **combine** the independent pair with a bank of at most $K$ additional tests having at most $G^{1/2}$ possible joint passing sets on the fixed slice. Cross-dependence with the pair is immaterial. Restrict each pair order to each such set, appending its complement. Use $C=2KA$ and $3+1/8+1/2+19/4+1/32+1/2<9$. For example use arbitrary tests of $K$ separate low fields of $\lfloor e/2\rfloor$ bits. Lines of the tier regime may coexist if the pair independence and set counts hold for every high choice. For the older small joint dimension regime, a basis of $s$ integral dots of one-norm at most $q^d$ takes at most $q^{(d+2)s}$ values on low colors. If $(d+2)s\le K$, adding $G^2$ joint tail values and sorting by one unrestricted score gives $G^3$ orders and at most $G^3 2^A$ sections even for arbitrary bank width.

## Loop 6. TRY 2 verdict | SPLIT PORT

**PORT for exact fractional coverage.** Loop 4 proves the proposed sweep, with even smaller $r$. There is a genuine integral gap at the specified cutoff. Put $B=G^4/4$, $n=q$. Use disjoint row bit fields for a group in $[B]$ and label in $[n]$, ignoring other bits. Bob supplies a group and two labels by independent low fields. Require equality of groups by two comparisons and exclude both named labels. For each label $i$ and each name $z$ use
$$1-\operatorname{dist}(\text{row label},i)\le\operatorname{dist}(z,i),$$
where Hamming distance to a constant is affine. This uses $2n+2$ tests and at most $Bn^2$ sections. Direct enumeration of distinct sections costs $B(n+\binom n2)>G^4$.

For each group put its rows first in uniformly permuted label blocks with total weight three. Each required label precedes both excluded labels with probability at least $1/3$. Conversely take one representative per label. Only orders starting in that group help. On any triple of representatives each of the three must precede both others to cover its own demand excluding those two, so group mass is at least three. Hence $U_f=3B$ exactly, and Loop 4 with $C=4A$ applies at either $a$.

With $l$ integral orders starting in a group order the representatives by first occurrence in each. From the first list successively extract a subsequence monotone in each other list of final length at least $n^{1/2^{l-1}}$. Indeed increasing and decreasing subsequence lengths ending at each position give distinct pairs, so one maximum is at least square root. Three remaining representatives would leave the middle one never first. Thus $l$ grows unboundedly and exceeds four here. Integral coverage fails at $G^4$.

**STOP for an exponent gain by weighting alone.** Sampling $\lceil U_f(A+C+1)\rceil$ orders proportionally misses any demand with probability at most $\exp(-(A+C+1))$. There are at most $2^{A+C}$ demands. Greedily maximizing uncovered hits gives the same decay by averaging. Thus this loss fits the sweep slack in the example. For unrestricted comparisons even two opposite inequalities can require equality to a full row encoded in colors. Every singleton needs its own first row. More generally for all boxes on $k$ independent fields of alphabet $T$, a largest constant-sum layer of size $D_*\ge T^k/(k(T-1)+1)$ forces that much fractional weight by the same private-row argument. On that layer alone it is attained by one order per box. Neither signed substitution nor fractional rounding settles unrestricted semantic DAGs.

