# Seam 81F · Restrictions, influence and cubic tables

All logs are binary except ln. Inputs mentioning read $k$ have at most $k$ occurrences per variable. Formula size counts variable leaves with repetition. Constants and unary Boolean gates are free. B2 allows every binary gate. Algebra of bits uses the field of two elements. Multilinear expansions exist by point indicators and are unique by successive evaluation on subsets. A flat is an affine subspace. All results below are unconditional theorems with their stated hypotheses. The proposed applications requiring extra structure are explicitly conditional. No external paper is needed.

## 1. Unrestricted B2 · a continuous deletion inequality

**Theorem.** Let $\mu$ minimize the number of nonlinear gates over formulas computing a function. Under independent retention $p$ and independent fair assignments elsewhere, an $L$-leaf formula satisfies
$$
 \int_0^1 E\mu(f_p)\,{dp\over p^2}\le 3L,\qquad
 \sum_{j\ge0}2^j E\mu(f_{2^{-j}})\le6L .
$$
These also hold for the actual simplified counts below. Consequently every fixed
$c<(2/3)\ln 2$ gives polynomial-dimensional constant flats at $L\le cN\log N$.

Clean constants and projections, and collapse single-variable subtrees. Every essential binary table is XOR or AND up to input and output flips, by inspecting its weight. The latter type is nonlinear. At a nonlinear gate with a literal child replace that variable in the opposite subtree by its propagating value. The blocking value makes the opposite subtree irrelevant. Repeat size-decreasing cleanups. Only deletions and flips are needed and each remaining binary vertex keeps its type.

Let $\ell,m$ be current leaf and nonlinear counts. Let $h_i$ count nonlinear gates with exactly $i$ literal children. Delete each variable at rate one by independent exponential clocks, assigning a fair bit. Equivalently at time $u$ retention is $e^{-u}$. Rates below sum over single-variable deletions in the current state, averaging the two bit choices. Write $\ell+D$ for the rate of leaf loss, so $D$ charges the extra deletions of other variables. Then
$$
 D\ge h_1+h_2,\qquad
 \text{rate of nonlinear loss}\le h_1+2h_2+D .
$$

A blocking literal deletes its entire opposite side, of size at least two for a one-literal gate. For the same variable all these gates are disjoint by cleanup. For the second inequality first remove the occurrences of the deleted variable and suppress unary vertices without exploiting blocking. A nonlinear vertex disappears here only with a literal child on that variable since no larger subtree uses just that variable. Each further lost binary vertex can be paid by a further lost leaf by the full binary tree identity, including collapse to the empty tree. Summing rates gives the two inequalities.

For $P=\ell-m/3$, the infinitesimal drift is therefore
$$
 {\cal L}P\le-\ell-2D/3+(h_1+2h_2)/3\le-\ell=-P-m/3.
$$
There are finitely many states and the probability of multiple deletions in an interval of length $du$ is $O_N(du^2)$, so expectation differentiates by this rule. Integrating the derivative of $e^u EP$ gives the integral bound even with $L$ replaced by initial $P$. Counts decrease along trajectories. For $j\ge1$ the interval $[2^{-j},2^{1-j}]$ contributes at least $2^{j-1}Em_j$ to the integral. Adding $m_0$ gives the second bound. The drift coefficient $1/3$ is best for this exact inequality with $P=\ell-\gamma m$ and right side $-\ell$. For $(ab)\lor(cd)$ on distinct bits each deletion loses one leaf and one gate or two leaves and two gates with equal probabilities. All gates are nonlinear, so $6(1-\gamma)\ge4$ is necessary.

**Adaptive cleanup.** A subtree with $r$ nonlinear gates can be held at any attainable value by $\le r+1$ affine equations. Pick a witnessing point. Process nonlinear gates bottom up, holding one now affine input at that point's value. The resulting output is affine and needs at most one last equation. All costs count codimension, so dependent equations consistent at the point are harmless.

Leave the topmost nonlinear subtrees with $\le D$ nonlinear gates alone, where topmost means having no nonlinear ancestor. Their degrees are at most $D+1$ by addition and multiplication in a tree. In each larger top subtree with $r$ nonlinear gates choose the child with fewer nonlinear gates and force its blocking value for cost $\le(r+1)/2$. If unavailable, that child is identically propagating on the current space. In this case one must process the other child recursively, since its degree can still be high. More precisely always suppress constant-input gates before selecting the next top subtree. The subtrees actually killed are disjoint in the original tree. Total cost is at most $(1+1/(D+1))m/2$. The output is now of degree at most $D+1$, since all remaining top subtrees are joined by affine gates.

For $L\le cN\log N$ choose $D$ fixed and $a<1$ such that
$3c(1+1/(D+1))<2a\ln 2$.
By integrating $e^u Em$ some $u\in[0,a\ln N]$ has $Em\le3pL/(a\ln N)$. Since the mean surviving dimension including unused bits is $pN$, some realization after cleanup retains $\Omega(pN)$ dimensions. On an $n$-space, one polynomial of fixed degree $b\ge2$ is constant through any prescribed point in $\Omega_b(n^{1/(b-1)})$ dimensions. Write $\Delta_v f(x)=f(x+v)+f(x)$. Indeed after $j$ directions require the difference along a new direction of each iterated difference along $i<b$ old directions at the base to vanish. These are all new coefficients by subset expansion. They have total degree at most $\sum_{i<b}(b-i)\binom ji$ in the new vector, since differencing lowers degree. On a complement of dimension larger than that sum there is a nonzero common zero. The product of one plus each test has even sum since every monomial misses a bit, and zero already contributes one. This proves the assertion and the theorem.

## 2. Large constants and the limits of pruning

**All constants at bounded product depth.** Allow unbounded sums and products with arbitrary edge flips. Count product layers on a path, ignoring sums. For every fixed layer bound $h$, every $C$ and $L\le CN\log N$, polynomial flats follow. Indeed thinning at $a=1/2$ gives an outcome on $n\ge\sqrt N/2$ variables with $m\le K_C n$ by variance $\le pN$ and Markov (take $K_C=48(C+1)$). Use the original fan-in grouping, suppressing unary gates. Each product of fan-in $k$ charges $k-1$ surviving binary nonlinear gates. Indeed in a binary expansion of a product, a propagated constant either kills a subproduct or removes a factor. A collapsed subproduct can be treated as a single factor. No regrouping across an edge flip is required. Fixing constants and removing gates does not increase the layer bound.

Visit products top down. For fan-in $k>B\ge2$, after constant suppression choose an input cheapest to force blocking, using the previous certificate with cost bounded by one plus its nonlinear count. This costs at most $(r+1)/k$ for a whole subtree of $r$ nonlinear gates. Suppress newly constant gates as needed. Killed subtrees are disjoint, so total cost is at most $2m/B$. With $B>4K_C$ the remaining degree is at most $B^h$, proving the claim. More generally the same argument works if the residual product of fan-ins on every path is bounded. For XORs of products of affine forms this handles unbounded original degrees and all constants. A constant result off $q$ exceptional points on an $n$-flat also gives exact constancy in dimension at least $n-\lceil\log(q+1)\rceil$ when nonnegative, by taking an unoccupied fiber of a linear projection.

**Sharp limitation on explicit term killing.** On $N=2^h$ coordinates use nested blocks of sizes $4,16,\ldots,N$ for even $h$. XOR the products of the first three quarter parities per block. Size is $3Nh/8$. Setting the first bit of every smallest block to zero and imposing parity zero in each smallest block leaves $N/2$ dimensions and kills every term. Yet for $2^{-h+2}\le p\le1$, pick the smallest size at least $4/p$, hence below $16/p$. Each of its blocks has a survivor in every quarter with probability at least $1/16$ since $(1-p)^{1/p}\le e^{-1}$. If $r$ blocks succeed, reducing even the whole function to degree two costs at least $3r/4$.

Indeed take one survivor per quarter and three directions in each successful block, adding the fourth unit vector to each of the first three. On this $3r$-space through any base, coarser products are constant by parity and finer ones vary on at most one bit. The cubic part is a sum of disjoint triple products. A restriction of codimension $b$ intersects in directions of dimension at least $3r-b$. Its third difference vanishes there. A vector one on all echelon pivots hits at least $(3r-b)/3$ triples. Contracting with it gives a bilinear form of rank twice the number hit, since each nonzero contraction of a three-bit determinant has rank two by a basis change. Vanishing on that direction space costs at most $2b$ rank by deleting rows and columns. This proves the claim. Hence the expected cost is $\Theta(pN)$, the upper bound following by fixing every survivor. The example requires no cubic reduction for a polynomial flat.

**STOP for the inference from layer counting.** A chain $F_i=x_i F_{i-1}+y_i$ from $F_0=z$ has unbounded degree and depth even with binary products only. It already has a cheap blocking equation. Conversely expanding arbitrary products over sums before pruning can turn $\prod_i(x_i+y_i)$ into $2^k$ terms for $k$ disjoint pairs. Neither bounded residual depth nor cheap expansion follows from the size bound. The all-$C$ unrestricted theorem, any superlogarithmic factor and $N^{1+\epsilon}$ remain open here.

## 3. Fixed trees remove the log-log loss

**Explicit unrestricted $\Omega(N^2/\log N)$.** Use $m$ selector bits $z_i$, $a=\lfloor m/b\rfloor$ disjoint blocks of $b=\lceil\log(m+1)\rceil$ bits, and distinct nonempty subsets $U_i$ of $[b]$ in binary order. Output
$$
 \bigoplus_{j=1}^a\bigoplus_{i=1}^m z_i\prod_{u\in U_i} x_{ju}.
$$
Setting other blocks to zero gives $2^m$ distinct restrictions by monomial independence. In a **fixed** formula, trace paths from the $l$ leaves on this block to the root. All side branches outside are constants. Suppressing unary paths leaves a fixed binary tree, with fixed leaf labels and fixed branching gates. There are at most $2l-1$ path slots including the stem, each allowing only four unary maps, even when the composed map is constant. Thus $m\le 4l$ and summing proves the bound since $N=m+ab$. The flat $z=0$ persists.

**Exact order ceiling for this counting rule.** For any fixed affine lift of $b$ parameters and variable translations, charge occurrences on its nonzero rows. Leaf linear parts are fixed and their shifts absorbed into the unary slots. The log number of distinct tables is at most $\min(N,2^b)$ by translation count and table length. The same ceiling holds for any selected subset of translations, including ones chosen by zero tests. Even packing many such tests fractionally with total weight at most one per coordinate, their summed log counts are $O(N^2/\log N)$. Each rank-$b$ lift uses at least $b$ rows and $\min(N,2^b)/b=O(N/\log N)$ by splitting at $(\log N)/2$ for $b\ge1$. This rules out quadratic growth by the fixed linear charge alone. Varying the linear parts invalidates the four-map argument, since a single literal can already realize every nonzero linear form by changing its row. Stronger unrestricted explicit bounds remain open here.

## 4. External conditional means give pure power in a read-two class

Use arbitrary independent inputs with probabilities $p_i$, literals of either sign, binary AND and OR. Put $v(x)=x(1-x)$,
$$
 W_f(X)=\sum_i \Pr[X'_i\ne X_i\mid X]\,[f(X)\ne f(X+e_i)],\quad
 I(f)=\sum_i v(p_i)\Pr_{X_{-i}}[f(0)\ne f(1)]
$$
where the arguments specify bit $i$ and $X'$ is an independent copy. Conditioning on all other bits gives $E[W_f[f=e]]=I(f)$ for either $e$.

**Theorem.** Let $S$ count leaves. Set $\varphi=(1+\sqrt5)/2$, $\beta=1-\log\varphi$.
Consider any read-at-most-two tree assembled by a binary skeleton on read-once blocks of sizes in $[B,LB]$ for arbitrary $B$ and fixed ratio $L$ (local notation). Require that at each binary split (including inside blocks) both size fractions lie in $[\lambda,1-\lambda]$ for fixed $0<\lambda\le1/2$. For skeleton gates orient OR by complementing both children and output to AND. Require oriented child probabilities $x,y\in[1/2,1-\delta]$ and actual output probability $z\in[\delta,1-\delta]$, for fixed $\delta>0$. At each block $A$ require
$$
 \mathrm{Var}(E[A\mid E_A])\le (1-\epsilon)v(EA)
$$
for fixed $\epsilon>0$, where $E_A$ denotes the variables occurring both inside and outside the subtree. Then $I(f)=O_{L,\lambda,\delta,\epsilon}(S^\beta)$. In particular the block condition holds for bounded-size read-once blocks with at least one globally private essential bit and input biases bounded away from zero and one. Some assignment exposes that bit, of probability bounded below, so averaging conditional variances leaves a fixed positive amount. The theorem permits arbitrary interleaving of pairs across all skeleton levels. A block may also have internal repeats if its own moments satisfy (1) with fixed coefficient under every fixing of its external variables.

### A contraction peculiar to two reads

At any subtree write $\sigma_A^2=\mathrm{Var}(E[A\mid E_A])$. At a skeleton AND the children's external sets consist of disjoint groups $U,V$ and their intersection $Z$. All variables of $Z$ disappear from the parent's external set, by read two. Conditional on these groups the child outputs are independent. Write their conditional means as $a(U,Z),b(V,Z)$ and their averages over $Z$ as $a_0,b_0$ with variances $t_A^2,t_B^2$. Set $r_A^2=\sigma_A^2-t_A^2$ and likewise for $B$. The parent's conditional mean is
$a_0b_0+C(U,V)$ with $C=E_Z[(a-a_0)(b-b_0)]$. By Cauchy and independence of $U,V$,
$E C^2\le r_A^2r_B^2=:R^2$. Write $c=EC=z-xy$. Put
$$
 F^2=(x^2+t_A^2)(y^2+t_B^2)-x^2y^2,\quad
 G^2=(x^2+\sigma_A^2)(y^2+\sigma_B^2)-x^2y^2,\quad
 w=G^2/v(xy)\le1.
$$
Thus $\sigma_{AB}\le F+\sqrt{R^2-c^2}$. Moreover
$$
 G^2-F^2\ge 2R\sqrt{F^2+x^2y^2}+R^2
 \ge 2F\sqrt{R^2-c^2}+w|1-2xy|\,|c|+R^2
$$
by AM-GM and Cauchy, using $|1-2xy|\le2xy$. Expanding the square and using $v(z)=v(xy)+(1-2xy)c-c^2$ gives $\sigma_{AB}^2\le w v(z)$. If both child normalized variances are at most $u\le1-\epsilon$, expanding $G^2$ yields
$$
 w\le u-u(1-u)v(x)v(y)/v(xy)\le(1-\epsilon\delta^2)u.
$$
This proves geometric decay in the minimum number of skeleton edges down to a block. We next give all the moment estimates needed to use it.

### Independent inequality

Write $\eta=\varphi/\sqrt5$, $q=1/(1-\beta)$, $a=q\eta$, $b=q(1-\eta)$, $s=a-b$. Here $1/2<\eta<3/4$, $s>b>0$, $s/b=\varphi$. For independent child biases the coefficients
$$
 U=yv(x)^\eta/v(xy)^\eta,\qquad V=xv(y)^\eta/v(xy)^\eta
$$
satisfy $U^q+V^q\le1$ for $0<xy<1$. Equivalently
$y^b(1-x)^a+x^b(1-y)^a\le(1-xy)^a$.
Substitute $u=(1-x)/(1-xy),w=(1-y)/(1-xy)$. It suffices to maximize $H=u^s(1-w)^b+w^s(1-u)^b$ on the square. Its boundary is at most one. Multiplying the two interior critical equations gives odds product $\varphi^2$. Parametrize the odds by $\varphi e^t,\varphi e^{-t}$, $t\ge0$ by symmetry. On this curve the ratios of positive to negative derivative terms in the two partials are reciprocal, so the sign of the derivative along it equals the sign of the log ratio for the first partial,
$$
 (2s-1)t-(s-b)\ln((1+\varphi e^t)/(1+\varphi e^{-t})).
$$
Dividing by $t>0$ gives a strictly increasing function, since the logarithm starts at zero and its derivative $u+w$ decreases with derivative $(u-w)(1-u-w)<0$. Thus no positive $t$ gives a local maximum. At zero $H=2\varphi^{-q}=1$.

### Moment bound and an extension to growing reads

Define $r$ as the maximum over occurrences of the number of ancestors where that variable occurs on both sides. For a size-balanced tree as above of height $H$ (here including blocks), under any product law and **without** probability or block conditions,
$$
 EW^j\le (j!)^D (K S^\beta)^j v(Ef)^\eta,\qquad
 K=C^{r+1}(H+1)^r,\quad j=1,2,\ldots \tag{1}
$$
with constants depending only on $\lambda$. Fixed leaves keep their slots, with zero contribution. Only varying coordinates need be counted for $r$.

First, the moment estimate with common $K$ propagates at independent gates. For size fraction $t$ the pure terms cost $Ut^{j\beta}+V(1-t)^{j\beta}$ by $W_{AB}=BW_A+AW_B$. This is at most one for $j=1$ by Hölder and at most $(t^2+(1-t)^2)^\beta$ for $j\ge2$, leaving fixed slack. The mixed term of orders $i,j-i$ costs at most $\binom ji^{1-D}$ by dropping indicators, independence and $v(x)v(y)\le v(xy)$. Their sum is at most $j^{2-D}$, absorbed for large fixed $D$. Deterministic outputs have zero moments. Literals satisfy the bound for $K=2$ since $EW^j\le2v(p_i)$. Complementation handles OR.

For $r>0$ group variables by depth of the first split from the root separating occurrences, with a separate singleton group. Condition outside one group. At each separating node of this depth both children now have parameter at most $r-1$. Apply induction with the original height bound. Every flip changing the parent changes some child, so by the norm triangle inequality
$$
 \|W_{\rm parent}\|_{4j}\le 2C^r(H+1)^{r-1} S_{\rm parent}^\beta ((4j)!)^{D/(4j)}=:M.
$$
If the rarer parent outcome has probability $p$, the directed identity gives $EW\le2M p^{1-1/(4j)}$. Hölder between first and $4j$-th moments with powers $3j/(4j-1),(j-1)/(4j-1)$ gives $EW^j\le2M^j p^{3/4}$. Since $p\le2v$ and $(4j)!\le4^{4j}(j!)^4$ by multinomial expansion, the parent has the desired form with coefficient at most $8\cdot4^D C^r(H+1)^{r-1}$. These parents are independent for this group. Apply the independent estimate above them, average the conditioning by concavity of $v^\eta$, then sum the at most $H+1$ group norms by triangle inequality. This proves (1) for $C\ge8\cdot4^D$.

In particular $r=O(\log k)$ if each separating split leaves at most a fraction $\le(1-\xi)$ of the current occurrences in either child for fixed $\xi>0$. Thus $k=\Theta(\log S)$ and even $\log k=o(\log S/\log\log S)$ give $S^{\beta+o(1)}$ in this class. For product Fourier coefficients of the bit output this gives squared mass above degree $d$ at most $I/(d+1)$, since the centered normalized bits' products are an orthonormal basis by independence and dimension, and averaging out one bit drops exactly its incident coefficients, of squared norm $E\mathrm{Var}_i f$. Omit deterministic coordinates.

## 5. Closing the pure-power induction

Let $h_A$ denote minimum distance to a block, and $H_A$ maximum distance. Use the stated fixed size ratio. For a skeleton AND the directed identity at one gives
$$
 I(AB)\le yI(A)+xI(B)+\sigma_B\|W_A\|_2+\sigma_A\|W_B\|_2 .
$$
Indeed on output one a changing bit changes at least one child. Condition on all variables of the first child to replace the other by its mean given $Z$, of deviation norm at most its external deviation. Also $|z-xy|\le\sigma_A\sigma_B$. All variances in the normalization at skeleton gates are bounded below (for $xy$ use the child interval), so the ratio $v(xy)^\eta/v(z)^\eta$ differs from one by $O(\sigma_A\sigma_B)$.

In (1) for read two use $K=O(H_A+1)$ in a subtree. Group pairs crossing blocks by skeleton split depth. In each such group the two children of a separating gate individually have only single occurrences after conditioning. Put variables external to their block but occurring just once in the current subtree in a singleton group, and all block-private variables in a separate group. The latter gives independent blocks with the stipulated moments. The former gives a read-once tree. This uses at most $H_A+2$ groups.

Normalize influence by $S_A^\beta v(EA)^\eta$ and call the result $J_A$. By the independent inequality and Hölder the preceding estimates yield at a parent $P$,
$$
 1+J_P\le (1+\max(J_A,J_B))(1+C_1(1+H_P)\theta^{h_P-1}),\quad
 \theta=\sqrt{1-\epsilon\delta^2}<1.
$$
Block values are bounded by (1) at $j=1$ for read-once blocks. With internal repeats use the same two groups (private and singleton) at height zero. A deterministic root needs no normalization. For $R=S_P/B$,
$H_P\le\ln R/(-\ln(1-\lambda))$ and $h_P\ge\ln(R/L)/\ln(1/\lambda)$ by the two size bounds. Thus the error is $O((1+\ln R)R^{-\kappa})$ for some fixed $\kappa>0$. Along any path $R$ decreases by at least a fixed factor per step, hence these errors sum to a constant by geometric summation in dyadic ranges. Using $1+x\le e^x$ proves the theorem.

### Stress tests and limits

This includes examples paying the full antichain loss. Use $2^d$ equal blocks indexed by binary words $w$ of length $d$ a power of two, with one bit per position $j$ identified across $w,w+e_j$. Inside each row take the same balanced read-once tree on its $d$ fair bits. Gate it by an independent rare private bit, then OR with an independent private bit of tunable bias $p$. To maintain size balance replace each private bit by a balanced OR on respectively $d,2d$ private bits, choosing common leaf probabilities to achieve its bias by continuity. The block's conditional mean varies by at most the rare probability $\tau=1/100$. Assemble rows by perfect NAND levels in prefix order; pushing negations to leaves complements odd-depth NAND values (preserving variances/flips, keeping all pushed means in $[.32,.68]$ with $\delta=.32$). By translation all level means coincide, and a common $p$ makes the root mean $1/\varphi$ and all unpushed NAND means in $[.55,.68]$ (exact rationals).

Here are details of tuning. The row mean traverses that interval continuously and strictly increasingly as $p$ varies. Inductively take a closed subinterval where all levels so far stay inside and the current mean runs between opposite endpoints. At each endpoint the next mean differs from one minus its square by at most $\tau^2/(4\cdot .55\cdot .32)$, using the contraction up to the current level, Cauchy and variance at most $1/4$. Thus the new endpoints straddle the interval strictly. Continuity gives a subinterval traversing it without leaving (take the first arrival and last preceding departure). This proves the claim and a uniform block variance gap. At prefix depth $i$ each node separates $2^{d-i-1}$ pairs. Any antichain has at most $2^{d-1}$ pairs by disjoint prefix intervals. Summing group sizes to power $\beta$ thus costs at least $d(2^{d-1})^\beta$, attained on those pairs by levels. Here $S=4d2^d$. The contraction proof bypasses this logarithmic loss.

The exponent is sharp already with independent leaves at bias $p=1/\varphi$ under perfect NAND layers, since $1-p^2=p$ and influence multiplies by $2p=2^\beta$ per layer. For an obstruction at growing read, parity on $k$ fair bits, $k$ a power of two, has a balanced $k^2$-leaf formula reading each bit $k$ times by recursive XOR $(A\land\neg B)\lor(\neg A\land B)$. OR its output with a private bit of probability $2p-1$ to obtain bias $p$ and influence $\ge k(2-2p)/4$. Use independent copies as the $M$ leaves of the NAND example. At $k$ comparable to $\log M$ this yields $\Omega(S^\beta k^{1-2\beta})$. Here $M$ is a power of two. For bounded average read even on fair inputs, OR the parity with AND of $k^2$ fresh bits. Average read is below two and influence is $\Omega(\sqrt S)$. Thus a generic norm or entropy estimate could not imply pure power in these regimes. Even the abstract existence of a constant-error approximant of degree $O(\sqrt S)$ and coefficient sum $2^{O(\sqrt S)}$ cannot suffice, since the same parity on $k=\sqrt S$ bits has exact polynomial $(1-\prod(1-2x_i))/2$ with absolute coefficient sum at most $3^k$. This tests that consequence alone. An upper bound on entropy divided by influence also allows parity, whose uniform sign spectrum is supported at a single set. The general read-two pure power, even for arbitrary fair inputs, and the sharp exponent for unrestricted logarithmic read remain open here.

## 6. Third differences · SPLIT PORT

**PORT for the forest.** Work on an already certified affine $n$-space. Include both fixed-hole tables of each one-hole transfer and every hole-free output, in all $s\ge1$ functions of degree at most three. Freezing these freezes the recomposition by induction. Each third difference $T_i$ is constant in the base point and alternating trilinear in its directions. Indeed a cubic monomial gives the determinant on its three coordinates by expansion and lower degrees disappear. Vanishing on triples of basis vectors is equivalent to degree at most two on every coset, by coefficient extraction. Write $d$ for the dimension of their span and use just a basis of forms.

Maintain disjoint sets of center, reservoir and fresh coordinate indices. After $j$ independent directions $v_a$ with identity center minor, store for coordinate $u$ the column
$$
 (T_i(v_a,v_b,e_u))_{i,\ a<b\le j}.
$$
Reservoir columns span all fresh ones, initially vacuously. Choose any fresh center and add to its unit vector a reservoir combination canceling that column. The old directions have no fresh support and the new one has no old center coordinates. The identity minor persists. Every new triple vanishes and repetitions vanish by alternation. For the next step append the $dj$ rows involving this direction. Move fresh coordinates whose columns escape the reservoir span into it until the invariant holds. Projection onto old rows maps the reservoir and the combined span to the same space, so the rank gap is at most $dj$. Each move closes one unit of gap. This local bound can be attained by placing a distinct unused coordinate after each center pair for each form and adding just those center-center-auxiliary monomials. The resulting rows are unit vectors on distinct auxiliary coordinates.

There is no final refill. Thus $t\ge1$ is affordable already at
$$
 t+d\binom{t-1}2\le n,
$$
in particular at the proposed $t+d\binom t2\le n$. Actual summed gaps through $t-1$ suffice in place of the binomial term. If some cubic summands are confined to disjoint local triples, first allowing two moving coordinates per triple kills those cubic parts. The test then uses the remaining dimension and background span.

On this $t$-space freeze the resulting quadratics through any prescribed point. Translate and subtract values there. Given a common zero $j$-space, restrict to a complement of it in the common polar orthogonal, of dimension at least $t-(s+1)j$. Polars are alternating bilinear by expansion and vanish on the old space. When that dimension exceeds $2s$, the parity proof of §1 gives another common zero which extends by polarization. This proves at least $\max(0,\lfloor(t-s)/(s+1)\rfloor)$ dimensions. The first-step threshold is exact through zero by OR on disjoint pairs when $t=2s$.

**Stronger joint test.** At stage $j$, work directly on a complement of the old span in the kernel of the pair rows. They already vanish on the old span because all old third differences are zero there. Apply §1 to the remaining degree-three and degree-two tests, respectively one per output and one per output and old direction. Thus extension holds whenever
$$
 n>j+d\binom j2+s(3+2j).
$$
Use actual pair rank if smaller. This saves a factor growing with $s$ over sequential freezing when the cubic term dominates. For example take $n=m^4$, $s=d=m$ and $m$ growing. The two budget rules give orders $m^{1/2}$ after sequential freezing and $m^{3/2}$ jointly. Direct mixed-degree counting charging $s$ for the cubic rows agrees at $d=s$ and loses when $d\ll s$.

For $1\le d\le s$ the joint guarantee has optimal worst-case order $\min(\sqrt{n/d},n/s)$ when this tends to infinity. The extension bound proves the lower estimate with a sufficiently small constant. For the upper estimate take $d$ independent random samples of uniform cubic parts, the rest zero, and all $s$ independent uniform lower parts. On any fixed $t$-space through zero, constancy costs at least $d\binom t3+s\binom t2$ independent bits, by extending a basis, since substitution is invertible on degree filtrations and their quotients. There are at most $2^{nt}$ ordered choices. For a sufficiently large constant multiple of that minimum the union bound is below $1/2$. The sampled cubic parts are linearly dependent with probability at most $2^{d-\binom n3}$ by testing nonzero combinations, so exact span can be required. For $d=0$ the quadratic argument alone gives the corresponding order $n/s$. The same cubic count alone caps universal quadratic reduction at order $\sqrt{n/d}$ even with free base.

**Application and STOP.** The multiscale example of §2 is a single cubic of nonzero third difference (test the three local directions), so $s=d=1$ yields order $\sqrt N$ directly even above the old constant. Its explicit linear flat does better. For a general cut at any $C$, sequential freezing suffices if $t/(s+1)\ge N^\eta$ ($\eta>0$), and the joint test needs its displayed inequality at $j=\lceil N^\eta\rceil-1$. These are conditional; a size bound alone gives no such certificate here. For a 4-bit product, the third difference on the first three axes is the fourth bit, and splitting into literal tables can cost $s=N$ leaving no common direction. An auxiliary coordinate can become parity of all but the first two center bits (sharp via $x_1x_2(a+x_3+\cdots+x_t)$), so the lift does not preserve literal counts.

### Finite replay

The probe checks 3,024 deletion trees, 2,401 conditional-mean pairs, an exact directed influence identity, slot counts, the two-level cubic, dense and maximal-gap lifts, and the largest zero spaces of all quadratics and cubics on four bits modulo constants. It enumerates spaces by adjoining every outside vector, evaluates monomials as truth masks and tests containment against each polynomial. The theorems rely on the proofs above.
