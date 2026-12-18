# Seam 27A · One output on every flat and the cost of verifying a second evaluation

Stage 1, for mathematical review. [Deterministic finite checks](probe_seam27a.py). The starting point is [26A](../seam_26a_wide_bypass_mc_propagation_paired_and_global_signed_pcp/SEAM_REPORT.md) at `965b698`. No priority claim.

| Question | Result |
|---|---|
| Can one output improve the structural bound? | **Yes with a suffix hypothesis.** A quotient of the translations of the suffix, followed by a packing argument, gives e.g. $5N/3-o(N)$ with unlimited fan-out, including descriptions admitting no simultaneous fixed-degree collapse. Even a full-rank quadratic coupling can have a positive linear saving. |
| Does every dense low-cost program have a simple scalar restriction? | **No.** For every fixed order and slack, near $N$ products one bit can have exponentially small Gowers norm in the flat dimension on every logarithmic flat. Near $3N/2$ the same holds simultaneously for every nonzero first difference, even on parallel flats. These leading constants are sharp for these tests. |
| Can trusted syntax turn the Williams checks into single counts? | **A sufficient certificate and sharp obstructions.** One shifted readout can require $(2-o(1))s$ products in a semantic model that permits arbitrary affine recombinations of both traces at every step. Even uniform disagreement error $1/6$ in that readout does not save a linear number. A different model using real linear combinations of single-run signs has an exponential obstruction even to additive sandwich certificates. |
| What remains open? | Unrestricted scalar MC above $3N/2$ in P and a general improved Williams verifier. No theorem here excludes arbitrary algorithms using a description, or proves a time lower bound for computing a scalar mean. |

Arithmetic inside a bit circuit is over $\mathbb F_2$, with squarefree polynomials. Count products only, with both operands affine in raw bits and earlier products and with free affine output. The trace is the vector of product bits. Write $D_v f(x)=f(x)+f(x+v)$. We measure correlations, expectations and real linear combinations in ordinary arithmetic. Logs are binary. A flat means a nonempty affine subspace. Codimension in $N$ variables cannot reach $3N/2$. The coefficient $3/2$ below is a **gate budget**. We test dimension $r$, equivalently codimension $N-r$.

## 1. First structural attempt · how much rank is really additive?

Take the explicit polynomial-time bit in [Braulov et al., Theorem 2.1 and §3.1](https://arxiv.org/pdf/2612.22834#page=5), using [Li and Zhong](https://arxiv.org/abs/2404.17013). On every $k$-flat for $k=O(\log N)$ its derivative in each nonzero internal direction is nonconstant. In particular no such derivative can be constant on **any** $k$-flat. If the direction is external, adjoining it preserves derivative constancy by translation invariance, and one can take an internal $k$-section. Nor can the bit be constant there.

Track 61's linear middle inequality in [Track61TwoEnd.lean](../../../RhoFloor/Frontier/Track61TwoEnd.lean) needs an $r_0$-dimensional space of outputs with the degree-$d$ analytic rank guarantee $A$ on **every** nonzero member. The $r_0-1$ credit removes that many final products by taking a nonzero combination. One hard readout gives only $r_0=1$. In the multilinear tensor bias the contribution from a zero first argument already gives bias at least $2^{-N}$ (average the last argument first). Thus $A\le N$, and $d-2+\lceil N/d\rceil\le N-1$ for $2\le d\le N$ by convexity before rounding. Extra trace rank cannot simply be added. For example take $b$ disjoint products and their parity. The polar rank is $2b$, trace rank modulo affine is $b$, and MC is exactly $b$. Pinning one now-affine operand per gate gives an affine flat of codimension at most MC, and a totally isotropic subspace for that polar form has dimension at most $b$.

A useful scalar form of [Track 58's suffix witness](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean) is the following. If on a flat the output uses $h$ further products over arbitrary degree-$D$ wires, it has correlation at least $2^{-h}$ in absolute value with some degree-$D$ phase there. In reverse order use
\[
 (-1)^{ab}=(1+(-1)^a+(-1)^b-(-1)^{a+b})/2 .
\]
The coefficient norm grows by at most two per product. Correlate with the original sign. This does not require a degree bound on the output. Even if some earlier wires are wild, the proof works whenever the surviving linear readouts after expansion are low-degree. On a flat of dimension $r$, Parseval already supplies some affine correlation at least $2^{-r/2}$. An arbitrary $h\ge r/2$ is therefore unhelpful when the witness may use all affine phases. The guarded multiplication in [Track58BoundaryCertsAndTeleportation.lean](../../../RhoFloor/Frontier/Track58BoundaryCertsAndTeleportation.lean) illustrates why counting late products individually is hazardous. Start with $f$ toggled at distinct zeros $p_i$ and multiply in turn by $1+[p_i]+[q_i]$ for disjoint other zeros $q_i$. Each multiplication removes exactly one toggle. This requires the masks to be available. It supplies no free construction of them.

[25A §1](../seam_25a_general_fanout_mc_paired_capp_and_aggregate_pcp/SEAM_REPORT.md) and 26A charge shared trees or controls for a common low-degree flat. The mutation below counts shifts that make **one derivative** cheap, allowing the intervening wires to be arbitrary.

## 2. Second structural attempt · quotients and small sets of exceptional controls

### 2.1 A general cut inequality

Pin the first $t$ products through any two prescribed points. At each step one operand or their sum agrees at the points. Pin that combination, making the product affine by $a^2=a$. The codimension cost is at most $t$. Write the output before pinning as
\[
                      c(x)+S(T(x)),
\]
where $c$ is affine in raw and prefix coordinates, and $T$ lists the contributions of those coordinates to the $2j$ operand slots of the remaining $j=s-t$ products. $S$ is a fixed scalar circuit on $2j$ independent formal bits with the same suffix wiring.

For $D\ge0$, the shifts $u$ with $\deg D_uS\le D$ form a subspace $P_D$, since $D_{u+v}S=D_u S+(D_v S)(\,\cdot+u)$. If $T(x),T(y)$ agree modulo $P_D$, after pinning through $x,y$ the output difference along $x+y$ has degree at most $D$ throughout the flat. A degree-$D$ polynomial on a flat of dimension
\[
 d\ \ge\ L_D=k+\sum_{i=0}^{D-1}(D-i)\binom{k-1}{i}
\]
has a constant $k$-flat. Indeed extend a constant $i'$-flat by a direction in a complement. The new translated-minus-old coefficients of degree $i$ in the old parameters have degree at most $D-i$ in the direction and vanish at zero. Their joint zero indicator has degree less than the complement dimension, hence even weight by monomial summation. This gives a nonzero direction until dimension $k$. Consequently at $t=N-L_D$ the map modulo $P_D$ must be injective. Rank on the formal prefix space can be used in place of the quotient dimension.

More generally, on a set of $M$ anchors attach sets $B_x$ of formal offsets to $T(x)$. Suppose that a common point of $T(x)+B_x,T(y)+B_y$ for distinct anchors implies that after pinning through them, at most $b$ additional equations on a nonempty subflat make the output difference degree $\le D$. For $t+b+L_D\le N$ one must have
\[
                \sum_x |B_x|\ \le\ 2^{2j}.                         \tag{1}
\]
In particular with all anchors and at least $V$ offsets each, $s\ge 3N/2-L_D-b+\tfrac12\log V$ at equality in the cut budget. This charges a *union* of cheap changes without demanding a subspace. For a subset of at least half of the anchors, the loss in the resulting bound is at most half a gate relative to using the same $V$ everywhere. What matters is control of each possible overlap between those anchors.

### 2.2 Arbitrary dense middle, then a bank of products

Take $q$ arbitrary suffix products $Z$ followed by $l$ final products with no uses among those $l$. Include the used ones only in the following calculation, or set the corresponding polar blocks to zero for unused products. The final operand vector is $w+MZ$ for prefix contribution $w$. Their contribution is a quadratic $Q(w+MZ)$ with symmetric polar matrix $J$ consisting of swap blocks. For equal middle input slots and a change $a$ in $w$ the entire scalar derivative modulo affine is
\[
                              (M^T J a)^T Z .                       \tag{2}
\]
All other middle readout terms cancel. In particular, with $R=\operatorname{rank}(M^TJ)$, the necessary inequality at $t=N-L_1$ is
\[
                  N\le 2q+R,\qquad R\le\min(q,2l).
\]
One may project the coefficients in (2) modulo **any** space of combinations of $Z$ known to have degree $\le D$ in the formal middle slots and use $L_{\max(1,D)}$. A terminal representation after cancellations suffices. If $l\ge q$, for example, then $s\ge 5N/3-L_1$. If $R=o(N)$ and $l\ge q$, this becomes $2N-o(N)$. This is a circuit condition at the indicated cut, with no fan-out condition.

For a strict separation from simultaneous collapse take a dense, no-common-low-degree prefix of [26A §2](../seam_26a_wide_bypass_mc_propagation_paired_and_global_signed_pcp/SEAM_REPORT.md), on $N$ inputs, length $N+o(N)$, threshold $k\to\infty$ logarithmic, for the fixed degree in question. Include its excess after $t$ in the middle. Complete to $q=l=\lceil 3N/10\rceil$ each, using arbitrary dense dependencies and a rank-$q$ final coupling. No restriction making all products low degree on a $k$-flat exists, yet the above criterion excludes the target at this size. For a single example against every fixed degree take a slowly increasing degree by diagonalization. The forced-order countermodel of [24A §5.2](../seam_24a_paired_mc_past_1p5n_and_low_corr_pcp/SEAM_REPORT.md) and 26A's version have another defect. In the displayed chain with predecessor in the first slot and last-gate readout, the last raw second slot can be set to zero (or is a zero pad). The readout then vanishes even though a prefix can resist every simultaneous test. On this flat its sign has all Gowers norms one. The random-prefix obstruction alone says nothing universal about a specified readout.

### 2.3 A full-rank mutation

A dense invertible $M$ at $q=2l$ defeats the preceding rank saving. Assume $J$ invertible and that $e$ of the $q$ gates have an operand $b_i$ affine in the prefix and raw bits alone. The other operand is $a_i+\sum_{h<i}m_{ih}Z_h$ with $a_i$ a prefix form. At anchor $x$ use the $e$ independent triangular rows
\[
                         v_i=e_i+b_i(x)m_i .
\]
Lift all sums of up to $p$ of these rows uniquely by $M^TJ$ in the last slots only. On intersection in (1) the middle slots agree, so the two anchors use the same rows. On the pinned flat each $b_i$ is affine and agrees at the pair. Pin at most $2p$ of them through the pair. Now each selected $v_i Z$ equals the affine $b_i(x)a_i$. Equation (2) gives (1) with $b=2p,D=1,V=\sum_{i\le p}\binom ei$. No higher-degree middle gate had to be made affine except in these combinations.

For example impose this bank shape with $e\ge E=\lfloor N/4\rfloor$ at the specified cut $t=N-L_1-2p$, taking $p$ a maximum term index of $\binom Ei16^{-i}$ (one choice is $\lfloor(E+1)/17\rfloor$). Then
\[
 s\ \ge\ 3N/2-L_1+\tfrac E2\log(17/16)-\tfrac12\log(E+1)
 \ >\ 1.51N
\]
eventually, since $(17/16)^{25}>4$. The inequality follows by comparing the maximum with the average of the binomial terms. Even if a prefix of length $N+o(N)$ resists simultaneous collapse, its excess over this cut fits inside the uncontrolled middle positions near $s=1.5N$ ($q$ about $.35N$, excess about $.03N$). Dense invertible mixing and unrestricted subsequent use of every controlled value are allowed. This example also explains why looking only for a kernel of (2) loses information.

## 3. Third structural attempt · small Gowers norms on all logarithmic flats

Here is a countermodel to replacing joint degree by a wide class of scalar tests. It strengthens the exact nonaffineness test in [20A §3](../seam_20a_asymmetric_pcp_and_nonaffine_3n/SEAM_REPORT.md). We use its idea of compressing a bank before coding all directions. We need estimates on **dense subsets** because a single nonzero coefficient cannot bound bias.

**Theorem.** Fix an integer $d\ge2$ and $\epsilon>0$. For sufficiently large constant $C$ put $r=\lceil C\log N\rceil$. There are programs of size at most $(3/2+\epsilon)N$ with a single output $f$ such that on every $r$-flat, for $g=f$ and simultaneously for $g=D_v f$ for every $v\ne0$,
\[
     \|(-1)^g\|_{U^d}^{2^d}
       =\mathbb E_{x,h_1,\ldots,h_d}\prod_{\omega\in\{0,1\}^d}
           (-1)^{g(x+\sum\omega_i h_i)}
       \ \le\ 2^{-\Omega(r)}.                                      \tag{3}
\]
Here the base point and directions are uniform in the flat and its direction space respectively. The translate need not stay inside the flat. For $f$ alone the price is $(1+\epsilon)N$. The first $(1+\eta)N$ products can be dense triangular, for a sufficiently small fixed $\eta>0$. All constants can depend on $d,\epsilon$. Random sampling succeeds with probability tending to one. Finite search is another specification and carries no P claim.

Every fixed degree $<d$ correction preserves this norm. Repeated averaging of a difference and Jensen give $|\mathbb E F|^{2^d}\le \|F\|_{U^d}^{2^d}$ for signs $F$ and nonnegativity (average the last direction first). Thus (3) defeats even arbitrary correlations of size $2^{-o(r)}$ with lower-degree phases and the $o(r)$-product suffix test of §1. This includes arbitrary lookups on $o(r)$ low-degree bits by character expansion and Cauchy–Schwarz. In degree two the normalized additive second derivative average for a quadratic is $2^{-\operatorname{rank}(\mathrm{polar})}$ by orthogonality. For higher-degree words (3) is a Gowers assertion, without assuming a multilinear top tensor of that order. It also holds with an adjusted exponent on larger flats, by sampling an $r$-subflat and a cube in it. Conditioned on independent directions this is uniform among such cubes in the larger flat by affine symmetry, and dependence costs at most $2^{d-r}$ in either experiment.

Conversely at $\le N-r$ gates pin to an affine flat. For $s<N-r+N/2$ pin through a collision of $T$ at $t=N-r$ if $s\ge t$, and otherwise pin all gates. Some derivative is constant on an $r$-flat. This proves the sharp leading prices, with the quantifiers “each fixed order and slack, then a sufficiently large logarithmic threshold.” One may diagonalize to slack $o(1)$ and order tending to infinity with a slowly increasing multiplier of $\log N$. There is no claim of all orders at a common fixed multiplier, optimal random-function exponents, or a barrier to every possible rank invariant.

### 3.1 Conventions and the first bank

Let $H(x)$ list one, raw bits and available wires. Evaluate on points as **columns**. Say a distribution of columns escapes at $(B,a)$ if every linear subspace of dimension at most $B$ has mass at most $2^{-a}$. Equivalently every subset of probability greater than $2^{-a}$ spans more than $B$ dimensions. We will reach $B=\Omega(N)$ and $a=\Omega(r)$. Floors in the proof of existence can always be taken on lower rank thresholds.

Start with $m=\lceil(1+\eta)N\rceil$ products, each of two independent uniform affine masks of all available coordinates. Fix a parametrized flat. For a set $S$ of more than $2^{(1-\delta)r}$ parameter points the kernel of all degree-at-most-two evaluations on $S$ has dimension $O(\delta r^2)$, for fixed small $\delta$ and large $r$. Here is a proof. Order monomials by degree and then lexicographically. The leading sets of all vanishing functions form an up-set, since multiplying by a variable outside the leading set gives the enlarged leading set. Their complement has size $|S|$ by elimination and the surjectivity of evaluation. A matching of $u$ forbidden leading pairs leaves at most $2^r(3/4)^u$ allowed sets, hence $u\le\delta r/\log(4/3)$. The endpoints of a maximal matching cover all forbidden pairs. Add at most $r+1$ lower pivots. We may select at most $1+r+\binom r2$ points preserving exactly this quadratic evaluation rank.

Choose small $\theta>0$ with $(1-\theta)(1+\eta)>1$, then $\delta$ small enough that the kernel bound is $<\theta^2 r^2/16$. On any such selected list, let $W$ be the current wire span of dimension $\le B_0=\lfloor\theta^2r^2/16\rfloor$. Take $t=\lceil\theta r\rceil$. The raw slopes $a$ with $\dim\{b:ab\in W\}\ge t$ span dimension less than $t$, where $b$ ranges over raw parameter slopes and membership means evaluation on the selected list. Otherwise take $t$ independent such $a$ and for each a $t$-space of corresponding $b$. Before evaluation their products span at least $t^2-t-\binom t2$ in degree two. Use the independent $a$ as the first basis vectors, losing at most the square in each row and one overlap per preceding row. This exceeds the sum of the evaluation kernel bound and $B_0$. Thus for independent uniform raw slopes the probability of landing in $W$ is at most $2^{1+t-r}$.

**Dense extension.** For independent uniform masks in $W$ put $\mu(A,B)=AB\bmod W$. For any linear subspace $L\subset W$,
\[
 \Pr_{A,B\in W}[\mu(A,B)=0]\ \le\
 \Pr_{A\in L,B\in W}[\mu(A,B)=0]\ \le\
 \Pr_{A,B\in L}[\mu(A,B)=0].
\]
For each fixed other argument the kernel fraction can only increase on restriction, by rank. Take $L$ to be the raw parameter slopes. This proves the sharp estimate without offsets or conditioning on a coset.

If rank never exceeds $B_0$, at least $m-B_0$ failures occur. Union over the $2^m$ location sets, at most $2^{(r+1)N}$ flats with bases, and at most $2^{O(r^3)}$ selected lists. The log bound is
\[
               (r+1)N+O(r^3)+m+(1+t-r)(m-B_0)<-\Omega(Nr).
\]
Therefore uniform points on every flat escape at $(B_0,\delta r)$. The argument concerns uniform triangular sampling without prescribed predecessor coefficients. Conditioning the two predecessor bits to be one at each step costs at most $2^{2m}$ overall and is harmless. Requiring density in the sense of a positive fraction of all allowed edges also holds with high probability by independence.

### 3.2 Doubling escape rank without doubling circuit size

The following return estimate will be used twice. Let $m_0=\lfloor B/4\rfloor$. For $m_0$ independent columns $Y_i$ escaping at $(B,a)$ and a fixed symmetric matrix $P$, the probability that
\[
                    P+\sum_i Y_iY_i^T
\]
has rank $<m_0/2$ is at most $2^{m_0-a m_0/4}$. If $\operatorname{rank}P>2m_0$ this is impossible. Otherwise each new column outside the span of the columns of $P$ and the previous samples increases the rank by one when its transpose is also outside the row space. We use **symmetric** $P$ throughout, so this follows by a basis change. Other steps lose at most one. The tested space has dimension $\le3m_0$, so at least $m_0/4$ exceptional draws are required. Union over positions proves the estimate.

Suppose all flats escape at $(B,a)$, $B_0\le B\ll N$. For each subset of mass $>2^{-a+256}$ take $T=8B$ independent samples from it. The conditional columns escape at $(B,256)$. For any selection of at least $m_0$ indices, hold all except $m_0$ fixed and apply the return estimate. Since $2^{8B+m_0-64m_0}<1$, some sample list has
\[
             \operatorname{rank}\sum_{i\in I} H_iH_i^T\ge m_0/2
                         \quad(|I|\ge m_0).
\]
Repetition was allowed. A uniform product of masks on the **old** list has character expectation $2^{-\operatorname{rank}\sum_{i\in I}H_iH_i^T}$ on this index set, by bilinear orthogonality. Its probability of lying in any given subspace of the $T$ evaluation coordinates of dimension $\le 2B$ is at most
\[
           2^{-6B}\sum_{i<m_0}\binom{8B}i+2^{-m_0/2}\le2^{-B/10}
\]
for large $B$, by expanding the subspace indicator. For instance the sum is at most $2^{m_0}(3\cdot 8B/m_0)^{m_0}$.

Append $M=\lceil 8B+100Nr/B\rceil$ such independent products. A deficient list has at least $M-2B$ failures. Union over all flats and **sample lists**, with exponent
\[
                 (r+1)N+8Br+M-(M-2B)B/10 .
\]
This is $-\Omega(Nr)$ for $B\le cN$ with $c$ sufficiently small. We obtain $(2B,a-256)$ on every flat. Stop when $B$ first exceeds a sufficiently small fixed $cN$. Summing the geometric budgets costs $O(cN+Nr/B_0+\log N)$, as small a fixed fraction of $N$ as desired. At most $1+\log N$ losses of 256 occur. Take $C$ sufficiently large so $a\ge\delta r/2$. This step is why the theorem reaches logarithmic dimensions.

### 3.3 Coding all shifts

Omit this stage for the scalar-only price. Compress the bank to $h=\lfloor\eta N\rfloor$ independent random linear combinations, adjoining raw bits and one to form $E$. Escape persists at $(B',a)$ for sufficiently small $B'=\lfloor c'N\rfloor$. Indeed each dense subset contains $2B'$ independent old columns. The random rows on these are uniform bits, and rank $\le B'$ costs at most $2^{2B'^2-h B'}$ by listing a containing space. Union over flats and lists costs $2^{O(Nr)}$. We always choose $c'$ after the preceding constants.

Take $b=\lceil(1/2+2\eta)N\rceil$ new products of independent masks on $E$. With high probability every nonzero difference of formal raw and compressed data changes at least $\rho N$ operand pairs, for a small fixed $\rho>0$. The failure bound is
\[
                2^{N+h-2b}\sum_{i\le\rho N}\binom bi3^i=o(1).
\]
Let $H$ now include $E$ and these products. For every shift $v\ne0$ the columns $H(x)+H(x+v)$ on each flat escape at $(c''N,a)$ for some $c''>0$.

To prove this choose $T=\lfloor B'/2\rfloor$ points with $E(x_i)$ independent in any putative dense bad subset. If the difference columns have rank $\le u=\lfloor c''N\rfloor$, so do the matrix of $E$ differences and every partial list of new differences. The distance event forces $\Omega(N)$ product rows active at $\ge \lambda T$ indices, for some fixed $\lambda>0$ by averaging. In one such row orient so the first operand changes at $\ge\lambda T/2$ indices. Expose that operand and all differences of the other operand. Its remaining side-zero evaluation vector is uniform on a coset of dimension at least $T-u$. In the difference of the product the varying part is multiplied by the first difference. Landing in any given span of dimension $\le u$ therefore costs probability at most $2^{2u-\lambda T/2}$, with a factor two for orientation. This bounds the **joint** event of activity and failure given the past. We never conditioned product sampling on code distance. Taking $c''$ sufficiently small forces $\Omega(N)$ such failures, for probability $2^{-\Omega(N^2)}$ even after union over locations. There are only $2^{O(Nr)}$ geometries and point lists. Include the distance failure separately.

### 3.4 From pairs to all cube patterns

In a scalar experiment take the $2^d$ points of a random affine cube. In a derivative experiment take these and their $v$-translates. Write $P$ for the number of positions, a constant. For every nonempty subset of at most two positions the sum of its $H$ columns escapes at $(B,a)$, with a common $B=\Omega(N)$ after decreasing constants. For corresponding translated positions this is §3.3. Distinct cube indices give independent uniform points on their respective flats. Condition on one, and enlarge the tested space by one to handle its translation. Degenerate random cubes require no exclusion.

Assume this for subsets of size at most $L\ge2$. For a pattern of size $L+1$ and a subset of cube samples of mass $>2^{-a/2}$ choose $T=\lfloor B/(2P)\rfloor$ cubes greedily. At each step insist that every $\le L$ nonempty partial sum in the new pattern lie outside the span of all previously chosen columns. Failure costs at most $2^P2^{-a}$ in the original distribution. Thus any $w$ chosen cubes supply columns of rank at least $Lw$. For the matrix $X$ of these $(L+1)w$ columns this gives
\[
                   \operatorname{rank} XX^T\ge (L-1)w
\]
by the kernel dimension inequality. Append $T$ independent random products on the old bank. Their pattern sums on this list have every character of weight $w$ bounded by $2^{-w}$. Therefore each row hits any span of dimension $\le T/10$ with probability at most $2^{T/10}(3/4)^T$ by character expansion. Rank $\le T/10$ costs $2^{-\Omega(T^2)}$, beating all $2^{O(Nr)}$ lists and geometries. This proves the next step at $(\lfloor T/10\rfloor,a/2)$. Retain old columns too. Finitely many stages, for both experiments if needed, cost an arbitrarily small fraction by shrinking the initial constant in $B$. Now every nonempty pattern escapes with $B=\Omega(N),a=\Omega(r)$.

### 3.5 A scalar readout by the moment method

Take the XOR of $m=\lfloor\eta N\rfloor$ independent products of three independent masks of the final $H$, at cost $2m$. Choose $\eta$ and the smaller budgets in §§3.2–3.4 to fit the claimed slack. Fix one geometry and write $G$ for the cube average in (3). For $T$ independent cube samples, let $H_{ij}$ denote position $j$ in sample $i$. Conditional on these samples the expected product of the $T$ cube signs is $\beta^m$, where
\[
 W(u)=\sum_{i,j}(u\cdot H_{ij}) H_{ij}H_{ij}^T,\qquad
                  \beta=\mathbb E_u 2^{-\operatorname{rank}W(u)} .
\]
Average the two other masks first. Thus $\mathbb E G^T=\mathbb E_{\rm samples}\beta^m$.

We give details of the large-bias case. Choose $K$ so large that $mKr>10Nr$ eventually. If $\beta>2^{-Kr}$ a fraction $\ge 2^{-Kr-1}$ of $u$ have $\operatorname{rank} W(u)\le Kr+1$. Call these masks good. Put $m_0=\lfloor B/4\rfloor$. Fix a constant $\ell$ so large that
\[
                       \ell a m_0/4>12Nr .
\]
Constants $a/r,B/N$ here have uniform positive lower bounds. Take $\zeta=(2^{-P-1})^\ell$, $\xi=\zeta\,2^{-2P-6}$. Set $T=\lceil K_1 N\rceil$ with $K_1$ sufficiently large for the following two requirements.

* Except with probability $\le2^{-9Nr}$, no subspace of dimension $\le B$ captures $\xi T$ or more sample sums of any fixed nonempty corner pattern, simultaneously for all patterns. Indeed such a subset is spanned by at most $B$ sample sums. Union over generators and further positions gives $2^{P+2T-a(\xi T-B)}$. Increase $K_1$ so this works and $\zeta T\ge m_0$.
* On such a sample, for any cell of $\ge\zeta T$ samples and any nonempty pattern, all but $2^{-\Omega(N)}$ of masks have absolute empirical sign bias at most $\tau=2^{-P-1}$ on the pattern sums in the cell. To see this, draw $B$ indices from the cell successively, excluding sums in the previous span. At most $\xi/\zeta$ of the cell is removed each time. For a fixed biased mask, orient the sign so the conditional mean always exceeds $\tau/2$. With probability at least $1/2$ the average exceeds $\tau/4$ for large $B$ (subtract conditional means and use variance $\le B$ for their martingale differences). For a uniform mask conditioned on these indices the **unoriented** signs are independent fair signs by linear independence. The probability of either tail is exponentially small by the elementary exponential moment bound $(\cosh z)^B\le \exp(Bz^2/2)$. This proves the assertion for **each** cell with a uniform exceptional fraction bound. No union over arbitrary cells is taken.

Choose good masks $u_1,\ldots,u_\ell$ in order. At a step use the cells defined by all previous mask values on the $P$ positions. Only constantly many cells and patterns are involved. The exceptional fraction is smaller than the good fraction. By inversion, every $P$-bit pattern takes at least fraction $2^{-P-1}$ of each cell for a suitable good mask. Inductively all final cells have size $\ge\zeta T$.

In particular for each $h\le\ell$ choose $m_0$ sample indices where the whole $\ell$ by $P$ mask table has only a one at $(h,1)$. The groups are disjoint. Union over masks and index choices costs $2^{O(N)}$. For each fixed choice expose **only** samples outside the groups. On the required event the matrix for each mask equals its fixed outside sum plus the sum of $H_{i1}H_{i1}^T$ in its own group. Drop the mask-value conditions after making this implication. The latter sums are now tested on independent unconditioned groups. Since $Kr+1<m_0/2$, the return estimate gives probability at most
\[
                    2^{\ell(m_0-a m_0/4)} .
\]
This is the gain over testing just one matrix. Conditioning the remaining draws to have prescribed mask values without paying for it would be invalid.

Together $\mathbb E G^T\le 2^{-8Nr}$ eventually. Markov at $G=2^{-Nr/T}$ and a union over at most $2^{(r+2)N+1}$ geometries proves (3). The prefix can also be required to have 26A's simultaneous obstruction at each fixed degree on these flats, since its length has fixed positive slack and the failure estimate there then tends to zero. No minimality of these descriptions is needed. For explicit budget order, one can first take $0<\eta<\min(1/20,\epsilon/10)$, then choose the total doubling and pattern costs below $\eta N$ each, then choose $C$. The derivative sampler spends at most $(3/2+7\eta)N+O(1)$ products. The scalar sampler omits the coded layer. The extra linear combinations cost no products.

## 4. First verifier attempt · certify the second run from the first

### 4.1 Transfer contract

Use [26A §§3.1, 3.3](../seam_26a_wide_bypass_mc_propagation_paired_and_global_signed_pcp/SEAM_REPORT.md) for the single-output counter of exponent $\gamma=23210/28371$, the unary hierarchy and projected proof compilation. At length $m$ use a unary language in nondeterministic time $2^m$ outside time $2^{m-\lceil\log m\rceil}$ on the same model, adjusting small lengths. The smaller clock at $m+1$ is $o(2^m)$. The projected proof has $m+O(\log m)$ seed and proof-index bits, a polynomial-size 3-CNF decoder, perfect completeness and soundness at most $1/2$ for large $m$. The external inputs are [Williams, Theorems 2.1–2.2](https://people.csail.mit.edu/rrw/improved-algs-lbs2.pdf#page=8) and [Ben-Sasson and Viola, Theorem 1.1](https://eccc.weizmann.ac.il/report/2014/017/download/#page=3). Fix recognizable increasing padded lengths for the following interface. The same circuit on $N=m+O(\log m)$ bits supplies every address. Polynomially many signed means of bits and of XORs on common affine images differing by a constant give a score zero on a canonical honest proof and at least $1/2$ on every guess at NO lengths. In brief, route each projected occurrence through tagged single-coordinate overwrites, pinning at most two seed bits per transition to obtain translates, and charge a mismatch. For clause falsities $u,v,w$ and auxiliary $z$ use
\[
                 uv-2uz-2vz+3z+zw\ge uvw ,
\]
with equality at $z=uv$, then $2ab=a+b-(a\oplus b)$. Honest suffix routing uses the remaining overwrites. Any broken path pays at least one on that seed. A seed rejected by the final proof therefore pays at least one. The lex-first perfect proof with honest tags is in $\mathsf E^{\mathsf{NP}}$ by explicit expansion and NP prefix queries, using zero at other lengths. Expanding all seeds, seeking the first proof one bit at a time and filling the tags use $2^{O(m)}$ deterministic time with the oracle, including writing the queries. The fast nondeterministic simulator itself has no NP oracle.

If the absolute coefficient sum is $B$, bit error at most $1/(8(1+B))$ per term suffices at threshold $1/4$. Constant $1/6$ suffices for a **single** suitable gap statistic. It is unsafe as an independent error budget on each signed term. The distinction about trusted syntax in [25A §6.3](../seam_25a_general_fanout_mc_paired_capp_and_aggregate_pcp/SEAM_REPORT.md) is essential. Assigning independent words to cosets with matching statistics need not give the slices of any one short program. The tests below may fail detectably and cause rejection. A transfer needs coverage of at least one accepting description on every sufficiently large YES length under the proposed containment assumption. A hard presentation of an easy word cannot refute that existential statement.

### 4.2 Trusted local certificates

Let $C_0,C_1$ be the two affine substitutions. A certificate may use a common reference program $P$ of $s+h$ gates, e.g. copy zero plus $h$ auxiliary products. A dictionary atom is the sign of an affine readout of its entire trace and input. Guess **real linear combinations** of atoms with polynomial-bit rational coefficients for all the signs of a proposed run of copy one. Resolve each affine operand into binary XORs with constants, certifying partial sums too. Require the following identities on every seed, with $a,b$ denoting signs.
\[
 \mathrm{XOR}(a,b)=ab,\qquad
 \mathrm{AND}(a,b)=(1+a+b-ab)/2 .
\]
Fix raw signs and constants directly. Verify each identity by counting the mean square of its residual. Multiply atoms by XORing masks for free. Zero is equivalent to pointwise equality, even for proposed non-sign values, and induction from the inputs proves that every claimed sign is correct. Now multiply the last sign by the actual copy-zero sign and count. Equivalently, certify an entire requested scalar subcomputation from any chosen reference with actual inputs. Repeated use of a count can be cached.

This uses syntax at every gate. With polynomially many atoms per wire the cost is $O^*(2^{\gamma(s+h)})$ on polynomial certificates. In general charge the actual list generation, bit costs and number $L$ of expanded single counts, up to fourth order in the per-wire list length for direct expansion. One can instead use a common evaluation of a gate equation in the squarefree ring modulo the known product equations when a short algebraic derivation is available. Exact arithmetic is essential to the mean-square test. Omitting even the output-link identity permits cheating by claiming zero mismatch on $C(x,t)=t$. For a sum-check example, a claimed sum one of the zero function on one bit can be supported by the linear first message $p(X)=X$, since $p(0)+p(1)=1$. A guessed challenge zero passes the final comparison. This is why one successful challenge is insufficient even with a completely known integrand. A tag-ignoring syntax is sound for true copies but cannot express this two-slice function. A claim that an encoded word is linear in tags must also be checked. The four values $0,0,0,1$ on two tag bits agree with the zero linear function on zero and the basis.

For an ordinary low-shared-rank query, conditioning costs $2^{h_*}$ single counts up to polynomial factors. Write $s\le cN$. For the two different methods the sufficient inequalities, with fixed slack and polynomial overhead, are
\[
       \gamma c+h_*/m<1,\qquad
       \gamma(c+h/m)+(\log L)/m<1 .                               \tag{4}
\]
For $c=21/20$ the respective headrooms are $1-21\gamma/20$ and $1/\gamma-21/20$ (the latter at polynomial $L$). In particular $0.17m$ is within the extra **gate** budget there but exceeds the shared-label budget. At $c=101/100$ either budget allows $0.17m$. With sublinear extra cost every fixed $c<1/\gamma$ works. Guess a single program and all certified descriptions, reject on any failed check, and run the score within the cap. Coverage would put the hierarchy language in nondeterministic time $2^{(1-\Omega(1))m}$ after finite exceptions, a contradiction. None of the numeric implications supplies coverage. At $c=3$ the single-counter bill itself is too large.

### 4.3 Linear fingerprints, including one-query summaries

For fixed wiring, vary two affine readout masks $u,v$ independently on a common $n$-bit seed. For two separately supplied affine readouts, even with zero gates the matrix of sign correlations for raw parities is $[u=v]$. One can realize a fixed pair of masks in a single program with one product $u\cdot x+t((u+v)\cdot x)$. Any exact reconstruction on the whole mask family as a sum of $K$ products of separate functions of the masks has $K\ge 2^n$ by real rank, attained by the point basis. The separate functions can inspect all fixed wiring. This rules out a reusable short **separated linear** Freivalds list. Joint processing can just compare the masks. Even in the separated model constant-error approximation on this matrix is cheap by averaging characters of $u+v$ over $O(n/\tau^2)$ common sample points, by the fair-sign bound and union over differences. This is an existence argument. Similarly guessing a favorable challenge is unsound. A nonzero linear discrepancy vanishes on half the challenges. A deterministic test covering a proof tree must verify consistency across challenges and charge the whole tree.

A more severe issue with scalar projections is completeness on every purported gate table. A polynomial-time projected extension can force all pairwise products of seed bits as separate tagged answers. Copy each seed bit by querying a two-entry pinned table, then enforce the AND truth tables by clauses, at every seed. A common program answering all tags as **simultaneous affine readouts on that seed** requires $\binom n2$ products by rank modulo affine. The scalar tagged function on a pair of binary indices uses just two binary multiplexer trees and a product, $\le 2n-1$ at powers of two. This defeats the inference from small scalar-address complexity to simultaneous extraction even for a polynomial-time unique checked subtable, allowing arbitrary changes of basis in the outputs. It does not force a verifier to retain redundant tags. We next reduce the demand to a single scalar on a specified pair.

## 5. Second verifier attempt · a single shifted readout with near-double cost

### 5.1 What can be certified by affine rewiring?

Let $W$ be the binary span of the affines and the two product traces on the common seed. For a product with side-zero operands $A,B$ and shifts $a,b$ the shifted product equals $AB+aB+bA+ab$. The extra term can be nonlinear even though the first shifts at raw gates are constants. A proposed program for the XOR can perform arbitrary products of available affine combinations, but the value of each new product must lie in $W$. It need not be an old wire, need not have the same fan-in and may use identities true **only** on real inputs. The two original traces are available for specifying the space, never as free computed wires. This includes reordering, recomputing, using differences as wires and removing all unneeded intermediate values. This covers the difference recurrence when its intermediate outputs stay in the joint span. An implementation using separately computed cross products outside that span can evade this condition.

A useful positive algorithm is to maintain available affine expressions, replacing each next shifted product by an available combination whenever a certified relation permits, else spending a gate. For instance treat raw and original product symbols as formal, reduce squares, and test membership of the proposed identity in the span of the graph equations by coefficient elimination. Require shifted operands already represented in the available coordinates. This test suffices and is sound by evaluation. For exact semantic identities one can instead check proposed shifted gate equations on the **compiled** program using the sign-square test of §4 if all claimed wires have available representations. With shared prefix of length $p$ on which every shifted product is in the available span, the clear upper bill is $2s-p$. In contrast, a lower bound solely on the dimension of $W$ would constrain a two-trace simulation but say nothing about the single readout.

### 5.2 A paired trace space forcing all its directions

Take $m_0$ indices per copy, $M=2m_0$ indices altogether. We construct a selector program using only $o(m_0)$ products besides $3m_0$ principal ones. On the two slices these principal values together are
\[
      L_i=X_iY_i,\qquad R_i=Z_i W_i,\qquad G_i=L_i R_i
                         \quad (1\le i\le M).
\]
Here $X_i,Y_i,Z_i,W_i$ are homogeneous linear forms in four disjoint variable groups. The common input includes a toggle, and the two calls just fix it to opposite values. Each group initially needs only $O(\sqrt M\,\mathrm{polylog}\,M)$ variables. We specify the following simultaneous projections by taking the sum of the specified forms on independent blocks, so all other blocks can be set to zero.

1. Label $i$ by a distinct pair $(a_i,b_i)$ in a square of side $\lceil\sqrt M\rceil$. The standard projection reads $X_i=x_{a_i}$ and $Y_i=y_{b_i}$, and likewise $Z_i=z_{a_i}, W_i=w_{b_i}$. Thus $L_iR_j$ are distinct monomials in this projection.
2. For each subset of at most three positions in the binary index, let $h_i$ be the bits there. In a separate block use $X_i=x_{h_i,a_i}$ and $Y_i=y_{h_i,b_i}$, and provide the same option on the other side. In particular $\{L_iL_j:i<j\}$ are independent modulo degree three. To detect a particular pair choose a bit separating it. The two different colors match each $x$ to its own $y$ uniquely, giving a private quartic coefficient. The same holds for $R$. Any four indices are pairwise separated by some such $h$, by successively splitting nonsingleton classes.
3. Supply extra independent blocks in $Z,W$ with coefficients given by the evaluations at $i$ of all squarefree monomials of degree at most 15 in the binary index. Any 16 distinct such rows are independent. On any list of size $\le16$, isolate one row by multiplying at most 15 literals, one distinguishing it from each other row.

Use a multiplexer for each **block input variable** to select the two copies' forms. More explicitly use the above construction separately on $m_0$ labels in two disjoint raw banks and select corresponding coordinates by $A+t(A+B)$ before applying the masks. For the combined $M$ labels, projections 1 and 2 can be taken with the bank bit as an extra color, since the raw banks are disjoint. If no distinction by bank is desired one may identify coordinates across banks by linear substitution. The within-bank projection argument for the four indices uses at most three further positions. The independence in item 3 holds across banks as well. The multiplexer traces are affine after either specialization. To give the program $n$ live variables, with $3m_0/n\to c$ for any chosen $c\ge1$, add extra distinct raw variables to individual operand slots **after** selection, one per slot as needed, using the same variable on both copies. There are $4m_0$ slots. These extra masks do not affect the projections obtained by setting them to zero, or the independence of the reserved coordinates. They can ensure raw operand rank $n-o(n)$. Read out the XOR of the selected $G$'s. The desired difference is $\sum_i G_i$.

**Claim.** Every program of §5.1 for this difference needs at least $3M$ products. Even uniform bit-error $\le1/6$ in the difference as a function requires at least $3(M-3)$. Thus the leading coefficient two relative to $s=3m_0+o(m_0)$ is sharp in this model.

Consider a new product $AB$ in $W$ and write its two operand coefficient rows on the $L_i$ as $a_L,b_L$ and similarly $a_R,b_R$. Set the right variables and extra variables to zero. In degree four the product must vanish here. By item 2 all $2$ by $2$ minors of the left rows vanish. Thus they have joint rank at most one. The right rows have the same property. In the standard projection inspect coefficients of the monomials $L_iR_j$ for $i\ne j$. A factor containing $G_k$ cannot contribute, because its monomial is not contained in the off-diagonal monomial. The only contributions are
\[
                            a_L b_R^T+b_L a_R^T                      \tag{5}
\]
using column notation. This diagonal matrix has rank at most one by the two rank tests. On a diagonal where neither operand yet has a $G_i$ component, the formula is also exact. No raw affine factor can supply a missing quadratic block.

Thus at the first occurrence of any new quartic index $i$ exactly one new quartic index can occur. Moreover the two operands project to independent combinations of **just** $L_i,R_i$ in the quadratic coordinates, since both one-dimensional images of (5) must be the indicated coordinate lines. All coordinates are unique by item 1, degree and the disjoint variable groups.
There is a further issue with the pivot count. A product carrying a new $G_i$ might try to introduce $L_j$ or $R_j$ at the same time for $j\ne i$. In a colored projection separating $i,j$ set the right and extra variables to zero. The two operand restrictions are $\alpha x_i y_i+a,\beta x_i y_i+b$, where the subscripts denote the individual projected variables, $a,b$ are affine and $(\alpha,\beta)\ne(0,0)$. On this projection the output has no cubic part. The coefficients of $x_i y_i x_j$ and $x_i y_i y_j$ show that $\alpha b+\beta a$ has zero slopes in both variables of $j$. The $x_j y_j$ coefficient of the product is the determinant of the two restricted slope rows there, hence zero. Only $L_j$ could supply that monomial in the dictionary. Exchange sides for $R_j$. Thus the product introducing $G_i$ has no quadratic coordinates outside its own pair.

For $p$ first occurrences the available space modulo affine has dimension at least $3p$. Indeed before each first occurrence the two operand combinations are available with only earlier quartics attached. In chronological order they give two new independent directions, followed by a product with a new quartic pivot. Equivalently these $3p$ vectors are independent by eliminating the last new quartic and then its two quadratic coordinates, backwards. Each product contributes at most one dimension. This proves the exact bound, achieved by direct computation. It also bounds the cost of a program with terminal quadratic corrections in the displayed span.

For the approximate claim suppose the error bit in $W$ has at least four $G$ coefficients. Choose their separating colors in the left blocks, retaining just their four $X$ and four $Y$ variables as free. Condition on all other left and extra variables. The error is bilinear plus affine in these eight bits. In its $4$ by $4$ matrix each of the four diagonal positions contains its own $R_i$ plus a fixed bit. Any other populated cell has a distinct index because row and column together specify the label within a bank. Condition on the right variables outside the reserved blocks of item 3. At most 16 $R_i$ values occur and are independent Bernoulli $1/4$, including after the conditioning (independent uniform affine inputs to each product). Hence even given all off-diagonal cells, each diagonal bit has maximum atom $3/4$ independently. The absolute mean over the eight free bits is at most $2^{-\mathrm{rank}}$ by averaging over one side. Its expectation is at most
\[
                   \mathbb E_{u\in\mathbb F_2^4}(3/4)^{|u|}
                     =(7/8)^4<2/3 ,
\]
by bounding the probability the matrix kills $u$. This contradicts error at most $1/6$. Thus at least $M-3$ quartic indices are needed. Local approximate identities between proposed trace forms also have a simple guard here. A nonzero degree-$e$ error has weight at least $2^{-e}$ by fixing all variables outside a highest monomial and summing parity in it. The gate residuals have degree at most eight, so strict error below $1/256$ for each such identity forces exactness.

**Falsification.** The example uses quartics. The mean alone can be much easier, and a change to intermediate functions outside $W$ invalidates the proof. In particular every expanded quartic sign is a polynomial-size real linear combination of raw characters if one expands a **single product of four affine forms**. A real sparse gate certificate need not compute the binary wire by affine substitutions. Conversely a long XOR of quartics can have high Fourier cost. This motivates a separate test of the real relaxation.

## 6. Third verifier attempt · real certificates even for additive error

### 6.1 A two-sided obstruction with full access to each individual trace

Take four independent $b$-bit blocks $(x,y),(z,w)$, a toggle $t$ and a common bit $r_0$. Select $(X,Y)$ from the two pairs by $2b$ products. On the chosen pair compute
\[
          P(X,Y)= X\cdot Y + H(Y),\qquad
          C=r_0 P(X,Y).
\]
For instance take $H$ an AND chain on $Y$ of cost $b-1$, giving $s=4b$ including the final gate. Alternatively use any additional program on $Y$ with affine output added here, including at $s\sim cN$ for $c\ge1$. The specialized mux wires are affine even though they see both halves. Modulo affine, all other trace functions on one slice depend only on that slice's own pair and $r_0$. On $r_0=1$ write $U,V$ for the two signs. Each has flat normalized Walsh magnitude $2^{-b}$ on $2b$ bits by summing $X$ first. The disagreement sign is $F=UV$ there and one on $r_0=0$. The actual disagreement mean is $(1-2^{-2b})/4$.

Allow **two** independent reference programs, one starting with each entire original trace. Extend each with $h$ arbitrary products of raw and available quantities, with unlimited free affine operations. A proposed sandwich for the disagreement bit uses real linear combinations of signs from **either** extended trace, at most $K$ different atoms in total, including constants as needed. Coefficients, masks and products can depend on the whole description and the desired comparison. Ask for pointwise lower and upper bounds with mean width $\le1/3$, sufficient for additive $1/6$ by taking the midpoint. Then for $h<b$
\[
                         K\ \ge\ 2^{b-h}/3 .                       \tag{6}
\]
For exact pointwise recovery the stronger $K\ge 4^{b-h}$ holds. This tests a syntax-aware method allowing arbitrarily large coefficients, adaptive selection of the final lists, and nonlinear programs for observations. The restriction is the form of the **certificate** after all choices have been made.

Fix $r_0=1$. On side zero every affine readout sign before extension is an arbitrary visible function of $(x,y)$ times a single character of the hidden $(z,w)$. Each extended operand has a raw hidden mask after expressing the original wires this way in bit form, plus previous extended products. Thus the $2h$ operand masks span a subspace $D_0$ of dimension at most $2h$. Inductively every extended product depends on hidden bits only through these masks. Each atom is supported on one coset of $D_0$ in its hidden frequencies. This also follows by resolving the $h$ products backwards by the sign identity. The corresponding $D_1$ on the other side can be unrelated. Let $S_0,S_1$ be the respective unions of cosets. The total spectrum lies in the union of the horizontal and vertical strips so obtained. Exact recovery needs every frequency pair since $UV$ has full spectrum. Hence one union must be full, proving the exact assertion. Even squared $L^2$ error $\eta_0$ needs $K\ge(1-\eta_0)4^{b-h}$ by Parseval and the union bound.

For an $L^1$ estimate, write $\Pi_S$ for restriction to frequencies in $S$. For either bent sign $U$ and a coset of dimension $p$,
\[
                    \|\Pi_{\rm coset} U\|_\infty
                         \le \min(1,2^{p-b}).                       \tag{7}
\]
The first bound follows by signed averaging over the annihilator, the second by summing coefficient magnitudes. The bound $2^{p-b}$ by itself would lose two bits per added gate. In this example arbitrary $H$ need not improve it. In particular on $H=0$, projecting to all frequencies in an isotropic $b$-space can give a point value one. To recover a sharp gate charge, use the following restriction argument **in place of** (7).

Partition each hidden block by all masks in its corresponding $D$. On such a fiber each coset of $D$ restricts to just one character up to sign, with distinct cosets orthogonal. The projected sign on a single coset is that character times a fiber-dependent coefficient. Its **mean absolute coefficient over fibers** is at most $2^{p/2-b}$ by Cauchy–Schwarz and Parseval on the original cube. Indeed the squared norm is exactly $2^p 2^{-2b}$. Let $\alpha,\beta$ be the sums of the absolute coefficients on the selected cosets for $U,V$ in their respective fibers. Then
\[
                        \mathbb E(\alpha+\beta)\le K2^{h-b}.
\]
On each product of fibers use the bounded dual function
\[
        R=\frac{U-\Pi_{S_1} U}{1+\alpha}\,
          \frac{V-\Pi_{S_0} V}{1+\beta}.
\]
It annihilates every atom **on that fiber pair**, even when its visible coefficient varies arbitrarily. Its inner product with $F$ there is the product of the two residual squared norms divided by $(1+\alpha)(1+\beta)$. Each factor is nonnegative and at least $1-\alpha$ or $1-\beta$, respectively, since $\sum c_i^2\le(\sum |c_i|)^2$. Therefore the product is at least $1-\alpha-\beta$. Every sign approximation in the span has conditional $L^1$ error at least $1-K2^{h-b}$. The sign corresponding to the bit midpoint has absolute error at most the bit width. Conditioning on $r_0=1$ gives error at most $2/3$, so $K\ge 2^{b-h}/3$, proving (6).

**Adaptive information version.** The same inequality is necessary for an arbitrary nonlinear decoder required to justify its answer from those moments for every seed law consistent with them. Follow its transcript on uniform seeds, include the constant atom, and keep the same two final extension spaces. Two explicit probability laws have densities
\[
                           1\pm [r_0=1]R
\]
relative to uniform. These are nonnegative, normalized since $R$ annihilates constants, and preserve the expectation of every requested atom, hence the adaptive transcript. The two disagreement probabilities differ by at least $(1-K2^{h-b})/2$. To be within $1/6$ of both requires (6). The circuit itself and every local equation are unchanged. This formulation also permits the coefficients of a requested scalar to be chosen after inspecting all gates, charging all atoms used. The actual uniform seed law is of course known. An argument using other consequences of that law, including independence between disjoint blocks, is outside this moment-only requirement.

This also obstructs sparse **wire-by-wire** verification with a single reference. Even one opposite output, restricted to $r_0=1$, requires all its hidden frequencies for an exact real expansion. Allowing arbitrary successful lower and upper lists, or eliminating individual coefficients by large signed cancellation, is covered by the fiber argument. For the full-program accounting $K 2^{\gamma(s+h)}$, (6) costs at least exponent $\gamma(s+b)-O(1)$ for every choice of $h$ (also trivially when $h\ge b$). At $s/N\to1$ this already exceeds $N$ since $5\gamma/4>1$. This is a limitation of the full-program charge. Joint evaluation, simplifying the reference program and exploiting additional structure are outside this calculation.

### 6.2 Attacking the obstruction itself

The two visible functions are independent given $r_0$. Their conditional means solve this instance immediately. Also the sparse proof obstruction uses a common extension per orientation. If each atom may have unrelated extra gates, the $L^2$ union bound still applies but the common-fiber $L^1$ proof does not. A scalar estimate with no pointwise envelope, or a separability proof after an arbitrary partition, can avoid (6). The signed grid obstruction of 26A cannot just be added on top, since that simulation fills words not guaranteed to have the proposed circuit.

A different mutation, using low degree after an adaptive affine partition, meets §3. For the designated influence use $t f(x)$ with the scalar-only construction, costing $(1+\epsilon)N+O(1)$ with arbitrarily small fixed slack. On any affine leaf of dimension at least $r$, every degree-$<d$ polynomial has error at least $(1-2^{-\Omega(r)})/2$ against the actual difference. This includes probabilistic mixtures under the uniform leaf law by averaging. Even global average error $\le 1/6$ therefore requires a constant fraction of mass on smaller leaves. Here the leaves are on the common seed with the toggle specialized. If the toggle is retained, intersect with its two levels and lose at most one dimension. An explicit list of those leaves costs $\Omega(2^{N-r})$ up to a factor of two for the toggle. The same holds for a predictor given as a real sum of lower-degree signs of coefficient norm $2^{o(r)}$ at small $L^1$ error, by correlation. This does not constrain high-degree approximate polynomials, nor does it make that example hard to count. Its difference is the original single bit. Separate attacks on the proposed methods do not imply a common counterexample to their adaptive union.

### 6.3 What is still required

* The graph-identity test and real certificate give two sound ways to trust *derived* single-run data. A polynomial-size proof of either form covering enough honest Williams obligations would suffice at the corresponding costs (4). The scalar selected-quartic example precludes a universal near-single-copy compilation inside the affine span of the two traces. The bent example precludes the indicated full-cost sparse real simulation. These are semantic obstructions even if selecting identities is free.
* A sufficient smaller numerical primitive is a certified **one-sided upper bound on the total routed penalty** below $1/4$ on one honest description, sound against every accepting guess. It need not reconstruct every table, approximate every term or handle arbitrary presentations. In the direct hierarchy simulation such a separating acceptance test is also necessary in the modest sense that a sound accepting transcript itself separates the promised sides. No assertion of a unique minimal general algorithm is intended.
* A uniform alternative would be an inverse-polynomial additive algorithm for a designated translation of a common circuit at the charged size. The two-copies upper bound in (5)'s model is sharp for rewiring, while nothing here excludes a new global evaluation of just the mean. The earlier unrestricted paired exponent is left unchanged. The exclusion for constants below $3/2$ is already known via the structural result in §1. An improved *counting transfer* would be a different statement. No P versus NP consequence is claimed.

## 7. Reproduction and finite scope

From the worktree root run

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -W error -B rhofloor/sketches/blueprints/seam_27a_mod_affine_rank_past_1p5n_and_syntax_pcp_leap/probe_seam27a.py)
~~~

The standalone Python 3 probe uses seed 270427, standard-library integers and rational arithmetic. It checks the execution limits. The direct run and the repeated run with separate output capture exited zero. The latter measured zero bytes on stderr.

| Part | Finite audit |
|---|---|
| §§1–2 | Every three-variable truth table, analytic and cube averages, guarded toggles, polar ranks, 144 collision flats and 2,304 lifted shifts. All 151 checked binomial volumes, 32,768 quadratic plane extensions and 384 differential quotients. |
| §3.1 | All 65,535 nonempty subsets of the four-cube and all 67 spaces above the affine span on three bits for the bilinear restriction test. |
| §§3.2–3.4 | 1,600 symmetric updates, exact character inversion, 1,125 grouped column checks, 525 conditional activation tests and the integer margins of a 47-stage doubling example. |
| §3.5 | Direct triple-product character sums and second moments, including a nonconstant translated example with character mean $27/128$. Also 600 isolated-matrix identities. In a separate small stress test choose a six-bit nine-product description by minimum maximum global Walsh magnitude among 96 trials, breaking ties by order. On 2,604 four-flats its maximum absolute normalized Walsh coefficient was $7/8$, maximum $U^2$ fourth power $151/256$, and 2,202 of 164,052 flat and shift pairs had affine difference. Small parameters need not exhibit (3). |
| §4 | Binary clause and routing checks, parity fingerprints, tag rank, 660 honest local identities and 660 injected one-position errors with exact squared residuals. The two headrooms at $21/20$ are $381/2702$ and $8001/46420$. |
| §5 | Private monomials, separating coordinates and literal isolators. All 4,096 quadratic row pairs on three indices give 208 passing the minor and diagonal tests, 18 with a new diagonal. The colored cubic test includes 768 passing restrictions. Over 4,096 off-diagonal matrices with all 16 weighted diagonal choices the maximum expected inverse power of two of the rank is exactly $2401/4096$. |
| §6 | Bent spectra through eight variables per side, mux values, extension supports, coset restrictions and 90 two-sided dual tests, including reweighted laws when a constant is in the strips. |

These are checks of the finite identities, constraints and counterexamples. The asymptotic arguments (especially the quantifiers over dense subsets and the mask choice after sampling in §3), the external inputs and honest-proof coverage are separate issues. No Lean files were changed.
