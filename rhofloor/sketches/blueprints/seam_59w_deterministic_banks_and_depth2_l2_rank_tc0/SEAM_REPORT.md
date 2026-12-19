# Seam 59W · Deterministic dense majority banks and private-window products

Stage 1 research manuscript. [Exact finite probe](probe_seam59w.py). We use the lane briefing, recall and bridge searches, [58W](../seam_58w_walsh_peeled_correlated_ltf_and_depth2_l2_rank_tc0/SEAM_REPORT.md) and [56W](../seam_56w_stddev_correlated_ltf_multiorder_and_l2_rank_tc0/SEAM_REPORT.md). Logs are binary. Errors and inner products use uniform probability. A split matrix is divided by the square root of its number of entries for singular values and matrix norms. Tensors and frames use ordinary Euclidean coordinates.

## Results

* **A. Polynomial-time construction, simultaneous top weights.** Fix rational $0<\gamma\le1/4$. For even $n$ and $M\le n^{3-\gamma}$ we give polynomial-time checkable sufficient conditions and a deterministic polynomial-time construction of $M$ full-support sign rows $\sigma_i$. The same tests pass independent uniform rows with probability $1-O_\gamma(n^{-2})$. For every passing bank and **all** adaptive $w\in\mathbb R^M$ and cuts, the bit $[\sum w_i[\sigma_i\cdot x\ge0]\ge\theta]$ has certified squared error $O_\gamma(1/T)$ in quasipolynomial rank **on every split**, where $T$ grows as $(\log\log n)^{1/100}$. Deterministic pair CAPP for any predicate of two such outputs and constantly many input parities takes quasipolynomial bit time at quasipolynomial description length with error $O_\gamma(T^{-1/2})$. The banks can be coupled arbitrarily. The construction works with no random advice. The degree of its running-time polynomial depends on $\gamma$.
* **B. The upper side of the proposed fork for a subclass.** The same guarantees allow an arbitrary affine shift, a full parity shift and any extra function of up to $n^{\gamma/100}$ designated inputs, with a factor $2^{O(n^{\gamma/100})}$ in time and rank for that last extension. This includes arbitrary extra bottom comparisons confined to that set with arbitrary top weights. The base class includes every subbank of any constructed bank (extend weights by zeros), signed input permutations and all passing banks, with no list of top directions. In particular one can take $M=\lfloor n^{11/4}\rfloor$. The rank upper bound is constructive and simultaneous over splits in the sense that one can choose the surrogate separately for each split. The argument leaves open a larger all-split lower bound for *other* depth-two circuits, and does not improve 58W's lower example.
* **C. Exact private products.** Products of up to $2\lfloor n^{1/4}\rfloor$ private-window comparisons with arbitrary integer subtotals and window size $\le n^{1/2-\epsilon}$ for fixed $0<\epsilon<1/2$ can be summed **exactly** in $2^{n-\Omega(n^{1/4+\epsilon})}$ bit time. More generally $2\alpha+\beta<1$ suffices for length $O(n^\alpha)$ and width $O(n^\beta)$. The same bound supports certified pair CAPP under the polynomial conditions in Loop 6. We give the direct uniform-distribution hardness transfer for both positive results to one explicit bit in $\mathrm P\subseteq\mathrm E^{\mathrm{NP}}$.

The exponents in (4) trade convergence speed for transparent separation of the moment budgets. The explicit rate is asymptotic and the construction is impractical at ordinary sizes. The gate count in A exceeds the unrestricted $5/2$ benchmark recalled in [52W, Loop 1](../seam_52w_arbitrary_top_weights_past_n52_and_depth3_tc0/SEAM_REPORT.md) **under structural hypotheses**. There is no unrestricted threshold-circuit lower bound, general SAT algorithm or class separation here. Descriptions for algorithms use rationals, or integers where stated. Real dichotomies on finitely many Boolean features have polynomial-bit integer realizations in the fan-in by imposing unit strict gaps and clearing determinants of a basic solution, as in 56W. For a block function one can use its value indicators. Runtime statements allow polynomial overhead in description length unless specified. All asymptotic claims are for sufficiently large supported lengths.

## Loop 1 · Derandomize the frames without a restricted-isometry assumption

Take sign inputs. Set $\delta=\gamma/100$, $N_j=\binom nj$, and let $R_j$ have rows $r_{ij}=N_j^{-1/2}(\chi_A(\sigma_i))_{|A|=j}$, $\chi_A(x)=\prod_{i\in A}x_i$. Write $G_j=R_jR_j^\top$. Test
\[
\begin{split}
 &|\sigma_i\cdot\sigma_k|\le n^{1/2+\delta}\quad(i\ne k),\\
 &\|G_j-I\|_{\rm op}\le n^{-\delta}\quad(3\le j\le6),\\
 &\|G_j[J,J]-I\|_{\rm op}\le n^{-\delta}\quad(j=1,2)
 \quad\text{on consecutive blocks of size }\lfloor n^{j-\gamma/2}\rfloor
 \text{ and the last remainder}.
\end{split} \tag{1}
\]
All tests use rational Gram entries and fixed-degree algebraic cutoffs, for example by testing positive semidefiniteness of the two shifted matrices. They imply $\|R_1\|\le 3n^{1-\gamma/4}$ and $\|R_2\|\le 3n^{1/2-\gamma/4}$ by adding squared block norms.

Here are construction details. For a tested Gram on $m$ rows and fixed integer $p$, the independent-row expectation satisfies
\[
 \mathbb E\,{\rm tr}(G_j-I)^{2p}\le C_{p,j}m(m/N_j)^p . \tag{2}
\]
Expand in cyclic words with adjacent labels unequal. Integrate any row occurring once, using $\mathbb E r^\top r=I/N_j$. Join the neighbors and erase a self-loop of weight one if they coincide. After $b$ removals, stop at a single vertex with no edge or a word of length $l$ with every label repeated. Then $2b+l\ge2p$ and there were at most $b+l/2+1$ labels. Each remaining edge has $L^{2p}$ norm $O_{p,j}(N_j^{-1/2})$ by expanding in signs, since at most $pj$ distinct coordinates can occur. Hölder on the remaining edges and the bounded number of word patterns give (2).

Use the sum of the traces multiplied by $n^{\lceil 2p\delta\rceil}$, plus the sum over distinct pairs of $(\sigma_i\cdot\sigma_k)^{2p}/n^{p+\lfloor2p\delta\rfloor}$. Choose $p=\lceil 20/\delta\rceil$. For the traces $m/N_j=O(n^{-\gamma/2})$ and the sum of block lengths per level is $M$. For the pairs the unscaled moment is $O_p(n^p)$. The total expectation is $O_\gamma(n^{-2})$. A failure costs at least one. This nonnegative potential is an explicitly expandable rational polynomial of fixed degree in the raw signs. Assign signs one at a time to minimize its conditional expectation, killing monomials with any unset odd multiplicity. Expansion and all arithmetic take polynomial bit time for fixed $\gamma$. This gives (1), also with any partial assignment whose conditional potential is below one. Alternatively any sufficiently high **constant** independence of all entries (e.g. $24p$-wise) gives the same failure bound by degree. This last assertion needs no assumption about full-row independence under the generator.

**Attack.** Pair coherence alone misses multiplicities of higher features. For $n=2^s$ index coordinates by the binary vector space of dimension $s$ and use its $n$ distinct character rows. These have zero pair inner products, but degree-two columns are indexed effectively by the nonzero XORs, and the sum of all rows of $R_2$ vanishes. In particular coherence does not certify even a full-row lower frame bound at that level. A larger failure at degree three comes from rows indexed by all $v$ in a binary space of size $m=2^{\lfloor(11/4)\log n\rfloor}$ with independent uniform column labels $b_i$ in that space and entries $(-1)^{v\cdot b_i}$. For each nonzero difference the signed sum has the ordinary sign tail, so coherence holds with high probability. This alone does not force a cubic failure. To force one, reserve $k=\lfloor\sqrt n\rfloor$ columns labeled zero and sample the rest as above. Coherence still holds by the same tail and union bound. The $\binom k3$ constant triple columns give $\|G_3\|\ge m\binom k3/N_3=\Omega(n^{5/4})$. This is why the construction pays for low-degree traces.

For high degrees the situation changes. At inner product $t$ the off-diagonal entry $f_j$ obeys
\[
 f_0=1,\quad f_1=t/n,\quad (n-j)f_{j+1}=t f_j-j f_{j-1},\qquad
 |f_{n-j}|=|f_j| . \tag{3}
\]
Multiply the elementary symmetric sum by the sum of coordinates to get the recurrence. For fixed $j$, $|f_j|=O_j(n^{-j(1/2-\delta)})$. From levels 7 and 8 up to $n/4$ the two-step maximum contracts by at least a factor $1/2$ every two steps, since $(|t|+j)/(n-j)\le1/2$. Up to $n/2$ the growth per step is at most $1+O(n^{-1/2+\delta})$, absorbed by that initial exponential contraction. Thus $\|G_j-I\|\le n^{-\delta}$ eventually for $7\le j\le n-7$ by absolute row sums. Complements conjugate the Gram by row signs.

Use the following integral scales, with the displayed floors interpreted literally. Write $L=\lfloor\log\lfloor\log n\rfloor\rfloor$.
\[
 \begin{gathered}
 T=\lfloor L^{1/100}\rfloor,\quad h=T^{-1},\quad D=2T^8+1,\quad
 \eta=2^{-T^{20}},\quad \tau=\eta^4,\quad K=\eta^{-10},\\
 A=T^6,\quad B=2^{4T^{24}},\quad d_A=2T^9,\quad d_B=2BT^{28}.
 \end{gathered} \tag{4}
\]
In particular every fixed power of $B$ or $K$ is $(\log n)^{o(1)}$ and $2^{K}=n^{o(1)}$.

Let $p_0=2^{-n}\binom n{n/2}$, $\mu=(1+p_0)/2$. For a nonempty suffix take $a_i=w_i/s$ with $s$ a dyadic power satisfying $\|w_{\rm tail}\|_2\le s<2\|w_{\rm tail}\|_2$ and $a=0$ elsewhere. Write
\[
 \begin{split}
 c_j&=\tfrac12p_0(-1)^l\binom{n/2}l/\binom n{2l},\quad l=\lfloor j/2\rfloor,\quad j>0,\\
 Z_j&=c_j\sum_{|S|=j}\chi_S(x)\sum_i a_i\chi_S(\sigma_i),\qquad
 Z=\sum_{3\le j\le D,\ j\ {\rm odd}} Z_j,\\
 \sum_i a_i[\sigma_i\cdot x\ge0]&=\mu\sum_i a_i+Z_1+Z_n+Z+e,\\
 \mathbb E e^2&=O(T^{-4}),\qquad \mathbb E Z^2=O(1),\qquad
 \mathbb E Z_5^2\ge c_*>0 .
 \end{split} \tag{5}
\]
The coefficients follow from the even tie slice and the one-coordinate derivative as in 58W (1). The squared norm per level is $N_j c_j^2 a^\top G_j a$. For $3\le j\le D$ odd, $j=2l+1$, the scalar factor equals
$\binom{2l}l/(2\pi4^l(2l+1))$ times $1+O(D^2/n)$ by expanding the falling factorials and using the central binomial estimate. The same estimate includes $j=1$. Their infinite scalar series sums to $1/4$ by integrating $(1-t^2)^{-1/2}/(2\pi)$, with tail $O(D^{-1/2})$. Parseval for a single centered bit thus bounds **all** omitted scalar mass by $O(T^{-4})$. All its frames are bounded except possibly levels $2,n-2,n-1$ after peeling. Their scalar factors are respectively $O(1/n),O(1/n),O(1/n^2)$, giving $O(n^{-\gamma/2})$ after the block bounds. The lower bound uses $\|a\|>1/2$. Keeping $Z_n$ is essential since $a_i=\chi_{[n]}(\sigma_i)/\sqrt M$ gives energy $\Theta(M/n)$ there.

## Loop 2 · Which part actually has to be Gaussian?

Use the symmetric tensor $C_j$ of $Z_j$, with each coefficient divided by $j!$ on its ordered tuples and zero on repeats. Its variance is $j!\|C_j\|_F^2$ on either signs or independent standard Gaussian inputs. We use $C$ for absolute constants that can increase. Matrix norms without subscripts in the frame estimates are operator norms. For $j\le D$ any factor $(CD)^{CD}$ is $n^{o(1)}$ and also $\eta^{-o(1)}$.

For all retained $j$ the one-slot contraction against a coordinate vector or a head row direction $r_{i1}$ with $a_i=0$ has norm at most $n^{-20\delta}$ eventually. For a **regular** suffix, $\|a\|_\infty\le\tau$, every nontrivial flattening for odd $5\le j\le D$ has
\[
                     \|\operatorname{flat} C_j\|_{\rm op}\le\eta . \tag{6}
\]
Indeed in unordered coordinates the flattening for $s+t=j$, $s\le t$, is proportional to $R_s^\top{\rm diag}(a)R_t$ with intersecting indices zeroed. The normalization, including conversion between ordered and unordered coordinates, costs at most $(CD)^{CD}$ by $|c_j|\sqrt{N_j}\le1$ and the binomial ratios. Randomly retaining red subsets on the left and blue subsets on the right implements zeroing in expectation with factor $2^j$. For $t\ge3$ use $\|R_t\|\le2$. For $s\ge3$ use the same bound on $R_s$. For $s=1,2$ and unit $u$ there are at most $3\eta^{-4}$ entries of $R_su$ of magnitude $>\eta^2$, since any subset of $\lceil 2\eta^{-4}\rceil$ rows has squared operator norm $\le1+o(1)$ by coherence from (1),(3). Thus $\|{\rm diag}(a)R_su\|\le\eta^2+2\tau\eta^{-2}$. This proves (6).

For the one-slot estimate, before masking, take the maximum inner product on the support times $\|R_{j-1}\|$. For a coordinate, masking only deletes columns. For a head direction, the correction has norm at most $\sqrt{(j-1)/n}$ times the unmasked Frobenius norm, by Cauchy on the $j-1$ removed indices per column. This Frobenius norm before scaling is at most $\|R_{j-1}\|$ because $\|{\rm diag}(a)R_1\|_F\le1$. Even for $j=3$, the total bound is $(CD)^{CD} O(n^{-1/2+\delta} n^{1/2-\gamma/4})\le n^{-20\delta}$. These estimates also give maximum sign influence of $Z$ at most $n^{-38\delta}$ by summing the squared coefficients involving a coordinate.

**Attack.** At $j=3$ the proof of (6) would multiply $\eta^2$ by a power of $n$ from $R_2$. The small-subset net in 58W has no analogue assumed in (1). Nor can one simply apply a Gaussian moment cap to every bounded-variance cubic. The product of three independent normalized sums on large disjoint blocks approaches a product of three normals, whose $2b$-th moment is $((2b-1)!!)^3$. Its individual influences can be arbitrarily small. We separate the small-band problem from the high-moment problem.

### Projected Gaussian comparison

Write $g$ for independent standard normals, $F=Z_5(g)$, $\nu=\mathbb E F^2$, and $Y=Z(g)-F$. Let $H$ consist of at most $K$ disjoint head rows (indices outside the suffix). Let $W$ be any measurable function of their linear projections and one further linear projection $u\cdot g$, with **no norm bound** on $u$. For bounded smooth $\phi$ with bounded first two derivatives and independent standard normal $N$ we have
\[
 |\mathbb E\phi(F+Y+W)-\mathbb E\phi(\sqrt\nu N+Y+W)|
 \le \eta^{1/2}(\|\phi'\|_\infty+\|\phi''\|_\infty). \tag{7}
\]
The constant on the right is valid eventually. In particular the concentration probability in any interval of radius $r$ for $F+Y+W$ is $O(r+\eta^{1/8})$, by smoothing with width $\eta^{1/8}$ and (5).

Here are details ensuring the error in (7) is uniform. Let $P$ be projection perpendicular to the head and $u$. For the standard Gaussian divergence $\partial^*V=g\cdot V-\operatorname{div} V$,
\[
\begin{split}
 \|\partial^*(P\nabla F)-5F\|_2
   &\le (CD)^{CD}(\eta+\sqrt K\,n^{-20\delta}),\\
 \|\langle P\nabla F,\nabla F\rangle-5\nu\|_1
  +\|\langle P\nabla F,\nabla Y\rangle\|_1
   &\le (CD)^{CD}(\eta+\sqrt K\,n^{-20\delta}).
\end{split} \tag{8}
\]
In the first line use $\partial^*\nabla F=5F$ by homogeneity and multilinearity. The head Gram is within $K n^{-1/2+\delta}=o(1)$ of identity. Squared one-slot contractions on an orthonormal basis of this span sum to at most twice the sum for the original directions, by the inverse Gram. The one remaining direction costs $\eta$ by (6). Hence the lost gradient and its derivative have $L^2$ Frobenius norms at most $C(\eta+\sqrt K\,n^{-20\delta})$, by differentiating the multilinear monomials and orthogonality. Gaussian integration by parts twice gives $\mathbb E(\partial^*V)^2=\mathbb E(\|V\|^2+\sum_{ij}\partial_i V_j\partial_j V_i)$, proving the first line. Cauchy gives the same projection error in the second.

For the unprojected second line, the constant part of $\langle\nabla F,\nabla Z_j\rangle$ is $5\nu$ for $j=5$ and zero otherwise. Its nonconstant part has $L^2$ norm $\le(CD)^{CD}\eta$. To see this, expand products in Gaussian Wick monomials, the derivatives at zero of $\exp(t\cdot g-\|t\|^2/2)$. Distinct-index monomials are unchanged. Multiplication of two generating functions gives the one at their sum times $\exp(t\cdot s)$, hence the sum over partial matchings between the two factors. The gradient already contracts one slot. Further matches contract additional common slots. Whenever fewer than five slots of $C_5$ are used, the coefficient tensor has Frobenius norm bounded by (6) times $\|C_j\|_F$, by matrix multiplication. If all five are used and $j>5$, apply (6) on $C_j$ instead. Complete matching gives only the constant. Orthogonality with the factorial normalization follows by taking expectations of the same generating functions. Counting matchings and factorials costs at most $(CD)^{CD}$. This proves (8) even with the unflattened cubic in $Y$.

Interpolate inside $\phi$ by $\sqrt t F+\sqrt{1-t}\sqrt\nu N+Y+W$. Differentiate the expectation and integrate by parts in $N$ and in the $P$ directions only, conditioning on the orthogonal complement. In the $F$ term replace $5F$ by $\partial^*(P\nabla F)$ using (8). The derivative of the smooth test in these directions contributes $\phi''$ times $\sqrt t\langle P\nabla F,\nabla F\rangle+\langle P\nabla F,\nabla Y\rangle$. The main term divided by $10\sqrt t$ cancels $\nu\mathbb E\phi''/2$ from $N$. Integrating the remaining errors with factor $1+1/\sqrt t$ proves (7). The shift is constant under these differentiations. Projecting away $K$ arbitrary directions at a cost $\sqrt K\,\eta$ would fail with (4). Disjointness supplies the separate power saving.

### What happens to the original random-bank comparison?

For independent signs the additional 58W net estimate gives $\|R_1[J,:]\|\le8$ simultaneously for all $|J|\le k=\lfloor n^{1-\gamma/4}\rfloor$, except with probability $e^{-\Omega(n)}$. Indeed $1/4$-nets cost at most $9^{n+k}$, a fixed bilinear test at 4 costs $2e^{-8n}$ by the sign exponential moment, and the subset count is $e^{o(n)}$. In the cubic flattening keep the $k$ largest entries of $R_1u$ (or all if fewer). On this subset $\|R_2[J,:]\|\le2$ by (3) and coherence. Use the large-entry argument of (6) there. Elsewhere the maximum is $\le8/\sqrt k$, which times $\|R_2\|$ is $O(n^{-\gamma/8})$. Thus (6) extends to the cubic. In (7) one can now take $F=Z$, $Y=0$, $\nu=\mathbb E Z^2$. Replace $P\nabla F/5$ in the divergence argument by $\sum_j P\nabla Z_j/j$, and use exactly the partial contractions above, now also for $j=3$. This gives an explicit comparison rate for the **whole** regular polynomial on random banks. For (1) alone we only use (7) as stated.

## Loop 3 · Transfer the moving band and try to cancel the head

Sort nonzero weights by decreasing magnitude, breaking ties by index. Stop at an empty suffix, the first suffix with maximum magnitude $\le\tau$ times its own norm, or after $K$ removals. For nonempty suffixes subtract the head and peeled terms in (5) from the threshold and divide as appropriate to write the bit as $[Z+e\ge c]$. The negative cutoff has the form
\[
 -c=b(x_I)+u\cdot x+\lambda\chi_{[n]}(x)+
       \sum_{i\in H}d_i[\sigma_i\cdot x\ge0],\qquad d_i=w_i/s,\quad
 |I|\le n^\delta . \tag{9}
\]
The optional terms from the results paragraph are included here. Absorb $u$ on $I$ into $b$.

For $Z'=Z$ in the regular case or $Z'=0$ in the irregular case and $h\le r\le T$, the probability $\Pr[|Z'-c|\le r]$ is at most
\[
 2\sup_{v,b_0}\Pr\left[\left| Z'(g)+v\cdot g+b_0+
       \sum_{i\in H}d_i[r_{i1}\cdot g\ge0]\right|\le 2r\right]
       +O_\gamma(n^{-\delta/300}). \tag{10}
\]
The factor two unions the two possible parity shifts without conditioning on parity. This is a one-sided comparison.

Put $J=\lfloor n^\delta\rfloor$. Order coefficients off $I$. If the norm beyond the first $J$ exceeds $n^{\delta/20}$, discard $|Z'|>n^{\delta/100}$ at cost $O(n^{-2\delta/100})$ by (5). Condition on $I$ for the shift and union over head patterns. If the $J$-th magnitude is at least one, any interval of length less than two on the first $J$ signs has probability $O(J^{-1/2})$. Flip coefficients positive and use the antichain bound obtained by counting initial segments of a random permutation. Cover the enlarged interval by $O(n^{\delta/100})$ such intervals. Otherwise the normalized remaining sum has maximum coefficient at most $n^{-\delta/20}$. Smooth the normalized interval at width $\zeta=n^{-\delta/100}$ by convolution with a fixed smooth compactly supported density rescaled to that width, first widening the interval. Taylor replacement through order two costs $O(\zeta^{-3}n^{-\delta/20})$ by summing cubed coefficients. The Gaussian probability is $O(\zeta)$ by its bounded density. These estimates absorb $2^{K+1}=n^{o(1)}$ and prove (10) in this case.

Otherwise remove $I$ and the first $2J$ outside it, keeping their actual values in the shift. The remaining coefficients have norm at most $n^{\delta/20}$ and maximum $O(n^{\delta/20}/\sqrt J)$. Delete all monomials touching the removed bits from $Z'$ and the head projections only. The squared losses are at most $3J n^{-38\delta}$ and $3J/n$ per projection by Loop 2. They cost at most these quantities times $\zeta^{-2}$ in probability at tolerance $\zeta$. A head near a sign change costs another $O(\zeta+n^{-1/2})$ by the central binomial bound on untouched coordinates. These are unconditional losses. After deletion condition on the removed signs for the shift.

For each pattern smooth the interval in the sum of the truncated polynomial and remaining linear form and the $K$ head half-lines, majorizing by widening each boundary by $O(\zeta)$. The product of cutoffs has third partial derivatives $O(\zeta^{-3})$, independent of translations. In a coordinate replacement the vector is $U_0+X_i V_0$, multilinear in that coordinate. For each component $\|(V_0)_j\|_3\le 3^{D/2}\|(V_0)_j\|_2$ on any mixture of signs and normals. Indeed expansion of the fourth moment in one coordinate bounds it by the expectation of $((U_0)_j^2+3(V_0)_j^2)^2$, then use Minkowski and induction on variables and degree. Taylor through order two therefore costs per pattern in total at most
\[
 C\zeta^{-3}(K+2)^3 3^{2D}
 \left(D n^{-19\delta}+K n^{-1/2}+O(n^{3\delta/20}/\sqrt J)\right) . \tag{11}
\]
Here we used the sum of influences $\le D\mathbb E Z^2$, their maximum from Loop 2, and the cubed linear coefficients. This still saves more than $n^{-\delta/300}$ after summing over patterns. Restore the deleted Gaussian coordinates in $Z'$ and the heads with the same squared-loss bounds and the normal density bound. The remaining linear form stays unchanged. All boundary errors of order $O(K2^K\zeta)$ fit, and interval widening is less than $r$ eventually. This proves (10) uniformly even for the arbitrary function of $I$.

For regular suffixes (7),(10) imply $\Pr[|Z-c|\le 10h]=O(h)$. For an irregular suffix after $K$ removals, the first $K/2$ removed magnitudes divided by $s$ exceed $(\tau/2)(1-\tau^2)^{-K/4}$, eventually $>32T$, by geometric norm decrease at each irregular removal. Orthonormalize the head directions in (10) by the inverse square root Gram. Each change has norm $O(K n^{-1/2+\delta})$ by (1), costing that order in sign disagreement by the Gaussian angle formula (rotate the two-dimensional span). Leave $v$ alone. Its projection on the new head span contributes $\sum_i\alpha_i G_i$ for independent standard normals $G_i$, with unrestricted coefficients. Conditional on magnitudes the two options per row now differ by $|d_i+2\alpha_i |G_i||$. For a large $d_i$ this exceeds $4T$ with absolute positive probability, using $|G_i|\le1$ if $|\alpha_i|\le |d_i|/4$, and $|G_i|\ge4$ otherwise. Independence and Chebyshev leave $\Omega(K)$ useful signs except with probability $O(1/K)$. The antichain bound gives
\[
       \Pr[|c|\le T]=O(K^{-1/2}+n^{-\delta/300}) . \tag{12}
\]
**Attack.** A linear term can cancel a jump at a selected magnitude, so a fixed lower bound on the conditional gap for every magnitude is false. A union over head assignments in the main Gaussian estimate would also destroy the result. Only errors with a power of $n$ to spare pay that union in (10).

## Loop 4 · Handling the cubic without assuming its flattenings vanish

For regular suffixes we construct rational polynomials $U,V$ and a conjunction $\mathcal G$ of affine tests such that
\[
\begin{split}
 &Z=U+V,\qquad \Pr[\neg\mathcal G]=O(h^4),\\
 &\|U\|_{8d_A}\le C\sqrt{d_A}=o(A),\qquad
 \|\mathbf1_{\mathcal G}V\|_{8d_B}=o(B).
\end{split} \tag{13}
\]
The guard is evaluated on the actual input. We control its implementation error separately.

Start with $C_3$. Whenever a one-slot flattening $F_0$ in **any** slot has squared operator norm $>\eta^2$, choose a rational vector $v$ in that slot with $1/2\le\|v\|\le1$ and $\|F_0^\top v\|^2/\|v\|^2\ge\eta^2/2$. Subtract $v\otimes Q$ in the indicated order, $Q$ the contraction against $v$ divided by $\|v\|^2$. This is orthogonal projection in that slot. Squared Frobenius norm decreases by at least $\eta^2/2$. We allow the same subtraction whenever the weaker witness passes. There are $O(\eta^{-2})$ pieces, each with $\|Q\|_F=O(1)$. The tensor need no longer be symmetric.

Mask the final residual to distinct triples and symmetrize. Its flattenings have norm at most $8\eta$ by two-color masking across the cut, deleting equal column indices and averaging permutations. Its Frobenius norm is bounded. Put its polynomial and all $Z_j$ with $j\ge5$ in $U$. Apply the same distinct-triple mask to the pieces. For each, symmetrize the two-slot matrix and zero its diagonal to get $Q_0$. Its contribution to $V$ on signs is exactly
\[
            (v\cdot x)(x^\top Q_0x)-2(Q_0v)\cdot x . \tag{14}
\]
The two collisions with the singled-out slot give the linear correction. For example with $v=e_1$ and $Q_{12}=Q_{21}=1$ as the only nonzero entries, the entire product on signs is $2x_2$, while the distinct part is zero. Omitting this subtraction would invalidate the decomposition.

To bound $U$, replace signs by normals one at a time. Even moments of any multilinear polynomial only increase, by binomial expansion conditional on the other coordinates. On normals use the pairing rule obtained by differentiating the Gaussian exponential moment. Internal pairs vanish by distinctness. In moment $m=8d_A$, components consisting of fully paired vertices contribute in total $(m-1)!!(\mathbb E U(g)^2)^{m/2}\le(Cm)^{m/2}$. In a larger connected component contract two adjacent vertices along all shared edges first. At least one is partially used, giving Frobenius norm at most $8\eta$ times the other norm by its flattening. Continue merging along all shared edges at a cost bounded by products of Frobenius norms. Counting all degree choices and pairings bounds the total absolute remaining contribution by
\[
               \eta(CmD)^{CmD}=o(1), \tag{15}
\]
since $mD=O(T^{17})$. This proves the first norm estimate. On the random banks with the extra net property this argument also applies directly to $U=Z$ and $V=0$.

For each $Q_0$ repeat the orthogonal subtraction in **matrix space** with $\xi=B^{-3/4}$. As long as the symmetric remainder has norm $>\xi$, find $w$, $1/2\le\|w\|\le1$, with absolute Rayleigh quotient at least $\xi/2$. Subtract $\lambda ww^\top$ with $\lambda=w^\top Q_{\rm rem}w/\|w\|^4$. Again accept any such witness. The drops are $\lambda^2\|w\|^4\ge\xi^2/4$. There are $O(\xi^{-2})$ terms per piece, with $\sum|\lambda|=O(\xi^{-1})$ by Cauchy. With final remainder $Q_*$ we have on signs
\[
 x^\top Q_0x=x^\top Q_*x-{\rm tr}\,Q_*+
            \sum_w\lambda\big((w\cdot x)^2-\|w\|^2\big). \tag{16}
\]
Require $|v\cdot x|,|w\cdot x|\le T^{16}$ for every such direction in $\mathcal G$. The sign exponential moment bound and a union over $O(\eta^{-2}(1+\xi^{-2}))$ directions give failure $O(h^4)$. Dropping the centering in (16) would introduce uncontrolled traces.

For even $m$ the first centered quadratic on the right has $L^m$ norm $O(\sqrt m+m\xi)$. Indeed zero the diagonal on signs, leaving Frobenius norm $O(1)$ and operator norm $\le2\xi$. Increase even moments by Gaussian replacement as above and diagonalize. The normal form is $\sum_j\lambda_j(G_j^2-1)$ with $\sum\lambda_j^2=O(1)$. Its exponential moment is at most $\exp(Ct^2)$ for $|t|\le 1/(8\xi)$ by expanding $-t\lambda_j-\tfrac12\ln(1-2t\lambda_j)$. Optimizing Markov on both sides gives $2\exp(-c\min(u^2,u/\xi))$ at magnitude $u$, and integration gives the stated moment bound. The linear corrections in (14) have norm $O(\sqrt m)$ by the sign tail. Hence for $m=8d_B$ the guarded norm of $V$ is at most
\[
 C\eta^{-2}\left(T^{16}(\sqrt m+m\xi+T^{32}\xi^{-1})+\sqrt m\right)=o(B). \tag{17}
\]
We used the triangle inequality, so no independence of selected directions and residual polynomials is required. Choosing one enormous degree for both variables in (15) would lose the factor $\eta$.

**Rational implementation.** For a positive semidefinite matrix $S$ of bounded norm and additive tolerance $\epsilon$, try columns of $S^l$ with $l=\lceil C\epsilon^{-1}\lceil\log(2n/\epsilon)\rceil\rceil$ for a sufficiently large fixed integer $C$. Some nonzero column has Rayleigh quotient at least $\lambda_{\max}-\epsilon$ if $\lambda_{\max}>\epsilon$. The weighted average is $\operatorname{tr}(S^{2l+1})/\operatorname{tr}(S^{2l})$, and eigenvalues below $\lambda_{\max}-\epsilon/2$ have total normalized weight at most $n(1-\epsilon/(2\lambda_{\max}))^{2l}$. Use $F_0F_0^\top$ at tolerance $\eta^2/2$ and both $C_0 I\pm Q_{\rm rem}$ at tolerance $\xi/2$ with fixed large $C_0$. For example (1),(5) give initial tensor Frobenius norm $\le2$ eventually, so $C_0=16$ and $C=1024$ suffice. Scale witnesses by dyadic powers. Stop when none pass. A common denominator for all entries at each stage needs only a factor $O(l+1)$ increase in **bit length** plus $O((l+1)\log n)$ for sums and normalization, by clearing denominators before powers and using the common squared vector norm for projection. There are $(\log n)^{o(1)}$ stages and $l\le(\log n)^{1+o(1)}$. Thus total bit-length growth is at most $n^{o(1)}$ times the initial length plus polynomial overhead. Oversized initial norm can instead cause rejection. These bounds use no exact real eigenvectors.

## Loop 5 · A certificate that survives arbitrary shifts and every split

Use two grids with radii $R=A,B$ and mesh $h$. For each radius put
\[
 j_R=\lceil\log(2RT)\rceil,\quad b_R=16RT+1,\quad r_R=32j_R,\qquad
 H_R(u)=\frac{\int_{-1}^u (T_{b_R}(y)/(b_R y))^{2r_R}dy}
                  {\int_{-1}^1 (T_{b_R}(y)/(b_R y))^{2r_R}dy} . \tag{18}
\]
Here $T_b$ is Chebyshev, and the odd numerator cancels $y$. Degree is exactly $2r_R(b_R-1)+1\le d_R$ eventually by (4). All coefficients are rational. For $|y|\le1/(2b_R)$ the absolute quotient is at least $1/2$ by the sine formula, and for $4/b_R\le|y|\le1$ it is at most $1/4$. Thus $H_R$ is increasing on $[-1,1]$ with range $[0,1]$ and step error $\le b_R4^{-r_R}\le h^4$ beyond $4/b_R$.

For $z$ with $|z|\le R$, make a distribution on grid values $i=-R,-R+h,\ldots,R$ by taking successive differences of the cumulatives $\Pr[I_R\ge i]=H_R((z-i)/(4R))$ for $i>-R$, with endpoints 1 at $-R$ and 0 beyond $R$. Denote the polynomial masses by $p^R_i(z)$. Then $\Pr[|I_R-z|>2h]\le2h^4$ by the two boundary cumulatives alone. For example if the lower tail is nonempty its complement starts at a grid point at most $z-h$. Use the polynomials everywhere, including outside the box where the probabilistic interpretation can fail.

Define two bivariate polynomials for each cutoff cell, substituting $U,V$ for their arguments.
\[
 \begin{split}
 Q&=\sum_{i,j}p_i^A(U)p_j^B(V)[i+j\ge c],\\
 M_0&=\sum_{i,j}p_i^A(U)p_j^B(V)[|i+j-c|\le5h],\\
 P_A&=(16U/A)^{2d_A},\qquad P_B=(16V/B)^{2d_B},\\
 D_0&=4h^4+2M_0^2+4(P_A+P_B+P_AP_B).
 \end{split} \tag{19}
\]
Indices are grid **values**, and all comparisons are weak. Before rounding, the surrogate is $\mathbf1_{\mathcal G} Q$. The polynomial $D_0$ is nonnegative everywhere. On the box, for $|e|\le h$ and $|Z-c|>5h$ the error of $Q$ is at most $4h^4$. For $|Z-c|\le5h$ one cannot claim the whole nearby mass is in the band of (19). Instead, every **wrong** grid decision within $4h$ of $Z$ lies within $5h$ of $c$, so the error is always at most $4h^4+M_0$ for $|e|\le h$. Consequently we use the following squared certificate, retaining $M_0^2$ separately.
\[
 \mathbb E|\mathbf1_{\mathcal G} Q-f|^2
 \ \le\ \Pr[\neg\mathcal G]+
  3\mathbb E\mathbf1_{\mathcal G}(D_0^2+M_0^2)+3T^2\mathbb E e^2,
 \qquad f=[Z+e\ge c]. \tag{20}
\]
Indeed off the box each of $Q,M_0$ is bounded in absolute value by the product of two interpolation factors. Each factor is one inside its interval and at most $(2e_{\rm Euler}|z|/R)^{d_R}$ outside. This follows by summing absolute Lagrange basis values on $d_R+1$ equally spaced nodes, first in one coordinate then the other, using the box bound one. Thus $|Q|+1\le D_0$ off the box for **any** fixed choice of the comparison bits. On the box $|Q-f|\le1$ even for large $e$. These facts and $(a+b+c)^2\le3(a^2+b^2+c^2)$ prove (20).

On the box $M_0\le4h^4$ outside $|Z-c|\le9h$. The latter band costs $O(h)$ by Loop 3. Outside the box the fourth power of the interpolation bound is at most $(P_A+P_B+P_AP_B)^2$. The expectation of this last expression on $\mathcal G$ is $o(h^4)$ by Cauchy and (13), using moments up to $8d_A,8d_B$. Hence (20) is $O(h)$ by (5). This also explains why the high degree on the second grid does not need a corresponding high moment of the first polynomial.

For an irregular suffix take $Q=[c\le0]$ with squared error bounded by $\Pr[|c|\le T]+\mathbb E(Z+e)^2/T^2$ by (12),(5). For an empty suffix compute the threshold on the head and optional shifts directly. The two second moments are exactly computable. For instance expand the square of the original weighted row sum by pairs of row counters and subtract the orthogonal peeled energies for the residual. Include the constant energy when subtracting. The known Walsh polynomials have degree at most $D$ apart from the full parity.

### Finite computation, rank, and a comparison attack

For clarity we spell out rounding. An affine total in any prescribed order can use a deterministic program of width $O(1+n/\omega)$ with disagreement at most $\omega$ for **each fixed cut**. At each position propagate current masses along the two translations. Keep atoms heavier than $\omega/n$ singly. In each remaining run group consecutive sorted atoms greedily to maximal mass $\le\omega/n$ and round down to the least total in each group. Consecutive light groups in a run have combined mass $>\omega/n$, proving the width bound. The supremum tail-probability discrepancy does not increase in propagation and increases by at most $\omega/n$ in rounding, since only one group can straddle a given cut. Every path rounds down, hence discrepancy equals disagreement for that cut. Strict cuts are implemented by integer shifts after clearing denominators.

Use $\omega=2^{-\lceil\log(n+2)\rceil^{12}}$ for each guard form. For the single raw affine form of (9) use $\omega'=2^{-2|I|}\omega$. Store the head counters, input parity, designated bits and these programs. The final stored affine value can be compared with **all** grid cuts after reading the head, parity and $x_I$. Count all possible cuts across those patterns when union bounding disagreement. There are at most $2^{|I|+K+1}O((AT+1)(BT+1))$ such cuts (allow also the two band endpoints per grid pair), with $(\log n)^{o(1)}$ additional guard forms. Use the actual number times the respective tolerances to give a failure bound $\Delta$. In the empty case one affine test per pattern suffices. In the irregular case round both band endpoints as well.

In (20) compute the first two terms with **rounded** guard and comparisons, leave $\mathbb E e^2$ exact and add $3\Delta$. The proof still holds by allowing the last error indicator to be the union of $|e|>h$ and comparison failure. In the other two cases use the rounded band or exact head logic as applicable and add $\Delta$. The certificate remains sound independently of the asymptotic estimates. To see that rounding preserves success, $\sup(D_0^2+M_0^2)$ over all patterns is at most $2^{(\log n)^{2+o(1)}}$ eventually. Indeed $U,V$ have sizes at most $n^{O(D+1)}$ by bounded tensor norms, the number of pieces and Cauchy. Interpolation in (19) and $d_A,d_B=(\log n)^{o(1)}$ suffice. The affine value and possibly enormous head coefficients enter only as comparison bits. Multiplication by $\Delta$ is therefore negligible.

**Attack.** Accurate marginals do not guarantee an accurate product. Two fair bits may agree identically or disagree identically. For each candidate expand the polynomials including squares in raw signs, with comparison bits evaluated on the common input. For each term run the tuple of all required programs and counters in one common order, adding a parity state for its raw monomial. Propagate exact integer counts and evaluate at terminal states. Linear combinations are accumulated with rational arithmetic. This computes the rounded products themselves and avoids any assumption on the dependence of errors. It handles two banks on the same inputs, including overlapping designated blocks. A trivial bound one with zero bit surrogate is always available. Use it also on small lengths if the parameters are undefined, $D\ge n-1$, $T<2$, a degree cap in (18) fails or $b_R4^{-r_R}>h^4$. Thus none of the asymptotic probability estimates is an unchecked finite promise in the certificate.

The number of raw monomials before collection is $n^{\operatorname{polylog} n}$ by the degrees and grid sizes. Integrals and products have rational descriptions of quasipolynomial length by recurrence, polynomial multiplication and the bit bounds of Loop 4. The tuple width is at most $2^{O(|I|)+\operatorname{polylog} n}$ per bank, since only the single affine program uses $\omega'$. For the arbitrary block function charge its evaluation cost, for example polynomial in the circuit description or direct table lookup. On each monomial the program outputs its coefficient at the terminal state using these comparison bits. Thus even a product of many grid sums requires no new affine states. Thus the claimed time bounds hold. For any split read the first side first. Each term factors through the state at the cut, even on any pinning. This proves the rank bound with the same error estimates on the original distribution. We make no conditional approximation guarantee on every pinning.

Finally evaluate the multilinear extension of the pair predicate at the two rounded surrogates and clamp the final mean to $[0,1]$. The input parities are exact. For certified squared errors $b_1,b_2$, linear and mixed coefficients of magnitudes at most $1,1,2$ and Cauchy give
\[
             \text{pair error}\le3(\sqrt{b_1}+\sqrt{b_2})+2\sqrt{b_1 b_2}.
 \tag{21}
\]
This proves A and the subclass assertion of B. Neither the rank theorem nor the algorithm presumes success of a numerical search for an unknown regularity threshold.

## Loop 6 · Exact private products, a norm bound and direct hardness

Each of $a$ leaves compares with zero an integer bias plus a sum of arbitrary integer-valued functions on disjoint windows of size at most $w$ in its own permutation. Product factors may be bits, complements or signs, with optional input character multipliers and parity recodings. Assume polynomial or quasipolynomial total description and evaluation bit cost including subtotal lengths. There is no common-order promise. Let $m=\lfloor n/3\rfloor$. Join two of the first $m$ positions if some leaf reads both in one window. Maximum degree is at most $a(w-1)$. Greedy deletion yields an independent set from which to keep two sets $A_0,B_0$ of size
\[
 q=\left\lfloor\frac12\left\lceil\frac{m}{1+a(w-1)}\right\rceil\right\rfloor . \tag{22}
\]
For fixed nonnegative exponents with $a=O(n^\alpha)$, $w=O(n^\beta)$, $2\alpha+\beta<1$, this is $\Omega(n^{1-\alpha-\beta})$. Choose the sets before pinning. Pin all other inputs. Every window then contributes a constant or a unary value. It would even suffice that no window meets both sides, since separate evaluation on each side is affordable.

### Avoid multiplying precision costs

List the $N=2^q$ assignments per side. Each comparison becomes $[L(x_A)\le R(x_B)]$ by moving the left sum and bias. Sort the $2N$ labeled entries together, breaking ties with all left entries first, then by local index. Give entries their distinct $(q+1)$-bit ranks starting at zero. At the first unequal bit the left entry must have zero and the right entry one for acceptance. Thus the comparison is a disjoint sum over prefixes of rectangles, taking left ranks starting with the prefix and zero and right ranks starting with the prefix and one. Each assignment belongs to at most $q+1$ factors on its side. A complement uses the reversed inequality with the opposite tie convention or subtraction from one. Signs and parity recodings use at most a constant number of such terms per leaf, since every character factors over the split and a recoded bit is half of one plus or minus a recoded sign.

For each assignment emit all tuples of its local prefix keys, including term choices, with their local weights. Use matching keys on the two sides. Sort and aggregate by key and sum products of corresponding totals. The first-difference property proves exactness, including ties and signed cancellation. Summing over pins gives bit time
\[
 2^{n-2q}\,2^q\, (C(q+2))^a\,{\rm poly}(n,S)
      = 2^{n-\Omega(q)}\qquad (2\alpha+\beta<1), \tag{23}
\]
where $S$ bounds description and evaluation cost. Key lengths, sorting logarithms and integer lengths fit the polynomial overhead, clearing parity halves by a common power of two. Space can be exponential in $q$. In particular $\alpha=1/4,\ \beta=1/2-\epsilon$ gives the claimed power.

For each prefix depth the left subsets are pairwise disjoint and so are the right subsets. The sum of products of normalized $L^2$ norms of the rectangle factors at that depth is at most one by Cauchy. More generally fix a tuple of depths and term choices. The intersections over leaves are still pairwise disjoint on each side as the prefix tuple varies. Multiplying by local signs preserves this estimate. By the rank-one formula and triangle inequality for nuclear norm this gives, for every pinned product matrix $P_0$,
\[
 \|P_0\|_*\le(C(q+2))^a,\qquad
 \sum_{i>r}s_i(P_0)^2\le (C(q+2))^{2a}/r . \tag{24}
\]
Indeed $s_{r+1}\le\|P_0\|_*/r$. This is additive squared error, with no relative guarantee for a rare event.

**Attack.** On $q$ bits per side let the two integer totals be the binary values. The weak comparison has a triangular matrix with unit diagonal, of exact rank $2^q$, even with singleton windows. Counting by key joins does not imply low exact rank. The logarithmic obstruction for general private programs in 58W still stands. This improvement exploits additive windows and does not cover their arbitrary-width transition functions.

### Pair certificates and a literal family

For example use the bit surrogate and pointwise majorant $Q,D$ of [56W, (1)–(3)](../seam_56w_stddev_correlated_ltf_multiorder_and_l2_rank_tc0/SEAM_REPORT.md) with $t=\lfloor n^{1/20}\rfloor$ and center $1/2$. Here $D$ is a polynomial, unrelated to the degree cutoff of (4). Impose degree at most $\lfloor n^{1/4}\rfloor$ per certificate and accept when $\mathbb E D^2\le t^{-1/3}$. To recall the construction, take $T_0=t^2$, $j_0=\lceil\log(2T_0)\rceil$, $m_*=j_0^2$, $L_0=100 T_0^2 m_*j_0$, $d_0=(2^{20}T_0j_0)^2$. Peel up to $L_0$ weights to reach $1/T_0$ regularity. On each head assignment apply the integrated step to the centered normalized suffix, with the difference of the two steps shifted by $\pm1/T_0$, a tail allowance and an even-power penalty as majorant. The 56W pointwise inequality uses only the Boolean leaf values. Its degree including head indicators is at most $L_0+d_0=n^{1/5+o(1)}$, and the logs of term count and unsigned coefficient sum are at most $n^{1/4+o(1)}$ even in products under the cap. These bounds also follow by expanding the head indicators and the powers, since normalized suffix coefficients are at most one and the steps only expand bounded cutoffs. Use (23) separately for each monomial in the squared tests and the predicate in (21). There is no precision budget for monomial counting. The expansion overhead fits $o(q)$ in the exponent. The CAPP statement concerns pairs passing the tests.

For a family that passes for every top weight, take $\lfloor n^{29/10}\rfloor$ data votes as above on data bits, with integer combinations of window LTFs as subtotals. On a separate linear-size block multiply each vote sign by a control character. Choose masks with no vanishing XOR of up to $2(L_0+d_0)$ **distinct vote indices** in a nonempty subset. They exist and can be constructed greedily by avoiding all shorter sums in $2^{n^{1/4+o(1)}}$ time. Alternatively index votes by distinct elements $u$ of a binary field of order the next power of two at least the vote count and concatenate binary coordinates of $1,u,\ldots,u^{2(L_0+d_0)-1}$. The Vandermonde determinant gives independence, the masks fit, and finding a field by trial division is polynomial here. Conditional on data the relevant recoded signs are independent fair signs on every such subset. Thus by multilinear reduction the squared test has the independent-bit expectation. In 56W (2) the regular short-interval probability is $O(1/T_0)$ by the scalar characteristic-function estimate there, the irregular one is at most $2^{-m_*}$ by separated heavy coefficients, and the high moment term is exponentially small in $d_0$ by the independent tail bound. Hence all top weights pass eventually, including an exact empty suffix. This application needs only bounded independence on monomials in the **test**, not in the threshold itself.

For completeness a literal depth-three implementation uses $P_i=\sum_l(2+b_{il})y_l$ for the control mask bits. For each possible level $u$ and each integer data comparison $[A\ge0]$ use the difference
\[
 [C(P_i-u)+A\ge0]-[P_i\ge u+1]=[P_i=u][A\ge0],\qquad C>\max|A| .
 \tag{25}
\]
Use adjacent level differences for constants too. A middle threshold takes the sign of the sum over levels of $[P_i=u]\,(-1)^u(2V_i+1)$, where $V_i$ is the integer biased data sum. The odd shift preserves a data tie under negative parity. Then apply the top threshold. This is the 58W realization with longer windows. The number of votes counts middle gates.

### One advice-free language

For each input length use the first $m$ bits as $x$ and the next $2m$ bits as $y$, ignoring leftovers. Take the same cubic as in 56W and 58W,
\[
             G(x,y)=\sum_{0\le i<j<m}y_{i+j}x_i x_j\pmod 2. \tag{26}
\]
This takes quadratic time by direct evaluation. On any two fixed disjoint $q$-sets $A_0,B_0$ of data positions, pin everything else. Let $h_y$ be binary rank of $(y_{i+j})_{i\in A_0,j\in B_0}$. For each nonzero left selector $v$, its $q$ output forms in the seed are independent because $X^j\sum_{i\in A_0}v_iX^i$ have distinct leading degrees with no wraparound. Counting the left kernel gives $\mathbb E_y2^{q-h_y}=1+(2^q-1)2^{-q}<2$. The pinned target sign has normalized operator norm $2^{-h_y/2}$ by grouping rows with equal characters, since local sign factors do not change singular values. Thus
\[
 \left|\mathbb E (-1)^G P_0\right|
   \le \sqrt{2^{1-q}}\,(C(q+2))^a
 \quad\text{for each private monomial}. \tag{27}
\]
This uses (24) and Cauchy over pins. Sum over each signed surrogate with its unsigned coefficient budget. The resulting correlation is $o(1)$ since $q=\Omega(n^{1/4+\epsilon})$. For the deterministic bank take two fixed linear-size sets in the data pool and read the first before the second, with all other positions pinned for the rank argument only. Loop 5 gives pinned rank $r=2^{o(n)}$ for that same surrogate on every face. Its mean absolute pinned correlation is bounded by $\sqrt{2^{1-q}r}$ times its global $L^2$ norm, using $\|\cdot\|_*\le\sqrt r\|\cdot\|_F$ and Cauchy over pins. The global norm is bounded by the certificate. No distributional hypothesis on a pinned bank is needed.

In both cases take the signed surrogate $1-2Q$ and pay twice the root-mean-square bit error in correlation. This proves uniform error at least $1/2-o(1)$ against each admitted family at every sufficiently large supported length, including the deterministic banks on even lengths. The language is fixed and in $\mathrm P\subseteq\mathrm E^{\mathrm{NP}}$. This proof uses direct correlation, without a general implication from low rank on an unspecified split to CAPP or hardness.

## Reproduction, finite coverage and remaining walls

From this directory run

~~~sh
taskset -c 3 python3 probe_seam59w.py
taskset -c 3 python3 -O probe_seam59w.py
~~~

Both runs on Python 3.14.10 exited successfully with byte-identical output and empty stderr. The probe is 18,917 bytes. The SHA-256 digests below cover source and stdout, respectively.

~~~text
1e3d4cbedf8b6457924cd016221f7aa7994b1f07066c8c3bc558f211fc2623b9
887dddfdf925241282faa817b0683a200b13ab195947ea025d633644244a37d8
~~~

The 227,918 checks are finite identities and regression tests. A separate in-memory AST audit found that every one of 8,322 executed true divisions produced a fraction. The probe pins its ordered trace independently of stdout.

* Weak majority Walsh coefficients, complement frames and recurrence through ten inputs. A three-row conditional trace calculation has initial value 234 and final value 18 at packed assignment 272. It tests individual Gram entries, since conjugation by diagonal signs can preserve the entire trace.
* Cubic deflation in each slot, projection costs, the distinct-index correction per term, centered quadratic contributions, power traces and the full signed truth table. Its squared score sum is 1,639,680. A projected fifth-degree calculation checks Gaussian integration by parts against three test powers, with mixed third-power result 459,408.
* Integrated coefficients and two-grid cumulative masses, ties and boundary cells, exact log ceilings and both degree formulas with the common large factor removed. Additional 58W referee regressions test even and odd Chebyshev endpoint expansions through index 14, including the extra cosine square for even indices, and 20,800 individual homogeneous mask scores at lengths 3, 4, 6 and 7. These last regressions concern inherited formulas, not additional assumptions in (19).
* A labeled three-comparison join checks every entry, both kinds of empty factors, tied values and signed total $-3$. The greedy ceilings are checked against range counts. The cubic is evaluated directly and by shifts, including polarization with overlapping base bits and all 30 ordered disjoint two-set pairs on five data positions. The unused seed bits are suppressed.

From the repository root we ran the mutation tool on the probe with seeds 59, 159 and 259, both at default sample size and with 16 edits per seed and optimized replay. On the final source each expanded sample killed 16/16 by exception in both modes, 48 draws covering 39 distinct sites/edits among 1,429 candidates. Default samples are prefixes of these draws. Separately, 46 targeted single substitutions failed in both modes, including changes to frame signs, first unset index, repeated-index and trace corrections, projected derivatives, even-index expansion, grid and power ceilings, per-mask jump scaling, prefix depth, ties and shifted seed indices. During development we added labeled checks, zero-mass cases, boundary lengths and linear extensions away from signs where multiplication and integer division by a sign had agreed. This sampling is not exhaustive.

The finite tests do not establish the asymptotic theorems. The crucial estimates are the projected comparison (8), the different moment orders in (13)–(17) and the common-input counting in (20). Failing (1) gives no lower bound on CAPP or rank. The proof pays for a well-behaved low-degree frame, a disjoint head and the central majority spectrum. It does not treat arbitrary cuts in the bottom bank, arbitrary dense real bottom weights, or the cubic-size endpoint. The private product argument uses freedom to choose a split per monomial and exact enumeration on each side. It gives no faster general private-program algorithm or stronger relative-error AND obstruction.
