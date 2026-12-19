# Seam 64W · Thresholds on arbitrary banks and a coupled Walsh construction

Stage 1 research manuscript at `9c8cef8`. [Exact finite replay](probe_seam64w.py). Binary logs. All inputs are independent uniform bits. For matrix norms divide an entire function table by the square root of its number of entries. Squared Frobenius error is then mean squared error. All thresholds accept ties. Results below are paper arguments subject to review.

**A.** I get a deterministic $2^{n-n^{\Omega(1)}}$ pair probability algorithm with a computed error certificate. There is **no test on any bottom bank** for the coverage theorem. It works for $n^A$ simultaneous arbitrary halfspaces, including repeated, sparse, constant, nearly parallel, lattice and extremely rare rows. Coverage is for a large family of **typical top vectors**, including independent fair signs, with **every cutoff chosen after seeing the vector**, and a deterministic test for other vectors. The two circuits can share all inputs and even their random weight sources. A separate calculation gives a single approximation on every split and an explicit hard bit for the certified class. I do not obtain the worst-case quantifier on top vectors.

**B.** A cyclic nonlinear permutation with a growing-degree puncture couples the blocks in a symmetric score. Its sign fails to factor across any partition of the letters. For each fixed $\epsilon>0$ an explicit full-support depth-two family has squared error at least $1-\epsilon$ at rank $2^{c_\epsilon\log^2 n/\log\log n}$ on **every** balanced split. The target of the approximation inside this construction is a whole permuted Hadamard matrix. An upper bound at the same scale holds for **all symmetric scores in this model**, charging the exact character count after collecting coefficients. This gives a nonproduct case of the ceiling. Neither unrestricted alternative in B follows. Those alternatives can also hold simultaneously when the two powers in the exponents differ.

The unrestricted comparison point is [Chen, Tal and Wang, Theorem 6.1 and Lemma 3.8](https://eccc.weizmann.ac.il/report/2026/039/download/). The exponent $5/2-\epsilon$ there counts gates. [Nag's symmetric and integer-weight results](https://github.com/devnag/wire4_gate3/blob/main/paper/paper.tex) charge top multiplicity. [63W (1)–(3)](../seam_63w_nonuniform_ltf_and_growing_fiber_l2_rank_tc0/SEAM_REPORT.md) also needs pair coherence and a qualifying cutoff condition. The change below is to measure distances between the **output patterns** of the rows and to use intersections of actual halfspaces to measure changes at each distance. No approximation of a row across a lattice atom is used.

## Loop 1 · Can an arbitrary bank be split at the scale at which a vote moves?

Fix an integer $A\ge1$. Write $h=(h_1,\ldots,h_M)$ for any $M\le n^A$ threshold bits, and $S=w\cdot h$. Allow a fixed tree querying additional arbitrary threshold bits, with at most $T$ leaves. At leaf $l$ return $f=[S\ge t_l]$. One leaf gives the literal circuit in A. A bank of extra rows whose weighted subtotal is known at each leaf can have unbounded independent weights absorbed into the cuts. One can always do this for $\lfloor\log T\rfloor$ additional rows, including adaptive queries. The tree and bank are fixed **before** the weight experiment.

Use a power of two $T$ between $\log^2(n+2)$ and $n^c$ with a sufficiently small absolute $c>0$. Take dyadic powers $1\le\sigma_i\le n^A$ fixed beforehand, including the option $\sigma_i=1$ throughout. Define
\[
 \begin{split}
 D(u,v)^2&=\sum_i \sigma_i^2 [u_i\ne v_i],\\
 S(x)&=\sum_i(\mu_i+\sigma_i g_i) h_i(x),\qquad
 g_i=L^{-1}\sum_{j=1}^{L^2}\xi_{ij},\qquad L=T^{20},\\
 |\mu\cdot(u-v)|&\le T D(u,v) \quad\text{on realized patterns},\qquad
 \xi_{ij}\text{ fair signs with }T^{210}\text{-wise independence}.
 \end{split} \tag{1}
\]
The fixed drift condition, used only to prove coverage, includes zero and $\sum_i(\mu_i/\sigma_i)^2\le T^2$. It also allows arbitrary exact cancellations. Full independence suffices. For a short finite source evaluate a random polynomial of degree below $T^{210}$ at distinct points over a binary field of size at least $ML^2$, taking a fixed nonzero linear functional. Vandermonde interpolation gives the required independence. Rescaling by $L$ gives integer weights at zero drift.

**Claim.** Except on probability $O_A(T^{-2})$ over (1), the deterministic test below passes simultaneously for all choices of the $t_l$. For two passing circuits, the algorithm estimates any joint Boolean predicate, also allowing constantly many input parities, to additive $O(T^{-1/2})$. The time is $2^{n-n^{\Omega(1)}}$. Each passing bit has a single real approximant of squared error $O(1/T)$ and rank at most $(n+1)^{T^{160}+1}$ on every split. This is quasipolynomial for the smallest $T$, subexponential for the full range. No probability law is needed to run the test. Coverage is pointwise in the choice of the two banks and trees. It is uniform over cuts, with no assertion that one draw works for all banks.

Descriptions for algorithms have polynomial bit length. All uses of real weights in existence statements can retain the actual induced truth tables. For the bottoms a real halfspace on a finite Boolean cube has an equivalent integer realization of polynomial bit length. Move the cut to separate strictly, impose unit signed margins, split the variables into nonnegative parts and clear the determinants at a basic feasible point. The bound follows from Hadamard's inequality. The numerical certificate uses the top weights actually supplied. Parameter sizes throughout are asymptotic, with a trivial exact table allowed for bounded lengths.

### A scale partition, with atoms separated first

Work conditionally on any nonempty tree leaf. Denote its pattern law by $P$, and sample $u,v$ independently from it. Use scales $R=1,2,4,\ldots,R_{\max}$ through the first power at least $2\sqrt{\sum\sigma_i^2}$. At the last scale use the empty projection. Otherwise choose a mask of coordinates, pairwise independently, with
\[
     p_i=\min(1,\sigma_i^2/R^2),\qquad
     \Pr[H_R(u)\ne H_R(v)]\le D(u,v)^2/R^2,\qquad
     D(u,v)^2\Pr[H_R(u)=H_R(v)]\le R^2 .                     \tag{2}
\]
Here $H_R$ gives the **entire pattern on the mask**. The first bound is a union bound. For the second, a certainly sampled difference forces separation. Otherwise the number sampled among differences has mean $D^2/R^2$ and variance at most that mean. Apply Chebyshev. The empty projection at the final scale satisfies both bounds by definition. All projection seeds have $O_A(\log n)$ bits via two field coefficients and dyadic cutoffs. The first projection reads every bit.

At each scale enumerate the heavy buckets $B$ of mass $p_B\ge\tau=T^{-8}$. Give each input to its **first** heavy bucket. The projections need not be nested. Thus there are $O_A(\tau^{-1}\log n)$ cells. Scale one handles identical patterns exactly, no matter how large the top jumps are. The remaining cells are called diffuse, even if they contain some small atoms. In each entire heavy bucket choose a realized center $c_B$ with mean squared distance at most the mean pairwise squared distance within that bucket. Find it by exposing the bits of a candidate input in the bucket and minimizing this conditional mean. Each conditional mean is obtained from the individual row marginals on the current prefix and on the original bucket. In particular, using (2),
\[
 \mathbb E_H\sum_{B\ {\rm heavy\ at}\ R}
       \int_B D(u,c_B)^2\,dP(u)
 \le \tau^{-1}\mathbb E_{H,u,v} D(u,v)^2[H_R(u)=H_R(v)]
 \le R^2/\tau .                                                   \tag{3}
\]
We used the factor $1/p_B$ when converting the conditional pair cost to an integral. For $K=T^{10}$ the total expected mass outside $D(u,c_B)\le KR$ at a given scale is at most $T^{-12}$.

Let $A_R$ be the union assigned at scale $R>1$. Put $\beta=T^{-4}$. Then
\[
 \mathbb E_H P^2\{u,v\in A_R,\ D(u,v)\le\beta R\}
                       \le \tau+4\beta^2 .                        \tag{4}
\]
Indeed at the preceding scale both points had light patterns. The sum of squares of all light bucket masses is at most $\tau$. The remaining case of different patterns on a close pair costs $4\beta^2$ by (2), without conditioning on lightness. Equation (4) is **global across buckets at a scale**. Charging a separate square root per bucket would lose the gain.

**Attack.** Even restricting to standard basis rows, a simultaneous tree that makes every surviving row flat must query every coordinate. For the resulting one-coordinate rows deleting a heavy coordinate is the entire operation. A separate problem arises with residue peeling. The uniform laws on $0,\ldots,4$ and $7,\ldots,11$ have the same histograms separately modulo five and seven, and opposite answers at cut five. This is the small ambiguity in [52W Loop 1](../seam_52w_arbitrary_top_weights_past_n52_and_depth3_tc0/SEAM_REPORT.md). The buckets above keep joint labels, including equalities. One cannot multiply their marginal probabilities.


## Loop 2 · Can the final cut chase the mass after seeing the weights?

Write $S(u)=w\cdot u$ also on patterns. For $u\ne v$ and $a\in\mathbb R$,
\[
 \Pr_g\big\{|S(u)-S(v)-a|\le T^{-8}D(u,v)\big\}\le C T^{-8}.
                                                                    \tag{5}
\]
For the centered difference divided by $D$ the squared coefficients of the individual signs sum to one and each coefficient has magnitude at most $1/L$. Under full independence its characteristic function for $|z|\le 2T^8$ has modulus $\le\exp(-z^2/3)$ by the cosine product. Under the indicated limited independence expand the exponential through degree $r-1$ with $r=T^{210}$. All those moments match, and the even moment of order $r$ matches too. By counting pairings it is at most $r^{r/2}$. The two remainders together cost $2(e|z|/\sqrt r)^r$. To bound an interval of radius $a_0=T^{-8}$, majorize its indicator by twice the squared sinc of displacement divided by $a_0$. This is twice the characteristic function of the sum of two uniforms on $[-1/a_0,1/a_0]$ evaluated at displacement. The corresponding density is at most $a_0/2$. Integration proves (5), including atoms and arbitrary deterministic translates.

For $h_0=T^{-12}$ define the worst band on the whole diffuse scale
\[
 b_R=\sup_t P\{u\in A_R,\ |S(u)-t|\le h_0R\},\qquad
 \mathbb E_{g,H} b_R^2\le \tau+4\beta^2+O(T^{-8}).                 \tag{6}
\]
Indeed a pair in the same band differs by at most $2h_0R$. For $D>\beta R$ use (5) with twice its width, covered by two intervals. The projection seeds are independent of the weight experiment. Use (4) on the remaining pairs. This costs $O(T^{-4})$ per scale in mean. All buckets of one leaf share its cutoff. Average conditional probabilities using the original leaf masses. There are $O_A(\log n)\le O_A(T)$ scales, hence $O_A(T^{-3})$ total expected worst band. We did not union bound over exponentially many numerical cuts.

### A second projection to protect high moments

For each assigned diffuse cell use an independent clipping experiment. In one trial sample coordinates pairwise independently at rates $\min(1,\sigma_i^2/(16K^2R^2))$ and test equality to the center on every sampled bit. Keep the input if a strict majority of $q=T^{210}+1$ independent trials pass. Each trial passes with probability $\ge15/16$ when $D(u,c_B)\le KR$. It passes with probability $\le1/4$ for $D>8KR$ by (2). Thus each classification error outside the intervening annulus is $\le e^{-\Omega(q)}$ by the binomial tail. This test is a disjunction over winning sets of conjunctions of halfspaces. Its size $2^{O(q)}\operatorname{poly}(n)$ is charged. On the rejected region set surrogate $Q=0$ with pointwise error charge $E=1$. Scale-one cells use the exact decision with $E=0$. The overall expected rejected mass is $O_A(T^{-11})$ by (3).

Put $k=T^{100}+1$ odd, $B_0=T^{75}$. On the retained diffuse region use
\[
 Z=(S(u)-S(c_B))/R,\quad t=(t_l-S(c_B))/R,\qquad
 \mathbb E_{g,H,\mathrm{clip},x} [\mathrm{retained\ diffuse}]
                 (16Z/B_0)^{4k}\le T^{-100}.                       \tag{7}
\]
On $D\le8KR$ the $4k$ norm over $g$ is at most $8K(T+\sqrt{4k})=O(T^{60})$ by (1) and moment matching. On the remaining points it is at most $n^{O_A(1)}$, and their probability of retention is exponentially small in $q\gg k\log n$. This proves (7), taking the indicators inside the expectation. This second test matters. An inverse polynomial mass of points of polynomial magnitude can invalidate a growing moment after the first partition alone.

### Explicit polynomial on each retained cell

Let $C_k(\cos u)=\cos(ku)$ and let $H(z)$ be the integral from $-1$ to $z$ of $(C_k(v)/v)^2$ divided by its integral over $[-1,1]$. The removable zero is canceled. On the unit interval in absolute value this gives a monotone step in $[0,1]$. The denominator is at least $k/4$ by $|C_k(v)/v|\ge k/2$ for $|v|\le1/(2k)$. On the positive side the missed mass is bounded by $4/(kz)$ since the remaining unnormalized tail is at most $1/z$. In fact the denominator is at least $k/2$ by $|\sin u|\ge |u|/\sqrt2$ for $|u|\le 0.6$ and $k\arcsin(1/(2k))\le0.6$. Thus we use $2/(kz)$. By reflection the negative side has the same bound. This polynomial is increasing on the entire line. If $|t|\le B_0/2$, set
\[
 \begin{split}
 q_t(z)&=H((z-t)/(2B_0)),\qquad Q=q_t(Z),\\
 E&=q_t(Z+2h_0)-q_t(Z-2h_0)+4B_0/(k h_0)+(16Z/B_0)^{2k}.
 \end{split}                                                       \tag{8}
\]
For $|t|>B_0/2$ set $Q=[t<0]$ and $E=(2Z/B_0)^{2k}$.

In all cases $|Q-f|\le E$ pointwise. On $|Z|\le B_0$ and an interior cut, the shifted arguments stay in the unit interval. On the accepting side the upper shift is within the stated tail allowance of one, and on the rejecting side the lower shift is within it of zero. At $|Z-t|>h_0$ the *unshifted* error is small, but the charge itself might still be large. For bounding the charge use $|Z-t|>3h_0$ and apply the tail estimate to both shifted evaluations. On $|Z|>B_0$ one has $1+|q_t(Z)|\le(16|Z|/B_0)^{2k}$. Indeed the coefficient absolute sum of $C_k$ is at most $3^k$ by its recurrence, division by $v$ only shifts coefficients, and the integrals and normalization cost at most $1+8\cdot9^k$ times $\max(1,|Z|/B_0)^{2k}$. The same bound applies to the shifted values there since $|Z-t\pm2h_0|/(2B_0)\le |Z|/B_0$. For an exterior cut, a wrong constant entails $|Z|\ge B_0/2$. Combining (6) with three neighboring bands, (7), and $4B_0/(k h_0)=O(T^{-13})$ yields
\[
       \mathbb E_{g,H,\mathrm{clip}}\sup_{(t_l)}
                           \mathbb E_x E^2=O_A(T^{-3}).            \tag{9}
\]
The high-moment bound does not depend on the cuts. The cost of the shifted band in (9) was taken before optimizing any cutoff.

## Loop 3 · A deterministic test, a single low-rank approximant and a hard bit

The following noise argument controls the actual decision in (1). It also explains why very small clusters can be used despite arbitrarily many bottom rows. Let $x'$ flip each bit of $x$ independently at rate $\rho=T^{-160}$. By [Kane, Corollary 4](https://arxiv.org/pdf/1309.2987#page=2), disagreement of a conjunction of $m$ halfspaces is $O(\sqrt{\rho\log(2m)})$. Use complements as needed, duplicating a single conjunct for the bound with $m=1$. An empty conjunction is constant. To keep both endpoints in the same tree leaf and assigned bucket it suffices to preserve the tree queries and **all heavy-bucket membership tests**, without testing any clipping decisions. For a fixed preliminary partition the total number of these tests is $O_A(T^{10})$. Charge either endpoint outside the $KR$ bound by (3), unconditionally. Within a scale-one bucket there is no change.

For a fixed diffuse cell take any two patterns $u,v$ within $KR$ of the same center $c$. Independently sample a reference mask at rates $\min(1,\sigma_i^2/(4K^2R^2))$. Let $J$ test agreement with $c$ on the mask. Then
\[
   \Pr_J[J(u)\ne J(v)]\ \ge\ D(u,v)^2/(8K^2R^2).                  \tag{10}
\]
On the union of the two sets of differences from $c$ the sum of the rates is at most $1/2$. Each differing coordinate can be selected alone in this union with probability at least half its rate. These disjoint events force disagreement because the letters are bits. Integrating (10) on the event of both endpoints in the good part of the cell, then dropping that event on the right-hand test of disagreement, bounds the integrated $D^2/R^2$ by $O(K^2\sqrt{\rho\log(2M+2)})$ **per cell**. Kane is applied on the original cube. No conditional product measure on a cell is presumed.

By (1) the second moment over $g$ of the score change is at most $(1+T^2)D^2$. If the first endpoint lies outside the band, a change in the decision inside a cell requires a displacement of at least $h_0R$. Consequently
\[
 \mathbb E_g\sup_{(t_l)}\Pr_{x,x'}[f(x)\ne f(x')]
 \le O_A\left(T^{-3}+T^{10}(1+T^2)K^2 h_0^{-2}
                             \sqrt{\rho\log(2M+2)}\right)
 =O_A(T^{-3}).                                                     \tag{11}
\]
Here the probability is over the coupled pair. The left side does not involve the projection seeds, so we may average the bound over those seeds. The supremum is legitimate because the displacement event is independent of the cuts and (6) already took the supremum. By the Walsh eigenvalues $(1-2\rho)^j$ for this noise, the mass of $f$ above $d=T^{160}$ is at most a constant times (11) in expected worst-cut error.

### Implementing the test

For *any* supplied rational top vector and cuts, minimize over the enumerated projection and clipping seeds the rational quantity
\[
 \mathcal C=\mathbb E E^2+\mathbb E Q^2-
               \sum_{|I|\le d}(\mathbb E Q\chi_I)^2 .
 \qquad \text{Pass if }\mathcal C\le T^{-1}.                       \tag{12}
\]
The last two terms are exactly the high-degree squared norm of $Q$. Its upper bound is twice that for $f$ plus $2\mathbb E E^2$. By (9) and (11) the expectation over $g$ of the supremum over all cut vectors of the **minimum** in (12) is $O_A(T^{-3})$, by bounding the minimum by the seed mean. Markov proves the advertised simultaneous coverage. For CAPP alone we can omit the high-degree test. This distinction matters for parity.

Use [Williams, Theorem 1.2](https://theoryofcomputing.org/articles/v014a017/v014a017.pdf#page=3), exact counting for fixed-depth $\mathrm{ACC}\circ\mathrm{THR}$ of size $2^{n^\delta}$ in time $2^{n-n^\delta}$ for some fixed $\delta>0$. Modulus two suffices. Heavy prefixes are found by extending each surviving prefix by each possible next bit, retaining those meeting the mass threshold. At most $1/\tau$ survive at any step. The associated counts and the center search use conjunctions, with all original input variables retained even when a prefix is fixed by literals. An assigned cell is its test and the negations of earlier heavy tests, intersected with a leaf path. The clipping DNF adds bounded depth. Expanding (8), its squares and the Walsh tests leaves counts of these predicates intersected with conjunctions of row outputs and possibly a parity. Pair terms use two sets of such predicates. The polynomial coefficients are outside the Boolean counts. No approximate Boolean arithmetic is required for real scores.

There are $O_A(T^{10})$ cells, and we may enumerate a separate clipping seed per cell **jointly**, at most $2^{O_A(T^{220}\log n)}$ possibilities including the original masks. Arithmetic and number of summands for a fixed choice, including the Fourier sums, fit $2^{O_A(T^{161}\log n)}\operatorname{poly}(n)$ in addition to writing the clipping formulas. Use the Chebyshev recurrence and a common denominator per polynomial and per input list. Even the product of all denominators within an expansion has bit length bounded by its list size times a polynomial in the individual lengths. Take $c<\min(\delta/500,1/500)$, shrinking $\delta$ for the largest fixed counting depth. This absorbs all the searches, list arithmetic and constructions, leaving $2^{n-\Omega(n^\delta)}$ time. The only enumeration of seeds for (1) would be to generate examples. It is unnecessary for the algorithm. Empty banks are constant on leaves and require no projections.


For a predicate of two bits use its multilinear extension, with input parities kept exact as disjoint cases. Linear and mixed coefficients are bounded by one and two respectively. For $e_i=\sqrt{\mathbb E E_i^2}$, Cauchy gives
\[
 |\mathbb E F(Q_1,Q_2)-\mathbb E F(f_1,f_2)|
                \le 3(e_1+e_2)+2e_1e_2.                           \tag{13}
\]
The same estimate holds for coefficients depending on the parity bits. The mixed term is computed on the **joint** law. Identical fair outputs disagree with probability zero while independent copies disagree with probability one half. The selected seeds only specify deterministic functions.

### Fair signs alone suffice at bounded relative scales

There is a second coverage theorem for the same deterministic method. Take $1\le\sigma_i\le T$ in (1) and **one fair sign per row**, so $g_i=\xi_i$, even allowing the same finite independence degree. This includes exactly uniform random signs at the top with no added noise. The drift bound and the adaptive cutoff conclusion are unchanged. For this version modify the construction at scales $1<R\le T^{13}$.

On such a cell enumerate every pattern within $D\le KR$ of the center. This takes at most $(M+1)^{1+T^{46}}$ entries since every differing bit costs at least one in squared distance. Its output is known exactly for each such pattern, including ties. Recognize each by a conjunction of literals of the actual bottom gates. Use $Q=0,E=1$ outside this list, with expected cost bounded by (3). This lookup fits the counting depth and size by a disjunction. For the noise argument, on the good part of the same cell it is enough that **any** pattern change has probability at most the integrated $D^2$, since $D\ge1$ on distinct patterns. By (10) the sum of these costs is at most
\[
 O_A\left(T^{10}K^2 T^{26}\sqrt{\rho\log(2M+2)}\right)=O_A(T^{-3}).
 \tag{13a}
\]
For $R>T^{13}$ and $D>\beta R$ the largest normalized coefficient is $\le T/D<T^{-8}$. The proof of (5) on these pairs works with the sinc radius enlarged to $4T^{-8}$, keeping every argument of a cosine at most $1/2$ in absolute value and preserving the bound $O(T^{-8})$. This is sufficient for (6). The moment bound (7) did not use small individual coefficients. This proves the second assertion. The small-scale lookup is essential to this proof, since for a one-bit difference the probability of matching one of its two possible signed displacements is $1/2$.

For an implementation covering both ensembles one can take the better certificate among the original algorithm and this lookup variant where applicable. The latter also permits arbitrary positive **integer** scales up to $T$ by rounding the metric scales up to dyadic powers and retaining the true scales in the score. The two distances are then within a factor two, which doubles the width needed in (5) and only changes absolute constants. Equivalently run the sinc estimate at radius $8T^{-8}$. This does not require rounding any gate or any top comparison.

### Consequence and obstruction

Projecting $Q$ to Walsh degrees through $d$ costs rank at most $\sum_{j\le d}\binom nj$, since each character is a product across every split. Squared error against $f$ is at most $2\mathcal C$. For completeness let $m=\lfloor n/3\rfloor$ and on $m$ data bits and $2m$ seed bits use the bit from [63W (34)](../seam_63w_nonuniform_ltf_and_growing_fiber_l2_rank_tc0/SEAM_REPORT.md)
\[
 G(x,y)=\sum_{0\le i<j<m}y_{i+j}x_i x_j\bmod 2,\qquad
 \mathbb E_y\,2^{q_0-r_y}=2-2^{-q_0}.                             \tag{14}
\]
Here $r_y$ is the binary rank of $(y_{i+j})_{i\in U,j\in V}$ for any disjoint $q_0$-sets of data positions. Each nonzero left selector produces independent forms indexed by $j$ since the corresponding shifts of its nonzero polynomial have distinct leading degrees. Summing its kernel probability gives (14). With all other bits fixed, removing local signs leaves a character matrix whose equal rows have multiplicity $2^{q_0-r_y}$ and whose different rows are orthogonal. The normalized operator norm is $2^{-r_y/2}$. Thus a rank-$b$ approximant with overall bounded second norm has correlation $O(\sqrt{b\,2^{-q_0}})$ by nuclear duality and Cauchy over the pins. Take $q_0=\lfloor m/2\rfloor$ and use one fixed split and the signed projection $1-2Q_{\le d}$. The uniform error against $G$ is $\ge1/2-O(T^{-1/2})$ for **every passing circuit**. The bit lies in $\mathbf P\subseteq\mathbf E^{\mathbf{NP}}$ without advice.

This is a genuine restriction. With $h_j=[|x|\ge j]$ one has the exact score $1+2\sum_{j=1}^n(-1)^jh_j=(-1)^{|x|}$. The zero-cut bit has high-degree mass $1/4$ when $d<n$, so (12) must fail eventually for every choice of seeds. This example has rank one in sign convention and is trivial for CAPP. It refutes *universal Walsh truncation*, not low rank or general pair CAPP. At a different extreme duplicated rows can cancel to any desired precision, so the size of a top coefficient need not control the scale of the surviving signal. A random perturbation cannot simply be turned down to preserve every threshold decision while retaining (1). The unrestricted XOR premise of the cited lower-bound transfer remains unproved.

## Loop 4 · Does the growing-degree puncture survive an exact Walsh lift?

Here is the test of [63X, Loops 1–2](../seam_63x_polyk_split_growing_deg_and_uncapped_formula_ac0p/SEAM_REPORT.md) in the growing fibers of [63W, Loop 4](../seam_63w_nonuniform_ltf_and_growing_fiber_l2_rank_tc0/SEAM_REPORT.md). A translate in characteristic two keeps the linear part. For a $b$-bit prefix let $\delta(z)=[z=0]=\prod_j(1+z_j)$ over $\mathbb F_2$. At the puncture the full alternating test of $(-1)^{\delta(z)}$ is $-2$, while on the punctured support the sign is identically one. This is a useful warning about the diagonal. In the notation of 63X on $b+1$ bits, $l_u=\delta_{u0}-\delta_{u1}$ (here the subscripts denote point masses), and
\[
 J=\sum_u(-1)^{|u|}l_u\otimes l_u,\qquad
 G_* =2^{-b}\sum_{u,h}(-1)^{|u|}l_u\otimes\delta_{(u+h)1}.
                                                                    \tag{15}
\]
The marginals of $J$ vanish and $J(0,0)=1$. Those of $G_*$ are the full alternating measure and zero, with no mass on the second null site. Dropping $J$ in a square would change the double null entry. For a complete cube here we can compute the entire spectrum and avoid estimating a signed sum by its punctured density.

Use $m\ge 2$ blocks, $d\ge3$ bits per vector, $b=d-1$ and $s=2^d$. Write $u_i=(p_i,z_i)$ with $b$ low bits and one high bit, indices cyclically ordered. On the left let
\[
 U_i(u)=(p_i,z_i+\delta(p_{i+1})),\qquad
 Y_i=(-1)^{a_i+b_i+U_i(u)\cdot v_i},\qquad
 H(u,v)=(-1)^{U(u)\cdot v}.                                       \tag{16}
\]
Here $a_i,b_i$ are independent left and right tags, and all feature bits on both sides are initially independent and fair. This phase has degree $d$ over $\mathbb F_2$. The simultaneous shifts form an involution because every controlling prefix is unchanged. The letters are independent fair signs, even conditionally on all the vectors. Neighboring input blocks already interact before taking the outer score.

On the whole matrix, summing over $v$ first gives
\[
 \widehat H(\alpha,\beta)=s^{-m}(-1)^{\alpha\cdot U^{-1}(\beta)},
 \qquad HH^\top=s^m I .                                            \tag{17}
\]
This is the ordinary product probability Fourier transform on the two pools. Thus all normalized singular values are $s^{-m/2}$. For a singular map, equal rows would have to be grouped instead. Merely knowing the degree gives no bound, as the zero map or a many-to-one map with a common high-degree output shows.

**Exact cost of a boundary.** For a set $S$ let $j=|S|$ and $e(S)=|\{i\in S:i+1\notin S\}|$. The character count of the product of its letters, after collecting equal characters, is
\[
            s^{2j}\left(\frac{1+2^b}{2}\right)^{e(S)} .            \tag{18}
\]
There are $s^j$ possible right vector frequencies, zero off the active blocks. For each, the active $U_i$ are fixed by the sum over $v$. Their low prefixes are fixed. Each active high bit is now fixed or depends on the null test of a distinct outside prefix. Left frequencies on active low bits are free. For an internal edge both choices of active high frequency give a single nonzero contribution each. For a boundary edge the zero high frequency forces outside frequency zero, while the one high frequency gives all $2^b$ outside low frequencies. Indeed the null-test sign has transform $1-2^{1-b}$ at zero and $-2^{1-b}$ elsewhere. All unused high frequencies vanish. Multiplication gives (18). At $d=2$ the zero term of the null-test sign vanishes and the multiplier becomes one. With $d=3$, one active block in a two-block cycle has **160** terms, despite its uncoupled count of 64. The probe checks this by direct transformation. Tag frequencies distinguish all sets $S$. Within one set there are exactly $s^j$ distinct orthogonal rows up to the local tags, with equal multiplicities, by bijectivity. Counting unsigned coefficients would miss this distinction between support and singular values.


## Loop 5 · A single central oscillation on every balanced split

Fix rational $0<\epsilon<1$. Write $\lambda=\lceil\log(n+2)\rceil$ and $D_0=\lceil\log\lambda\rceil$. Choose an integer $C$ so large that $1/C\le\epsilon/8$. Use
\[
 a=\left\lfloor\frac{\lambda}{256 C D_0}\right\rfloor,\quad
 m=2a^2,\qquad d=D_0,\qquad
 l=a^2-Ca,\quad r=a^2+Ca,\qquad
 P(t)=(-1)^r\prod_{j=l}^{r-1}(2t-2j-1).                           \tag{19}
\]
We work at sufficiently large lengths, so $0<l<r<m$. Take $t$ to be the number of negative letters of (16). The score is the one symmetric polynomial $P(t)$, with no ties. Its sign is $(-1)^t$ on $[l,r]$ and is constant on either remaining tail, agreeing with the adjacent endpoint. Across any nontrivial partition of the letters choose one variable on each side, setting exactly $l-1$ other letters negative. The four signs have nonzero determinant as $\operatorname{sgn}P(l-1)\operatorname{sgn}P(l+1)=-1$. This rules out any factorization on disjoint letter blocks. There is of course a factorization as **overlapping** linear forms in the same count.

The product of all letters $F_*$ is $H$ times local tag signs. The sign $F_0=\operatorname{sgn} P(t)$ has
\[
 \|F_0-F_*\|_2^2
 =4\cdot 2^{-m}\!\!\sum_{\substack{j<l,\ l-j\ {\rm odd}\\
                   \text{or }j>r,\ j-r\ {\rm odd}}}\!\!\binom mj
 \le 4\Pr[|t-a^2|>Ca]\le 4/C^2.                                   \tag{20}
\]
The last inequality uses variance $m/4$. The target has $s^m$ equal nonzero singular values on the feature split, including the normalization for the duplicated tagged rows and columns.

### Polynomial size with score equality

A local letter is a function of at most $3d+2$ bits. Its exact character expansion can be computed by a truth table with absolute coefficient sum at most $2^{3d+2}$ and denominators dividing that same number. Since $2t=m-\sum_i Y_i$, expanding (19) needs at most $(1+m2^{3d+2})^{2Ca}$ terms before merging. Its log is at most $(2Ca)(5D_0+5)<\lambda/8$ eventually. The product of the denominators and the expanded absolute sums are bounded by $2^{O(Ca(d+\log m))}=\operatorname{poly}(n)$. In particular a common clearing factor $L_0=2^{(3d+2)2Ca}$ suffices, and the cleared coefficients are polynomial in magnitude. We use one integer score after this expansion.

Realize the $m(d+1)$ binary features in each pool by even linear masks on its $N=\lfloor n/2\rfloor$ or $\lceil n/2\rceil$ bits. Here are the needed parameters of the array of [58W Loop 5](../seam_58w_walsh_peeled_correlated_ltf_and_depth2_l2_rank_tc0/SEAM_REPORT.md). Use the binary field of order $Q_0=2^{\lfloor(\log N)/4\rfloor}$ and columns indexed by pairs $z,v$ in the field. Row $j$, starting at zero, has entry the binary dot product of $v$ and $z^j$ in a polynomial basis, taking $z^0=1$. Repeat all columns $2\lfloor N/(2Q_0^2)\rfloor$ times, padding with zeros. Every nonzero combination has absolute character bias $\le m(d+1)/Q_0+2Q_0^2/N=o(1)$ by averaging over $v$ and counting roots of a nonzero polynomial. This implies surjectivity and hence the exact feature law for (20). Fields at these sizes can be built by trial division of candidate irreducible polynomials in polynomial time.

For an even physical mask $b$, put $g(t)=(-1)^{\lfloor t/2\rfloor}$. There is exact equality
\[
 g(|b|)\bigg(1+\sum_{j=1}^n(g(j)-g(j-1))[|x\oplus b|\ge j]\bigg)
       =g(|b|)g(|x\oplus b|)=g(|x|)(-1)^{b\cdot x}.                 \tag{21}
\]
Use $|x\oplus b|=|x|+|b|-2|x\cap b|$. Each comparison has full support and coefficients in $\{1,-1\}$ after moving the constant to its cut. Include the initial constants in the top affine score. Multiplication by the cleared coefficients and summation in (21) gives **exactly** $g(|x|)L_0P(t)$ before thresholding. The number of comparisons is eventually below $n^2$. The output sign is $F=g(|x|)F_0$. This is a threshold of signed majorities with varying integer cuts. The common multiplier has rank at most two by $g(i+j)=g(i)g(j)(-1)^{(i\bmod 2)(j\bmod 2)}$.

### After physical splitting

On a subset of at least $\gamma N$ columns, restriction on frequency labels has kernel of size $\le 2/\gamma$ for fixed $\gamma>0$ eventually. Indeed the fraction of columns annihilating this kernel is at least $\gamma$ and at most the reciprocal kernel size plus the above bias, by averaging the characters in the kernel. Given any split with both sides at least $\eta n$ for fixed $0<\eta\le1/2$, orient the pools to leave $\ge\eta n/3$ bits of one pool on the left and $\ge\eta n/3$ of the other on the right. Each side has at least one qualifying pool. If both could choose only the same one, the other pool would have size below $2\eta n/3$, impossible.

Pin all other positions. On this rectangle the two Walsh frequency maps merge at most $O_\eta(1)$ source labels per target label. Each summation map has norm at most the square root of its largest fiber, since distinct rows have disjoint supports. The pins give diagonal signs. The normalized operator norm of $F_*$ is therefore at most $C_\eta s^{-m/2}$ on each rectangle by (17), with the local tags included. This holds globally by summing bilinear forms over the pin slices, dividing by the square root of the product of the numbers of slices and applying Cauchy. Only the **global** error (20) is needed.

For a rank-$b_*$ approximant untwist by the same sign, preserving error and costing at most a factor two in rank. Orthogonal projection onto its column space can capture at most $2b_* C_\eta^2s^{-m}$ of the squared mass of $F_*$. Hence
\[
 \mathrm{RMS}\ \ge\
   \sqrt{\max(0,1-2b_* C_\eta^2 s^{-m})}-2/C .                    \tag{22}
\]
For example $b_*\le2^{md/2}$ gives squared error at least $1-\epsilon$ eventually. This realizes the stated exponent, since $md=\Theta_\epsilon(\log^2 n/\log\log n)$. Any one of these circuits also has a trivial upper bound $2^{O(md)}$ by expanding the feature truth table. The dependence of the construction on $\epsilon$ in this fixed-exponent statement is intentional.

## Loop 6 · Does collecting all symmetric terms remove the ceiling?

Keep (16), allowing arbitrary $m\ge2,d\ge 3$ and onto binary maps of independent uniform physical inputs as above. Consider **any real symmetric score** $p(Y)$, allowing a free choice of its value on each count, with the weak threshold at zero. Assume the exact collected character expansion of the score on the physical inputs before twisting has at most $2^B$ nonzero terms, $B\ge2$. No budget on a particular multiplication algorithm is assumed. We show that for fixed squared error $\zeta>0$ the sign has a simultaneous approximant of rank
\[
                    2^{O_\zeta(B^2/\log B)} .                     \tag{23}
\]
A final twist as in (21) costs a factor two when the score has no ties, or when the output sign itself is multiplied. At ties a pre-threshold sign change need not multiply the output sign.

Write the symmetric score in the Walsh basis of the signs, and let $k$ be its highest active degree. Handle a constant or zero score directly. Every subset of size $k$ has the same nonzero coefficient. Tags prevent collisions between different sets, even after the physical pullback since surjectivity gives injectivity on characters. By (18),
\[
         B\ \ge\ \log\binom mk+2dk\
            \ge k(\log(m/k)+2d).                                  \tag{24}
\]
This lower bound on the actual representation is the reason to calculate the boundary cost. Treating the coupled factor as an independent two-pool Walsh block could underestimate its size.

At a given number $t$ of negatives, the level-$j$ sum of the characters of the letters is $\sum_{i=0}^j(-1)^i\binom ti\binom{m-t}{j-i}$, a polynomial of degree at most $j$ in $t$. Thus the sign can change across at most $k$ adjacent layer boundaries. Shift the polynomial by an arbitrarily small positive constant to remove all integer ties while preserving the weak decision, then count real roots. The function is a constant plus a sum of at most $k$ jumps of magnitude two at ordinary count thresholds.

For the Boolean sign draw a subset under its squared Walsh coefficients in the independent letters and call its degree $J_0$. Flip each letter with probability $1/a$ for any integer $a\ge2$. A single threshold changes with probability at most $1/\sqrt a$. To see this, color letters independently in $a$ bins, multiply each bin by an independent fair sign and flip one uniformly chosen bin sign. Conditional on colors and original letters the gate is a halfspace on $a$ signs, of total influence at most $\sqrt a$ by orienting signs, summing first Fourier coefficients and applying Cauchy. The randomized starting string is uniform independently of the colors and chosen bin, so the flips have the required independent law. A union bound over the boundaries gives
\[
  \tfrac12\mathbb E\!\left[1-(1-2/a)^{J_0}\right]\le k/\sqrt a,
            \qquad\Pr[J_0\ge a]\le O(k/\sqrt a).                   \tag{25}
\]
Keep degrees through $D=\min(m,\lceil C_\zeta k^2\rceil)$ for a sufficiently large constant. This loses at most $\zeta$ squared mass, by orthogonality before the onto pullback. The log of the expanded character count is $O(D(d+\log(em/D)))$ by the local truth table bound in Loop 5 and $\sum_{j\le D}\binom mj\le(em/D)^D$. Each physical character has rank one on every split. If $k\le B/\log B$, (24) and $D\ge k$ make the exponent $O_\zeta(k B)$. Otherwise $d+\log(m/k)\le O(\log B)$. In this second case, if $m\le B^2/\log^2 B$ use the entire feature table at cost $O(md)$ in the exponent. If $m>B^2/\log^2 B$, $k\le B$ implies $\log(m/k)\ge\frac12\log B$ eventually, hence $k\le2B/\log B$ and the first calculation applies. This proves (23).

**Last attack.** The cost premise is automatic for the explicit compiler of Loop 5 but it does not follow from polynomially many bottom comparisons. A single signed majority already has exponentially many nonzero Walsh terms. A nonsymmetric score can avoid the binomial multiplicity in (24). Removing the tags can also destroy the separation of the supports. Thus (23) is a ceiling for the coupled symmetric construction, not for unrestricted threshold circuits. The diagonal test transfers an exact nonlinear permutation and a count of the extra boundary frequencies. The estimate on a punctured law from 63X alone would not control an operator norm on the complete cube.

### Replay and audit

From the repository root use

~~~sh
d=rhofloor/sketches/blueprints/seam_64w_moonshot_unrestricted_thr_capp_and_nonproduct_d2_rank
taskset -c 3 python3 "$d/probe_seam64w.py"
taskset -c 3 python3 -O "$d/probe_seam64w.py"
taskset -c 3 ./tools/mutate "$d/probe_seam64w.py" --seed 64 --limit 10 --check-opt --data-checks
taskset -c 3 ./tools/mutate "$d/probe_seam64w.py" --seed 64 --limit 10 --check-opt
~~~

Data checks replace the source mutation mode. The final runs gave **15/15 TARGETED** and **10/10 KILLED_EXC** among 1,895 candidates, respectively, in both modes. Both baselines had stdout SHA-256

~~~text
6c631cdb34e68f54244a0d49cdf5375808d586770188dd1a7486790c5585bd1d
~~~

I also replayed all nine earlier surviving changes individually in memory after revising the tests. Both modes rejected all nine with explicit arithmetic errors. They covered a shifted endpoint, XOR instead of idempotent padding, the exterior charge exponent, swapping the two jump implementations, two changes to Walsh input fixtures, a missing radius square, one heavy coefficient and the length of a damaged permutation. For the two jump implementations the values agree identically, so the test now checks the actual firing indices. Padding an already padded mask is the extra case that distinguishes OR from XOR.

The finite checks enumerate the joint event law with tails $(16,9,5,1,1,0)$ in counts and exhibit positive cross-color dependence. They compare weighted mask disagreements, conditional center prices, first heavy cells, adversarial moving bands, signed moment histograms, Chebyshev coefficients and integrated steps, both exterior and interior charges, exact Walsh strides, null-site diagonals, support counts and the assembled signed score in both orientations. In (14) the split $U=(0,2,5),V=(1,3,4)$ gives rank counts $(8,88,576,352)$ over 1,024 seeds. Exhaustive kernels, local-sign removal and the multiplicities and orthogonality of the resulting columns are checked independently of elimination. These examples test algebraic identities. They do not implement the asymptotic counting oracle or prove the coverage estimates.
