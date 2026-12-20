# Seam 69F · Row parities and the exact cost of a wire cover

Stage 1, base `f540191`, CPU 6. [Standalone exact checks](probe_seam69f.py). Binary logarithms, $N=2^k$. Results below are paper arguments for review.

* **Composition.** A sign on $n$ rows with all its energy on full row support needs at least $n^2$ De Morgan leaves. Equality holds precisely for signed parity of one bit per row with $n$ a power of two. More generally the [68F](../seam_68f_cat0_tensor_comp_and_uncapped_b2/SEAM_REPORT.md) bound $m+(3-\delta)k/4-O(\sqrt k)$ survives two kinds of high-degree terms. The first allows $2^{O(\sqrt k)}$ distinct high row-parity patterns **per cell**, with unboundedly many Walsh coefficients per pattern. The second allows a high-distance linear syndrome with exponentially many values, subject to the frozen tests in Loop 3. These are structural hypotheses. Both extensions rely on the paper estimates of 68F, beyond the finite lemmas formalized in 67L-F. The unrestricted coefficient here remains $2/3$.
* **Full binary basis.** With precisely the envelope rules of 68F, the minimum total charge for a flip equals the minimum cost of covering its name fiber by $Q$ admissible tests. It depends on the number of pieces and the tests available, **independently of the gates and tree**. For a typical balanced table, at $Q=\Theta(kN/S)$, with a fixed decoder supporting the slab codes in Loop 5, the optimum per flip is $(1+o(1))2^{-b}$ for zero or vanishing exceptional mass, uniformly for $1\le b\le h/2$. Thus the optimum average budget is $(1+o(1))N2^{-b}/Q$. The proof gives a staircase of matching bounds at other cut sizes. There is no resulting unrestricted $\omega(N^2/\log N)$ lower bound.
* **STOP: `68N.llayer713 → 68F.llayerwire`.** The dyadic prices are feasible. The same slab tests refine across all four scales and keep the same total cost. A numerical countermodel at the Nečiporuk scale satisfies all four price rows and the wire inequalities. It makes no claim about the existence of a selector formula of that size.

## Loop 1 · Equality in the full row energy obstruction

On $n\ge1$ independent uniform $k$-bit rows let $F$ be a sign. Call it pure here if $\mathbb E_{X_i}F=0$ for every $i$ with every other row fixed. Equivalently every nonzero Walsh coefficient touches all $n$ rows. This is exactly equality in the ordered-resampling energy upper bound $2^a(n)_a$ at any one order $1\le a\le n$. Indeed a character on row support $S$ contributes $2^a(|S|)_a$ times its squared coefficient, with cross terms zero by orthogonality. In particular an approximant of row degree below $n$ has uniform error at least one against the sign, by pairing with $F$.

**Equality theorem.** Write $L$ for the number of leaves of a De Morgan formula computing the corresponding bit. Let $I$ be total ordinary bit influence. Parseval gives
$$
 I=\sum_u |u|\widehat F(u)^2\ge n,\qquad I^2\le L.             \tag{1}
$$
Here $|u|$ counts bits. For the second inequality, take all positive inputs $A$ and negative inputs $B$. The formula partitions $A\times B$ into at most $L$ rectangles by descending at a true child chosen by the positive player at OR, and a false child chosen by the negative player at AND. Negations are at leaves. In a leaf rectangle $A_j\times B_j$, distance-one edges form a matching in its literal direction. Hence
$$
 2^{kn-1} I\le\sum_j\sqrt{|A_j||B_j|}\le\sqrt{L|A||B|}.
$$
Purity gives balance. The same last bound on $I$ holds without balance by AM–GM.

If $L=n^2$, all frequencies use exactly one bit per row. For each setting of other rows the function on row $i$ is a homogeneous linear form in the bit signs, taking only values $\pm1$. Squaring forces every pairwise coefficient product to vanish. There is a unique sensitive bit in that row. Complementing any whole row negates $F$, so this sensitive direction is constant on each orbit of the $n$ whole-row complements.

Restrict to **any** such orbit. Syntactically each literal becomes a literal of the row toggle, up to a fixed sign. The formula computes parity or its complement on the toggles. Equality in both matching bounds on the orbit forces every one of the $n^2$ leaves to have two nonempty sides of equal size $2^{n-1}/n$. Thus $n$ divides $2^{n-1}$. This alone does not specify the physical bit. To see that, use the same deterministic descent (e.g. first eligible child) on the full cube and each orbit. The latter rectangles are the intersections of the former with the orbit square. Equality on the **full cube** makes every positive endpoint of a leaf rectangle incident there to a sensitive edge in its actual bit direction. Every orbit contains such an endpoint for every leaf. Consequently each row's leaves all name the same bit, fixed across all orbits. This proves necessity. Conversely balanced binary XOR recursion with complements pushed to the leaves uses exactly $n^2$ leaves when $n$ is a power of two.

A quantitative remnant, with $\tau_i$ complementing row $i$, is
$$
 \sum_i\|(F+F\circ\tau_i)/2\|_2^2
 \le I-n\le\sqrt L-n.                                           \tag{2}
$$
Each even row count on a supported character costs at least one extra bit. This is a mean-square estimate. It does not supply the uniform error used below. The theorem assumes exact full-support saturation and exact formula size. Large approximate degree alone gives neither assumption. The finite enumeration finds 90 pure two-by-two-bit signs, 16 with $I=2$, and exactly eight realizable in four leaves. This checks the need for the second equality argument.

## Loop 2 · Remove high row-parity patterns by averaging translations

Use [66F, Loops 1–4](../seam_66f_closing_twothirds_universal_comp_and_b2_past_privacy/SEAM_REPORT.md) and [68F, Loops 2–3](../seam_68f_cat0_tensor_comp_and_uncapped_b2/SEAM_REPORT.md). For clarity, the protocol is deterministic for $U_m\diamond\mathrm{KW}_g$. It may give a differing raw input bit, or reject only on equal label vectors. $T$ counts its raw-disagreement leaves. The formula reduction uses positive payload leaves at reject rectangles, so its output at a common input is $P_{g^m(X)}$. A cut into at most $\max(1,12T/s)$ pieces with at most two child holes per piece yields at most four clippings per piece. Monotonicity in the payload implies that at every address some clipping projects to its named bit on the whole payload cube. For a clipping, $q=64(p+1)k$ payload tests produce disjoint matching-column indicators $f_j$ covering these projection events. Use the column choices of 68F, including the bound $64\max(1,w)$ on active columns when at most $p$ rows of total occurrence weight $w$ vary. There are at most $\max(1,4s)$ columns overall.

Fix $0\le\delta\le1/3$, $p=\lfloor\sqrt k\rfloor$, $v=(3-\delta)/4$, $\gamma=2v-1$, $s=2^{\lfloor vk\rfloor-C_0p}$, $H=2^{\lfloor\gamma k\rfloor}$, $d=k^C N^\delta$. Light rows have at most $H$ occurrences before payload testing. A real function has row degree at most $d$ if it is a sum of functions each depending on at most $d$ rows. Round $d$ down to an integer. Constants $C$ and the sparsity constant below are fixed, and $C_0$ is taken sufficiently large in terms of them.

**Sufficient condition A.** On the whole word cube, after any fixing of the heavy rows, each light-row cell is within $N^{-100p}$ uniformly of a row-degree-$d$ function plus a Walsh polynomial whose frequencies lie in at most $2^{cp}$ nonzero patterns
$$
             \pi(u)_i=|u_i|\pmod 2.                              \tag{3}
$$
Only the high part needs this property. All supports of row degree at most $d$ can be assigned to the low part. Different cells and heavy fixings may use different pattern lists. The same result holds for at most $2^{cp}$ nonzero **individual** high frequencies, even with zero pattern, using arbitrary bit translations instead of whole-row complements.

**Conclusion under A.** With probability $1-o(1)$ for a uniform table $g$, simultaneously for all $m\ge1$ and all protocols with these tests,
$$
             \log T\ge m+vk-O_{C,c}(\sqrt k).                       \tag{4}
$$
In particular a clipping containing the two parity projections of 68F needs no degree charge for that parity. This permits $9/13$ at $\delta=3/13$ and $3/4$ at polynomial residual degree.

**Proof.** First work with a balanced table on a fixed $D=N/2$ word subset. Apply the heavy-row transfer of 68F to the original cells, before any averaging. It loses $2^{O(p)}$ and an additive $4sN^{-3}$ in the sum of the cellwise maximum probabilities. Fix the now common heavy values. Draw $r=\lceil cp\rceil+2$ independent vectors of whole-row toggles and average over their $M=2^r$ binary sums with multiplicity. A frequency survives precisely when its pattern annihilates all generators, with probability $1/M$ for each nonzero pattern. A union bound gives failure probability at most $1/4$ per cell. With $O(k)$ choices of the generators every cell succeeds at least once, by another union bound. Assign each cell to one successful choice. In the individual-frequency version use the entire light bit space for the vectors and the frequency itself as the dual vector.

For one group write $F_j=M^{-1}\sum_{\theta} f_j(X+\theta)$ over the chosen multiset. The zero shift gives $f_j\le M F_j$, and $\sum_j F_j\le1$ pointwise. Each $F_j$ has the required degree-$d$ approximation since averaging kills its high part and preserves row degree. These statements hold after restricting to the $D$ words even if translations leave that subset. No invariance of the table or translation of the sampling law is being used.

Here are details of extending the light-row estimate to these fractional cells. They are important because merely having a low-degree projection in an orthogonal expansion would not control its section descriptions.

1. At each fixed corner, at most $M$ components are nonzero. On a section of at most $p$ marked rows of weight $w$, the union of the translated active lists has length at most $64M\max(1,w)$. Contract the $q$ tests separately in each translate, recording the local literal polarities, columns, membership in the group and signs only on those lists. Fixed translated rows enter through the contracted constants. No global group-membership string or translation of all rows is needed. On up to $2^a$ corners at Taylor order $a$, this costs $2^a M k^{O(1)}\max(1,w)$ bits. Contraction of one odd block in 68F (4), conditional on preceding word colors, therefore adds at most $M^{1/2}$ to the old RMS factor. Conversion from squared one-norm to squared two-norm on the final corners costs at most $2^a M$. The simultaneous list event still ranges over all legal local descriptions before seeing the current signs.
2. For the centered anchor estimate, the same list enlargement can be paid by replacing $k^{30}H$ by $M^2 k^{40}H$ in the squared estimate and deletion threshold, increasing the fixed polynomial power if needed. In ordered trimming use $L_i=2^a M^2 k^{40}w_i$ at bin $w_i$. Fixing prefix words and retaining only current and smaller bins gives the same dictionary bound as above with $w\le 2p w_i$. The empirical measures of other pools are conditioned on as in 68F. Both union bounds retain failure at most $e^{-k^4}$ by the exponential tails there. Replacing a section by $M$ tests does not make $M$ separate copies of the sample pools.
3. All energy inequalities in 68F (6)–(7) apply to the vector $F$. The empty squared energy is at most one, a difference on $a$ rows has squared two-norm at most $4^a$ by the one-norm bound, and the approximation tail is still per component. There are at most $4s$ components for $s\ge1$. For a release keep the old bin factor until dropping the released index constraint in the energy sum. These facts give the same six leading inequalities, in order heavy, singleton, released pair, terminal pair, signed triple and size four,
$$
 2v-\gamma\le1,\quad v+\delta\le1,\quad
 2v+\gamma+\delta-x\le2,\quad 2v+\gamma-x\le2,\quad
 6v+\gamma\le5,\quad 4v\le3,                                    \tag{5}
$$
where $x=\log_N w_i\ge0$. Larger blocks cost exponent $1-b'(1-v)$ for size $b'\ge4$. The zero-bin release and heavy rows imply $4v+\delta\le3$. At the claimed point residuals of (5) are $0,(3\delta-1)/4,-x,-\delta-x,-2\delta,-\delta$. In particular the signed triple is slack at $2/3$. The earlier [67L-F](../../lean_round67l/REPORT_67L_F_SUMMIT_TWOTHIRDS.md) independent dual obstructions concerned its earlier price system.
4. For $a\ge1$ the extra losses above total at most $M^{6a}$, allowing one factor per odd contraction, the final support conversion and two per pair after taking roots, with room for rounding. The other losses are $2^{O(a^2+a\log k)}$. The discount in $s$ supplies at least $C_0pa/2$ bits. The tilt pole remains at most $3a/4$ and the cell count is paid in the order-$p$ remainder alone. Thus taking $C_0$ sufficiently large absorbs those losses and the $O(k)$ bits at order $p$. Factors $M^{O(p)}=N^{O_c(1)}$ also fit within the discarded $N^{-80p}$ squared errors of 68F. The integration and final $1-t<N^{-4}$ cutoff there are unchanged.

This bounds the light sum by $1+o(1)$ in each group. Restoring the $O(k)M$ loss and the heavy transfer gives $2^{O_{C,c}(p)}$ per clipping. A uniform name followed by independent fiber samples therefore hits a projection in any one clipping with probability at most $2^{-m+O(p)}$. Union over the pieces gives (4) for $m\ge k/4$. For smaller $m$, hardwire the payload to return one label and use the random one-table formula count $\Omega(N/\log k)$ of 68F. Selecting $D/2$ representatives of each sign without replacement from a uniform full table gives the balanced restriction by symmetry, with sufficient representatives with high probability. This completes the transfer. As in 68F the only events simultaneous in $m$ are the table events. All other concentration bounds are integrated separately per section and law.

## Loop 3 · Dense linear syndromes, a distance estimate and a failed extension

Here is a different sufficient condition, useful when the group size in Loop 2 would be exponential in $k$. After the same heavy fixing let $Z$ be $r$ linear bits on light rows, common to the cells. Suppose
$$
  f_j(X)=L_{j,Z(X)}(X),\qquad
  \min_{u\ne0}|\operatorname{rows}(Z^\top u)|\ge 4d+64+8r/k.       \tag{6}
$$
For each fixed $\sigma$ require the $L_{j,\sigma}$ to be disjoint cell indicators with the 68F light-section bounds, weights no larger than the old ones, and uniform degree-$d$ approximants of error $N^{-100p}$. One implementation freezes designated parity subtrees to their syndrome-dependent output constants in every payload test. The contracted tests must meet the same local active-column bound. This can be included in the original random-column choice since those constant fillings are already among the guessed contracted tests in [56F, Loop 1](../seam_56f_beyond_halfk_universal_comp_and_unrestricted_b2_formulas/SEAM_REPORT.md). Only the original cells face the heavy transfer. There is no union bound over the possible $\sigma$ in the light estimate.

**Conclusion under (6).** The same (4) holds. In fact it suffices here to have small projection of the nonconstant syndrome characters onto row degree $d$. To see this, with high probability on the random representative sets each nonconstant one-word Walsh character has absolute mean $\le N^{-1/3}$ under each of the two uniform fiber laws. Each set is marginally a uniform $N/4$-subset, so sampling without replacement gives failure at most $4N\exp(-\Omega(N^{1/3}))$ by the bounded-sample tail inequality. This is a joint event with the good balanced restriction above. It holds also for arbitrary independently chosen signs of the row fibers.

In such a product law, let $a$ denote the row support size of a nonconstant syndrome character. Write its factors as their means plus centered parts. Exact support terms are orthogonal under this biased law. At most $2^a$ terms of support $\le d$ each have norm at most $N^{-(a-d)/3}$. Thus the projection norm is at most
$$
  2^{a/2}N^{-(a-d)/3}\le N^{-8}2^{-r}                            \tag{7}
$$
for large $k$, by (6). For $a\ge4d$ the power before the $2^{a/2}$ loss is at most $-a/4$. Consequently replacing $Z$ by an independent uniform syndrome in $\mathbb E f_j$ costs at most $2N^{-8}+2^r N^{-100p}$ by expanding $1_{Z=\sigma}$ and testing against the approximants. For very large $r$ that last expression is wasteful. Instead replace $L_{j,\sigma}$ by its approximant **before** expanding, at cost $N^{-100p}$ on the realized syndrome and the same on the independent one. Each approximant has norm at most $1+N^{-100p}$, so the final cost is $\le 2N^{-8}+2N^{-100p}$ for every $r$. This works separately under each cell's maximizing product law. Sum over cells and average over $\sigma$, using the 68F light estimate once per fixed syndrome. This proves (4).

**Separation of the two tests.** Take $r=\lfloor k/16\rfloor$ disjoint blocks of $n=2^{\lfloor k/4\rfloor}$ rows, with one first-bit parity per block. Use their vector to select one of $2^r$ payloads by a disjunction of conjunctions. The address cost is $2^r r n^2$ and row multiplicity $2^r n$, within the discounted $v=3/4$ cut and light cap for large $k$. Each frozen cell is constant. The output cells are the $2^r$ syndrome fibers, with $2^r-1$ nonconstant patterns each of magnitude $2^{-r}$. None can be omitted at the specified approximation error. Any translation distribution killing all those frequencies has uniform pushforward on the syndrome group by Fourier inversion, requiring at least $2^r$ support points. The example permits a direct Fourier calculation as well.

**Attack on completeness.** For $n$ as above, on each row take the sign of the AND of two bits and multiply the $n$ signs. This uses $2n^2$ De Morgan leaves, with two copies sufficient for a two-payload selector. All $4^n$ Walsh coefficients on the designated bits have magnitude $2^{-n}$. A uniform average over a binary translation span with $r'=O(p)$ generators preserves at least $2^{2n-r'}$ of them. At most $\sum_{i\le d}\binom ni3^i=2^{o(n)}$ have low row degree for polynomial $d$. Thus the squared high tail is at least $2^{-r'}-2^{-2n+o(n)}$. Also each fixed row-parity pattern contains only $2^n$ frequencies. This defeats the sparse-pattern and short averaging hypotheses even with the uniform error allowance.

For (6), the Walsh support of the expansion using the degree-$d$ approximants lies inside row-distance-$d$ balls around the codewords $Z^\top u$. A ball meeting the designated two-bit subspace has center with at most $d$ nonzero rows outside those bits. Project each such center onto the designated two bits. The projected centers remain more than $2d+2$ rows apart, so their radius-$(d+1)$ balls are disjoint. They cover with radius $d$ at most the fraction
$$
 \frac{\sum_{i\le d}\binom ni3^i}{\sum_{i\le d+1}\binom ni3^i}=O((d+1)/n)
$$
of the subspace (take $d$ integral). The original sign therefore has squared error $1-o(1)$ against any such expansion by Parseval. Approximation of the frozen cells would give uniform error at most twice their stated error when evaluating the sign, an impossibility. This argument tests a **single common syndrome as in (6)**. Two payloads alone give a trivial bound on the sum of maxima. The example refutes an exhaustive structural dichotomy, without establishing hardness of those particular cells.

**External input check.** The new arguments use product orthogonality and the local 68F estimates. [Gao–Yao–Zhou, Theorems 1.1–1.2](https://arxiv.org/abs/2612.20520v1) concern transcript simulation and distributional direct sum. For any number of independent copies one may repeat the exact 68F parity-mask protocol, with expected cost $m+O(\log(m+1)+\log(k+1))$ per copy even given arbitrary inputs. A common differing row is located after sending the labels, and uniform masks find a discrepancy with probability $1/2$ each before bisection or the exact fallback. Expected cost bounds internal information. This excludes a linear extra information cost at $m=k$ even after batching. [Sherstov, Theorem 1.10](https://arxiv.org/abs/2611.30432v1) for distributional VIC of XOR copies still has zero single-copy value on a separated sign $a(X)b(Y)$. The two sides locally supply the scalar signs. Neither import bounds the worst-case leaf count here.

For [OpenAI family #379](https://github.com/openai/math/blob/main/lean/docs/379.md), take *Euclidean geometry in the asymptotic spectrum of tensors*, Theorems 1.1, 4.3, 5.3 and Proposition 5.2 as named inputs. A change of common-label price does not change the Boolean matching count in (1) or the integer dimension of a subgroup annihilator. Even allowing arbitrary extra sites, uniform pushforward in the example requires $2^r$ atoms. The same limitation applies to the copying law in [Cao–Qi–Wang, Theorem 2.1](https://arxiv.org/abs/2612.21418v1). The family of all syndrome labels includes rainbow triples, so #379 *An exponential bound for sunflowers*, Theorem 1.1 does not cap it. In Corollary 12.3 the full diagonal annihilator already has rank $2^r$ by flattening. In the common-space test of [Bucić–He–Lee, Lemma 3](https://arxiv.org/abs/2610.26686v1), contracting the second and third legs of the diagonal with the same nonzero annihilator leaves a nonzero coordinate square. These are checks on direct substitutions. They do not exclude a different construction using tensor prices.

## Loop 4 · Eliminate the wire relations exactly

For the [65F selector (17)](../seam_65f_centered_bernstein_to_twothirds_and_multiparty_b2/SEAM_REPORT.md), take the usual least-used parity-layer restriction and an affine completion of the two records. The resulting uniform address is $X\in[N]^k$, the name is $c(X)=g^k(X)$, and the output is $P_{c(X)}$ for the $N$-bit payload $P$. Here $g$ is balanced and $[N]$ starts at zero. Write $\mu$ for uniform address measure and $\mu_i$ for its conditioning on $D_i=\{c=i\}$. We have $\mu(D_i)=1/N$. The original formula size is $L_f$, the parity width is $w=\Theta(N/k^2)$ and a cut at $S$ live address occurrences has $Q\le\max(1,12L_f/(wS))$ pieces, each with at most two child holes. We retain the [68F, Loop 5](../seam_68f_cat0_tensor_comp_and_uncapped_b2/SEAM_REPORT.md) parameters
$$
 \ell=\lceil k^{1/4}\rceil,\quad \sqrt k/2\le h\le2\sqrt k,\quad
 S=N2^{-h-3\ell},\quad W=Sk^{14},\quad 1\le b\le h/2
$$
with integer parameters and sufficiently large $k$. A code of length at most $W$ under a fixed decoder without a table oracle describes one nonempty cell, its uniform sampler, and the local predicate. There is no charge across cells. At each prefix, sample a **nonempty** bundle of $1\le a\le b$ previously unused rows via injective row maps of a fresh uniform symbol with at least $M_0=N2^{-\ell}$ choices. Values within the symbol must be distinct. Every row occurs exactly once. The next maps and domain may depend on the prefix only. Repeated values across different draws are permitted. These conventions exclude $a=0$ also in all examples and tail estimates.

For a single payload flip $P'=P\oplus e_i$, let $\mathcal C_i(Q,\eta)$ be the infimum of $\sum_v\mu(B_v)$ over $Q$ envelope tests covering $D_i$, with one common exceptional set $Z_0$ of $\mu_i$-mass at most $\eta$. Each test separately has disjoint admissible cells covering the complement of $Z_0$, as in 68F. Tests still cover $D_i$ on $Z_0$, where descriptions can be omitted. Different tests may use different partitions. Take the same decoder across all tests. In upper bounds it suffices that it support the elementary slab codes below, which can be added with constant overhead.

**Cover identity.** For any correct tree and any fixed flip,
$$
 \inf_{R,B,\epsilon}\sum_v\big(\mu(E_v)+\epsilon_v\big)=\mathcal C_i(Q,\eta).
                                                                    \tag{8}
$$
Relations are arbitrary address-dependent subsets of the four output pairs, with the root contained in equality. A failure $E_v$ means some tuple in the product of child relations maps outside $R_v$, using the two execution tables. At a leaf there is a unique empty input tuple. The only description condition is on $B_v\supseteq E_v$, and $\epsilon_v\ge\mu(B_v\setminus E_v)$.

For the lower bound, induction on the actual executions forces a failure on $D_i$. For the converse, fix a cover. At $X$, set the relation of a vertex to the **empty set** if its subtree, including itself, contains a positive test. Otherwise place the singleton of its actual output pair. The root condition holds because an uncovered address has equal root bits. A positive proper descendant makes a child relation empty, so no tuple can witness a failure there. Without a positive proper descendant the sole possible tuple gives the actual pair. Failure is then equivalent to positivity of the vertex's own test. Thus $E_v\subseteq B_v$ and setting $\epsilon_v=\mu(B_v\setminus E_v)$ proves (8). Disjoint tests even give $E_v=B_v$. This proof uses permission for empty **relations**, independent of the prohibition on empty sampler bundles.

For the average in 68F (15), choices can be made separately for every pair. Hence
$$
 d_{\rm opt}=\frac1Q\sum_{i=0}^{N-1}\mathcal C_i(Q,\eta).            \tag{9}
$$
No assumption on payload masks or local gate influence enters. If the relations themselves have to be jointly decodable, if the proof fixes a positive error formula instead of allowing the true miss cost, or if relations must be nonempty, the converse above need not apply. The lower bound by the cover remains valid. Equation (8) concerns the most permissive stated envelope version of 68F.

**Attacks.** The probe enumerates the 16 common binary gates, all 16 pairs of two-execution child values, $16^2$ child relations and four allowed root relations. For each local input it checks feasibility of all eight envelope masks. It also computes 16,384 masked gate-tree outputs against the original functions, and both executions of the two-share selector for all 256 payload, flip and address choices. Its average equality-relation cost after unmasking is $3/4$, while full information would allow just $1/4$. For $Y=(0,1,2,5)$ and $(0,2,7)$ under equal weights, the second and absolute first moments of $1-Y/\mathbb EY$ are respectively $(7/8,3/4)$ and $(26/27,8/9)$. The variance estimate of 68F (16) pays for misses but does not force a small cover.

## Loop 5 · Sequential entropy gives sharp steps in the cover cost

The integer-moment transfer alone interpolates continuously between scales. A posterior argument charges whole exceptional draws. With high probability over the balanced table, for every admissible parameter choice, name, test and integer $0\le t\le k$, one has
$$
 \mathcal C_i(Q,\eta)\ \ge\
 \frac{1-\eta-Q\,\varepsilon_t}{(1+\xi)^k 2^{bt}},
 \quad \xi=k^{-2},\quad
 \varepsilon_t=2^{-2k}+4(k\beta)^{t+1},\qquad
 \beta=k^{30}2^{b-h-2\ell}.                                      \tag{10}
$$
Here $k$ is sufficiently large that $k\beta<1/2$. The estimate before division by $2^{bt}$ uses the likelihood-weighted cost of an exceptional draw. This matters when $b$ grows.

**Proof for one cell.** Put $R=2W$. For any family $\mathcal G$ of at least $2^{N-R}$ balanced tables, sample a uniform member, independently of the sampler for $\Omega$. For an address prefix, keep the family $\mathcal G'$ agreeing with the prescribed signs of $i$ on rows so far. With $s'$ rows seen, the likelihood ratio is $2^{s'}|\mathcal G'|/|\mathcal G|$. Once $|\mathcal G'|<2^{N-R-3k}$, all completions have final likelihood at most $2^{-2k}$. Stop these paths for the remainder of the estimate. Every other posterior is uniform on a set with entropy deficit at most $R+3k$ relative to all $N$ fair table bits. Conditioning on a sampler prefix uses no other information about this random table.

Consider one next draw of $1\le a\le b$ rows from $M\ge M_0$ symbols. For symbol $y$, let $p_y$ be the posterior probability of the specified $a$-bit pattern on its distinct words and $p_0=2^{-a}$. The likelihood factor is $p_y/p_0$. The sum of the binary relative entropies in bits satisfies
$$
 \sum_y D_{\rm bit}(p_y\Vert p_0)\le (k^2+1)(R+3k).                \tag{11}
$$
Indeed any word occurs at most once in each of the $a$ injective row maps, so at most $a^2$ symbols including itself meet a symbol. Greedily color to disjoint word sets within each color. For disjoint sets the sum of entropy deficits is at most the full deficit by entropy subadditivity. Testing equality to the pattern is a binary coarsening, so log-sum gives (11).

Call a draw exceptional when $p_y>(1+\xi)p_0$. On that set $D_{\rm bit}(p_y\Vert p_0)\ge \xi^2 p_y/8$. In natural units the second derivative in the first argument is $1/(x(1-x))\ge1/p_y$ between $p_0$ and $p_y$, and $p_y-p_0\ge\xi p_y/2$. Continuity handles $p_y=1$. Therefore uniformly at every live prefix,
$$
 \frac1M\sum_{\rm exceptional}\frac{p_y}{p_0}
 \le \frac{8\cdot 2^b (k^2+1)(R+3k)}{M_0\xi^2}\le\beta.            \tag{12}
$$
This bounds **mass times likelihood**, which accounts for the possible amplification on exceptional symbols. Ordinary draws have likelihood factor at most $1+\xi$. For counting paths only, append deterministic factors one after termination to obtain $k$ positions. These are not sampler draws and consume no rows. For any $j$ selected exceptional positions, iterating the conditional estimates bounds the integral of the final likelihood on that exact pattern by $\beta^j(1+\xi)^{k-j}$. Stopped paths were charged separately. The sum for $j>t$ is at most $4(k\beta)^{t+1}$. On remaining paths the pointwise likelihood is at most $(1+\xi)^k 2^{bt}$.

For the test $B$ on the cell this proves
$$
 \mathbb E_{g\in\mathcal G}\mathbb E_{\mu\mid\Omega}
      [2^k1_{c=i}1_B]\le (1+\xi)^k 2^{bt}\mu(B\mid\Omega)+\varepsilon_t.
                                                                    \tag{13}
$$
If at least $2^{N-R}$ balanced tables strictly violated this bound individually, use those as $\mathcal G$. A union bound over fewer than $2^{W+1}$ codes, $N$ names and polynomially many parameter choices succeeds since the balanced population is at least $2^N/(N+1)$ and $R-W=W$. This is simultaneous over table-dependent choices of admissible cells and predicates. Multiply (13) for the good table by $\mu(\Omega)$ and sum over the disjoint cells for each test. Their total weight is at most one. The cover captures at least $1-\eta$ named mass outside the common exception, proving (10). There is no cell-count multiplier.

**Matching construction.** For fixed integer $t\ge1$, $tb\le k$, put $B_0=2^{h+2\ell}$. For
$$
          B_0^t\le Q\le k^{O(1)}2^{t(h+3\ell)}
$$
and $\eta=o(1)$, uniformly for $(t+1)b\le h-(t-1)\ell$, including the **entire** allowed range at $t=1$,
$$
           \boxed{\mathcal C_i(Q,\eta)=(1+o(1))2^{-bt}.}            \tag{14}
$$
In this range the logarithm of $Q(k\beta)^{t+1}$ is at most $-h+(t-2)\ell+(t+1)b+O_t(\log k)\le-\ell+O_t(\log k)$. Also $Q2^{-2k}=o(1)$ and $(1+\xi)^k=1+o(1)$. This proves the lower half of (14). More generally, for fixed $b,t$ it holds from $B_0^t$ to $2^{(t+1-\epsilon)h}$ for any fixed $0<\epsilon<1$. For $t=0$ in this last statement use the full test of cost one. There is no matching claim throughout the transition ranges where the tail is large.

For the upper half use $t$ disjoint groups of $b$ rows each. Partition by the first $\ell$ bits of each word. In each group retain only the first row of each distinct prefix. In particular the first row of the group is retained. Further partition by the XOR shifts of all retained rows from that first row, in each group separately. This is a disjoint partition of the entire domain, including duplicates.

On a cell sample the retained group in a **single nonempty draw**, size between one and $b$, from the $M_0$ words having the first row's prefix. The shifts give injective maps and the distinct prefixes ensure distinct values. Sample dropped rows and unused rows individually from their own prefixes in size-one draws. The product of these choices gives the exact uniform law on the cell. All row and shift metadata use only polynomially many bits.

Index tests by one slab per group. A slab fixes the next $h+2\ell$ bits of the first row after its prefix. Within a cell it has exactly $S$ possible first words. Test the slab indices and require agreement with $i$ on every retained row. The code stores the agreement bits for the shifted words on this slab, at most $tbS$ bits plus polynomial overhead per cell, within $W$. Every address belongs to exactly one slab tuple. On $D_i$ that test is true. The $B_0^t$ tests are disjoint and can be refined or padded by empty events.

For typical balanced $g$, the relative frequencies of both labels in every prefix are $(1\pm k^{-3})/2$ by the same sampling bound as in Loop 3. To evaluate total cost undo the shift refinement and condition only on the prefixes. The suffixes then are independent. With $J$ dropped rows, agreement costs at most $(1+k^{-3})^{tb}2^{-tb+J}$. In prefix order the conditional probability of dropping the next row in a group is at most $(b-1)2^{-\ell}$. Therefore $\mathbb E2^J\le(1+(b-1)2^{-\ell})^{tb}=1+o(1)$. This proves (14) even with $\eta=0$. Replacing prefix collisions by a blanket additive $O(k^2 2^{-\ell})$ error could exceed the target $2^{-bt}$.

**At the scale in question.** Set $Q=\Theta(kN/S)$ and $t=1$. Equations (9), (14) give
$$
 d_{\rm opt}=(1+o(1))\,N2^{-b}/Q,\qquad
 wS Q=\Theta(N^2/k).                                             \tag{15}
$$
For fixed $b$ the old 68F (12) alone already gives the matching leading lower constant here. The posterior bound removes the loss from rounding the moment and the $3\ell$ overhead for growing $b$. For example at $h$ even and $b=h/2$ the old moment is two, giving only $1/(32Q)$ at $\eta=0$ in place of $(1-o(1))2^{-h/2}$. A budget forcing a contradiction in 68F (15) at a fixed $Q$ must be below $N(1-\eta)^{r/(r-1)}(32Q)^{-1/(r-1)}/Q$, $r=\lfloor h/b\rfloor$. At this scale that is no larger than $N2^{-b}/Q$ since $b(r-1)\le h\le\log(32Q)$. Requiring $d_{\rm eff}$ to be uniformly little-oh of (15) is impossible even for the best envelope cover whenever such a cut exists. A proof that small formulas force such a budget would have to exclude the cuts using additional structure.

**Finite attacks.** The exact posterior test takes all 63 nonempty families of balanced four-word tables, four names, and two samplers (independent singletons or a distinct pair), checking the posterior products and the tail using the actual largest conditional exceptional likelihood mass. The small parameters test the recursion only. A separate $k=4$ replay uses $g(x)=x_0\oplus x_1x_2$ with bits numbered from zero, two prefix bits, two pairs, and slabs of two possible first words. Each pair has 52 cells. The four tests per name each cover 1,600 addresses out of 65,536, summing to $25/256=2^{-4}(1+1/4)^2$. All 4,096 addresses of each name are covered by their unique slab. This is a scaled check of the construction. It does not instantiate the asymptotic $h,\ell$ or description budget.

## Loop 6 · Multi-layer price test

**STOP: `68N.llayer713 → 68F.llayerwire` for the schedule alone.** In [68N, Loop 3, Theorem 3.1](../seam_68n_slack_surplus_sp_and_4layer_rcp/SEAM_REPORT.md) the constraints are
$$
 7(\lambda_j-\nu)-13(\lambda_{j+1}+\nu)\ge0,
 \qquad \lambda_1=4,\qquad\lambda_{L+1}=\nu.
$$
Maximizing the successor gives $(7\lambda_j-20\nu)/13$. Shift by $10\nu/3$ to obtain ratio $7/13$ and require the last price to be at least $33\nu/7$. This gives exactly $\nu_*(L)=84\cdot7^{L-1}/(13^{L+1}-70\cdot7^{L-1})$. The probe checks all rows at threshold and both sides for $1\le L\le12$. At $\nu=1/13$ and prices $(4,2,15/16,3/8)$ the four slacks in the displayed units are $(6/13,57/208,31/208,9/104)$.

Here is a simultaneous numerical model, with **nested** tests. Take $k$ a sufficiently large power of 16, $h_0=\sqrt k$, $G=2^e$ with $16\mid e$ and $e=O(\log k)$ positive. At level $j$ set
$$
 h_j=h_0+e(\lambda_j-\lambda_4),\quad
 S_j=N2^{-h_j-3\ell},\quad Q_j=k2^{h_j+3\ell}.
$$
All levels have $S_jQ_j=kN$ and $Q_j/Q_4=G^{\lambda_j-\lambda_4}$. Thus the order scales $G^{\lambda_j}$ determine the ratios exactly. At fixed $b=2$, use the same prefix and shift partition at every level. In the one-group construction refine the slab to fix $h_j+3\ell+\log k$ suffix bits, yielding precisely $Q_j$ tests. The stored table per retained row is now shorter than $S_j$. These partitions are nested, and the union event at **every** level is the same agreement test on retained rows. The tests are disjoint at each level. Equation (8) therefore gives exact local realizations on any corresponding correct cut, with separate auxiliary relations per cut as allowed in 68F. There is no transverse independence between their union events. The joint cost of requiring all these unions equals the single cost $(1+o(1))/4$.

For a finite scalar check take $k=2^{40}$, $\ell=1024$, $e=160$, and set the trial total cost to $1/4$ at each level. In this display $q_j=\log Q_j$ and $r_j=\lfloor h_j/2\rfloor$. The right column checks $32Q_j(1/4)^{r_j-1}\ge1$ in binary exponents.

| Level | $h_j$ | $q_j$ | $5+q_j-2(r_j-1)$ |
|---|---:|---:|---:|
| 1 | 1049156 | 1052268 | 3119 |
| 2 | 1048836 | 1051948 | 3119 |
| 3 | 1048666 | 1051778 | 3119 |
| 4 | 1048576 | 1051688 | 3119 |

All four satisfy (10) at $t=1$ as well. In the numerical model $d_j=N/(4Q_j)$ and $L_f=wkN$ satisfy 68F (12), (15) and the cut upper bounds simultaneously. The exact finite table checks the inequalities only. The asymptotic nested construction above has an $o(1)$ relative error, and no particular small selector formula is assumed or exhibited. If one instead counts tests across the levels as a single cover, that still leaves only $2^{h_0+3\ell}k^{O(1)}$ tests. A common finest code allowance could be too small for coarser events, but the **largest** allowance $W_4$ and the same sampler conditions admit them all. Applying (10) with $h_0$ then forces cost at least $(1-o(1))/4$ for a cover by their union. Repricing tests cannot supply the missing direction of the bound.

**Why the proposed extra inputs do not supply that direction here.** [68N, Theorem 3.2](../seam_68n_slack_surplus_sp_and_4layer_rcp/SEAM_REPORT.md) has a joint strip bound from transversality. Even two identical positive union events of mass $p<1$ have intersection $p>p^2$. Under the named input [#379, *Paths, trees and grids separate Valiant's hierarchy*, Lemmas 6.2–6.3](https://github.com/openai/math/blob/main/preprints/Paths-trees-and-grids-separate-Valiants-hierarchy-November-24-2026/paper.pdf), a formal slot coefficient decomposition supports dyadic displacement of the leaves of a split tree. Equation (8) is invariant under changes to the split tree at fixed $Q$. Even a bound on the geometry has to change the family of legal failures or use the formula before projecting to covers. Boolean agreement alone also permits repeated powers in the formal polynomial. The independent routed outputs and field condition of [#379, *The matrix multiplication exponent is nine fourths*, Lemma 4.1](https://github.com/openai/math/blob/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/paper.pdf) are absent for a selector with one output. Finally [Braulov et al., Lemma 3.4 and Theorem 1.1](https://arxiv.org/abs/2612.22834v1) preserve a pair under affine elimination and use directional affine dispersion. Fixing $X$ already makes the payload output linear, with every payload directional derivative constant. None of these named external results is used as a premise of (8)–(15).

**Remaining boundaries.** The unconditional address-leaf estimate of 68F remains $2wk\lceil\log_5(2^{N+1}-3)\rceil$. The exact cover characterization identifies what is lost if every relation is optimized separately for every flip with only the envelopes described. A different route might impose compatibility of the relations across payloads or derive an impossible cover from the formula syntax itself. On composition, (2) alone gives no simultaneous uniform approximation for near-extremizers. The two hypotheses above do not yield the unrestricted improvement.

## Replay and verification boundary

Run from the repository root.

```sh
d=rhofloor/sketches/blueprints/seam_69f_below_delta_third_and_capfree_b2_budget
p="$d/probe_seam69f.py"
taskset -c 6 python3 "$p"
taskset -c 6 python3 -O -W error -B "$p"
taskset -c 6 ./tools/mutate "$p" --data-checks --check-opt
taskset -c 6 ./tools/mutate "$p" --seed 69 --limit 16 --check-opt
```

* Source SHA-256 `e054b51c7b1a565ba8a80d2115bb4b894e9608fbab8fb8e0d207f076dc1ea282`. Both runs exited zero with empty stderr and byte-identical 363-byte stdout, SHA-256 `1a95aa492ca37d3ef5436299f9decde6d56cebaaf8141042dbc0b2a3c56713a6`.
* All **60/60** targeted damages failed their named first obligations in each mode. The source sample killed **16/16** by exception in each mode out of 1,564 candidate edits. One killed edit had different diagnostics between modes. An earlier sample left two survivors. The final probe enforces shape and type on damaged records and checks the two variance conditions separately.
* Additional finite checks include all ten affine forms at an affine basis and at the proposed summit across 159 bin choices, 16,384 translation checks with multiplicities, the flat Fourier tail $3456/4096$, 108 biased projection tests including their orthogonality, and rejection of empty, repeated, noninjective, undersized and oversized sampler examples. Only integer and rational arithmetic is used.
* The replay tests finite identities and examples. It cannot establish the asymptotic dictionary and probability estimates or the external theorems. No Lean changes, machine-checked end-to-end proof, or unconditional exponent improvement is claimed.
