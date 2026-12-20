# Seam 68F · Signed coincidences and conditional wire tests

Stage 1 on `1833d55`. [Exact replay](probe_seam68f.py). Paper proofs for independent review. Logs are binary, $N=2^k$, and $k$ is sufficiently large. Count variable occurrences in formulas. The named external inputs below are taken as stated. The new estimates do not depend on a conjectural extension of a tensor price to Boolean probabilities.

* **Universal composition.** Keep the sign on a triple and trim sample lists in decreasing order of the copy multiplicities. Both steps apply without any new hypothesis. They remove the old triple and terminal obstructions. If each clipped test cell has uniform approximate **row degree** at most $k^{O(1)}N^\delta$ on the light rows, $0\le\delta\le1/3$, the simultaneous bound becomes
  $$
               \log T\ \ge\ m+\frac{3-\delta}{4}k-O(\sqrt k).                 \tag{1}
  $$
  In particular $9/13$ follows at $\delta=3/13$ and $3/4$ at polynomial row degree. The available general degree estimate gives **$2/3$**. There is a matching parity obstruction to simply lowering its exponent. The numerical tripod substitution alone proves no improvement.
* **Full binary basis.** The explicit two-record selector has an unconditional address-leaf lower bound $2wk\log_5(2^{N+1}-3)=\Omega(N^2/\log N)$, with a stronger packing version. The factor 5 is exact for the local skeleton count. A new extension of [66F (18)](../seam_66f_closing_twothirds_universal_comp_and_b2_past_privacy/SEAM_REPORT.md) permits arbitrary predicates of adaptive observations, without a length limit on the whole wire descriptions. The condition is on the remaining address choices and the description of an individual conditional test. It permits revealing all relative XORs inside blocks of $b$ words at moment $\lfloor h/b\rfloor$. The larger size consequence still needs a small average failure budget.
* **PORT: `66X.adaptkern → 66F.kernb2` with a condition on each local joint transcript. STOP: the kernel tail and envelope variance alone.** One affine matrix with deterministic nullity one can expose the entire address. Its dense-group error can be zero. The exact minimum unrestricted failure sum for a single flip stays $1/N$.

## Loop 1 · Test the geometry and the information proposal

### The units in the proposed discount

In [67L-F](../../lean_round67l/REPORT_67L_F_SUMMIT_TWOTHIRDS.md) write $H_0=2v-\gamma-1$, $S_0=3v-2$, $R_0=5v+2\gamma-4$, $T_0=4v+4\gamma-4$. The three combinations $4H_0+T_0,2H_0+R_0,S_0$ equal $12,9,3$ times $v-2/3$, respectively. Relaxing only $S_0,R_0$ leaves the first obstruction. Scaling just the $v$ coefficients of $S_0,R_0,T_0$ by $8/9$ gives the optimum $(9/13,5/13)$ with residuals $(0,-2/13,-2/13,0)$. Indeed $4H_0+T'_0=(104/9)v-8$. The old fourfold tax per triple there is still $4/13$.

**Named geometry inputs.** OpenAI family [#379](https://github.com/openai/math/blob/main/lean/docs/379.md), [*Euclidean geometry in the asymptotic spectrum of tensors*](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf), Theorem 1.1 gives compatible prices over any field on real Hilbert placements. Theorem 5.3 evaluates common labels on a Euclidean flat embedded isometrically in a spectral space. For a finite nonempty site set $I$ the price of $\Delta_I(q)$ is $W(I)\log q$, with normalized Gaussian mean width $W$. On a triangle $W=P/2$ where $P$ is the perimeter. By Proposition 5.2, if marked basis indices already agree throughout the support, copying the label to $z$ costs at most $(W(I\cup\{z\})-W(I))\log q$ on the flat, zero inside the hull. Dropping the copy gives the reverse comparison there. Theorem 4.3 gives CAT(0) for complete geodesic spectral spaces. That implication does not equip an arbitrary CAT(0) metric with spectral prices.

In #379 [*The matrix multiplication exponent is nine fourths*](https://github.com/openai/math/blob/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/paper.pdf), Proposition 8.1 over an algebraically closed field gives the **lower bound** $\sum a_i-(\sum a_i^{-1})^{-1}$ for a common-label rate at distances $a_i+a_j$, with positive arms here. Propagation of equality requires three infinite tripod rays in a spectral space with radial homogeneity, and equality at one positive triple or vanishing defect as one arm tends to infinity with the other two fixed. The unit-arm lower bound is $8/3$. An equilateral Euclidean placement of the same tips costs 3. The planar common-label rule also appears in [Cao–Qi–Wang, Theorem 2.1(1–2)](https://arxiv.org/abs/2612.21418v1). We avoid combining independently optimized triangles at overlapping sites, consistent with the four-site warning in [Notik, *Geometric Frustration in Two-Dimensional Tensor Price Geometry*, abstract](https://hexagonmath.org/2612.03544v1). No numerical frustration estimate is used.

**Exact obstruction for diagonal substitution.** On $D$ words the unsigned normalized three-way coincidence functional is
$$
 L(B)=D^{-3}\sum_y B(y,y,y),\qquad
 \sup_{\|B\|_\infty\le1}|L(B)|=D^{-2}.
$$
Equality holds even for the simple tensor of three all-one vectors. For a signed diagonal the same norm holds by putting the signs in one leg. For $e$ separate unrestricted slots the norms multiply. The corresponding diagonal array has tensor rank exactly $D$ by its first flattening and the displayed decomposition. On the three tips as the full site set, a shared-label price $c\log D$ divided by the direct-sum unit $c>0$ gives $\log D$ for **both** $c=3$ and $c=8/3$. Even an available free interior copy preserves this normalized count. This rules out a power saving from repricing only the diagonal in an absolute kernel bound. It leaves room for cancellations on actual signed sections.

**Sunflower and slice tests.** In #379 [*An exponential bound for sunflowers*](https://github.com/openai/math/blob/main/preprints/An-exponential-bound-for-sunflowers-November-24-2026/paper.pdf), Theorem 1.1 gives at most $B_r^a$ distinct sets of size at most $a\ge1$ without an $r$-sunflower, for fixed $r\ge3$. Corollary 12.3 in the paper's algebraically closed positive-characteristic setting gives $\log M\ll a H^4 L^{5/2}+H\sqrt L\log R$, $H=\log(2r),L=\log(2H)$, for $M$ distinct length-$a$ words with a rank-$R$ order-$r$ array equal to one on the diagonal and zero on all other tuples whose columns are each constant or rainbow. The one-coordinate family of all $D$ letters already contains every rainbow triple. The full coincidence test has rank $D$, so the rank term alone has the scale of the quantity being bounded. For the rational diagonal, [Bucić–He–Lee, *Proof of the Erdős–Szemerédi sunflower conjecture*, Lemma 3](https://arxiv.org/abs/2610.26686v1) forces dimension $\ge D$ if every slice factor in a common space isolates the second or third argument, with the first distinguished. Indeed any nonzero annihilator of that space paired against both arguments leaves its square at a nonzero coordinate of the first. Coordinate indicators attain $D$. These tests kill direct compression by either of those two diagonal representations.

### A zero-error obstruction to an information proof

For **every** $g$, Alice sends her $m$ labels. Bob replies with an index of differing labels, or zero to reject, in $\lceil\log(m+1)\rceil$ bits. On a named row the raw words differ. Try $b=\lceil\log(2k)\rceil$ independent public uniform parity masks, Alice sending her parity and Bob a success bit, stopping on the first discrepancy. The expected trial cost is at most 4 bits. Bisect a successful mask using two bits per level to keep a half of odd discrepancy. On total failure send Alice's word and return a differing bit index. Thus both players learn a valid answer, even for the worst coins. For every distribution the internal information cost is bounded by
$$
 m+\lceil\log(m+1)\rceil+4+2\lceil\log k\rceil+
 2^{-b}(k+\lceil\log k\rceil).
$$
Indeed each transcript bit conveys at most one bit in its sending direction and the stopping rule is public given the transcript. Fixing the coins for a given distribution also yields a deterministic correct tree with this average cost. At $m=k$ this excludes the proposed distributional information lower bound with any positive linear inner term. The tree can have a very large number of leaves on the rare fallback.

[Gao–Yao–Zhou, *An Almost Tight Compression for Interactive Communication*, Theorems 1.1–1.2](https://arxiv.org/abs/2612.20520v1) simulate a randomized protocol on a finite joint distribution, with worst communication $C$, internal information $I$ and $0<\epsilon<1/2$, to joint transcript TV error $\epsilon$ in $O(\min\{C,(1+I\log(2+C/(1+I)))/\epsilon\})$ bits. Their informal direct sum for functions uses a product distribution of copies, fixed $0<\epsilon<\rho<1/2$ and sufficiently large single-copy distributional complexity. [Sherstov, *Optimal XOR Lemmas for Information Complexity*, Theorem 1.10](https://arxiv.org/abs/2611.30432v1) bounds distributional VIC of $n$ independent XOR copies of a partial sign function under $\mu^n$ below by $(n/34)\operatorname{VIC}_{100\epsilon/n}(F,\mu)$ for $0\le\epsilon\le1/400$, with exact additivity at zero. A sign $a(X)b(Y)$ of label parity difference already has zero VIC by taking the two scalar signs locally. Neither task enforces the worst-case disagreement-leaf count.

## Loop 2 · Keep odd coincidences signed through the empirical operators

### Precise hypothesis and reduction

Use the [66F, Loops 1–4](../seam_66f_closing_twothirds_universal_comp_and_b2_past_privacy/SEAM_REPORT.md) reduction with
$$
 p=\lfloor\sqrt k\rfloor,\quad v=(3-\delta)/4,\quad\gamma=2v-1,\quad
 s=2^{\lfloor vk\rfloor-128p},\quad H=2^{\lfloor\gamma k\rfloor},
 \quad D=N/2,\quad q=64(p+1)k.
$$
Fix $\delta\in[0,1/3]$ and a polynomial allowance $k^C$. The probability statement is over a uniform Boolean table on $k$ bits. Simultaneously for every $m\ge1$, (1) holds for protocols admitting the following cut and tests with the indicated approximation property.

Recall why these tests apply. A raw-disagreement leaf gives a literal oriented from Alice to Bob. A reject rectangle has one common vector of row labels and gives that positive payload bit. OR at Alice's splits and AND at Bob's give a formula for $P_{g^m(X)}$ by evaluating both sides at the same matrix. The cut has $\le\max(1,12T/s)$ pieces with $\le s$ address occurrences and at most two child holes. At each address some clipping (constant filling of those holes) projects onto the named bit on the whole payload cube. Tie that bit, privatize other bits by piece and sandwich by the coherent extremes using monotonicity. At a deepest piece separating the tied values, the children can be fixed to common values using their independent private inputs.

Use 66F's $q$ payload tests per clipping. The disjoint cells $f_j$ of matching the distinct columns cover the projection events. There are at most $\max(1,4s)$ such columns. Varying at most $p$ rows of total weight $w$ with every other row fixed meets at most $64\max(1,w)$ cells. These are the skeleton and random-column lemmas of [56F, Loop 1](../seam_56f_beyond_halfk_universal_comp_and_unrestricted_b2_formulas/SEAM_REPORT.md). The weight $h_i$ is the number of occurrences of row $i$ in the clipping before payload tests. Ignore unused rows. Call $h_i\le H$ light.

**Hypothesis for (1).** After every fixing of the other rows, each $f_j$ on the light rows is uniformly within $N^{-100p}$ of a sum of real functions each using at most $d=k^C N^\delta$ distinct rows. It suffices to have this on the full word domain, for one admissible collection of tests per clipping. A partition into disjoint cylinders each fixing at most $d$ rows per cylinder suffices for a cell by adding their indicators. There can be many more than $d$ relevant rows. In the unrestricted case use [56F, Loop 1](../seam_56f_beyond_halfk_universal_comp_and_unrestricted_b2_formulas/SEAM_REPORT.md)'s degree $k^{O(1)}\sqrt s$ for a size-$qs$ De Morgan cell. This suffices at $\delta=1/3$.

First use a fixed $D$-word domain with a uniformly balanced sign table and uniform law $U$. For independent rows of density $1+z_i g$ maximize each cell probability separately over the labels $z_i=z_i(j)\in\{\pm1\}$. Replace the heavy rows by uniform ones. In 66F (2) the number of heavy rows is at most $s/H$, so $A\le 2^p s/H$, $A^2=o(D)$ and $D/A\gg sk^{C'}$ for every fixed $C'$ by $2v-\gamma=1$ and the $128p$ discount. Skip an empty transfer. This covers the simplified heavy sections, including all fixed choices of the other rows by local descriptions. Splitting at uniform mass $N^{-4}$ costs a factor $2^{O(\sqrt k)}$ and additive $4sN^{-3}$ after summation. For the remaining bound condition on the common heavy values.

Interpolate the light densities $\rho_i=1+t z_i g$. Taylor expand the sum of cell probabilities at zero through order $p-1$, with integral remainder of order $p$. The constant is at most one. For an order $a$ derivative, sum over ordered distinct light rows the expectations of
$$
   \prod_{i\in I}g(Y_i)\sum_j\left(\prod_{i\in I}z_i(j)\right)
                         \Delta_I f_j(X;Y).                                  \tag{2}
$$
Here $Y$ are independent uniform alternatives, $X$ has the product base law and $\Delta$ means replacement minus base. Balance kills each missing alternative. At zero use the whole vector of cells with common base. At positive tilt apply the argument to each cell separately and pay the cell count only in the remainder.

### The sign left on a triple

Partition the alternatives by exact word equality. Let $u,\ell,j_3$ count singletons, pairs and triples and let the other block sizes be $b_1,\ldots,b_c\ge4$. Pay $D^{-\ell-2j_3-\sum(b_i-1)}$ for independent uniform block words restricted by an indicator of mutual distinctness. Expand the differences in blocks of size at least four and fix those indices and values at cost $\prod_i (2s)^{b_i}$. **Retain each triple as a single signed word acting on three differences.** Its multiplier is $g(y)^3=g(y)$.

Fix triple row indices. As in 66F (5), reserve disjoint pools $A_1,\ldots,A_\ell$ for the anchors and one pool $V$ for all singleton and copy indices by independent uniform coloring of the remaining rows. Pay $(\ell+1)^{u+2\ell}$ by averaging. With $J,K$ the singleton and copy tuples in $V$, and $R$ the tuple of triple rows, use the vector with components
$$
 F_j(y)=\sigma_j U_{J,Z}\left[
 {\bf1}_{\rm distinct}\prod_{i\in J}g(Y_i)\prod_{b=1}^{j_3}g(Z_b)
              \Delta_{J,K,R} f_j(X;Y_J,y,Z^{[3]})\right].                   \tag{3}
$$
$Z^{[3]}$ repeats each $Z_b$ three times. The indicator also excludes previously fixed words, and $\sigma_j$ absorbs fixed non-anchor signs. The anchor mass on slot $h$ is
$$
 \mathcal T_h=\sum_{i\in A_h}\operatorname{diag}_j z_i(j)
       (\delta_{X_i}/\rho_i(X_i)-U),\qquad
 \Lambda_h=sU+\sum_{i\in A_h}\delta_{X_i}.
$$
Changing base at a replaced anchor gives the first term and an unchanged anchor gives the subtraction. The triple rows are outside these pools. There is one common $F$ for the anchor sum although $F$ can depend on all sampled bases.

We use the squared empirical bound of 66F (7), iterated over slots, which costs
$(C_1 k^{30}H)^\ell(1-t)^{-2\ell}\prod_h\Lambda_h\|F\|_1^2$
as a bound on $\|\prod_h\mathcal T_h F\|_1^2$ off an event of base probability $\le e^{-k^4}$. To recall the proof, for a deterministic section of norm $B$ delete $B>\sqrt{sUB^2/(k^{30}H)}$. At most $6k^{30}H$ samples are deleted with exponentially high probability, so Cauchy bounds them against the empirical part. Bound the removed means by Cauchy and the remaining centered summands by the bounded exponential moment at scale $\sqrt{k^{30}H/(sUB^2)}/4$ after multiplying by $1-t$. Condition separately on all other pools. At most $pH$ marked occurrences, bases, tests, exclusions and active columns still suffice to list the kernels in $k^{O(1)}H$ bits (the $k^{12}H$ allowance of 66F suffices). Repeating a variable in three marked rows adds no further choices. Union over these lists and component signs before removing conditioning. All other operators act on fixed list members in this step.

At fixed copy words the following replacement for 66F (8) holds, suppressing factors $2^{a(u+j_3)+O(a)}k^{O(a)}$ on the main term,
$$
 \|F\|_1^2\ \lesssim\
 \frac{H^{j_3}\prod_{i\in J}h_i}{D^{u+j_3}}
  U_{J,Z}\sum_j|\Delta_{J,K,R} f_j|^2 + N^{-80p}.                            \tag{4}
$$
Indeed assign independent colors to the word domain for the $u+j_3$ odd blocks and require each odd word to have its own prescribed color. The loss is at most $p^p$ (or $a^a$ at order $a$). Keep fixed copy and larger-word exclusions. Order odd blocks by total occurrence weight, at most $3H$ for a triple. Contract from smallest inward weight to largest, first working with independent table signs. At a step of weight $w$, condition on earlier color signs. Fix later alternatives, and on each of at most $2^a$ later corners retain the current and earlier rows of total weight at most $pw$. Contract the tests on those rows and record bases, active column strings, local indices, component signs and exclusions. The list uses $2^a k^{O(1)} w$ bits. Requiring the three alternatives in a triple to agree just restricts the resulting function. The scalar sign exponential moment therefore bounds the current contraction against uniform RMS by $2^{a/2} k^{O(1)}\sqrt{w/D}$ simultaneously, with failure $\le e^{-k^4}$ after increasing the polynomial. Iterate pointwise inside squares, maximizing the signed component sum. At the end at most $2^a$ components occur at the actual corners so squared one-norm costs at most $2^a$ times squared two-norm. Balance costs at most $D+1$ in failure probability. Markov over colors leaves bad fraction at most $N^{-100p}$ on a common good table event. There the crude $2^a$ bound on the bad colors suffices. The case of no odd blocks uses the corner bound directly.

Now drop the exclusions from this nonnegative integral and expand the triple differences by squared Cauchy over their $2^{3j_3}$ corners. Fix the triple bases and alternatives in each resulting term, leaving ordinary differences only on $J,K$. This costs $2^{O(a)}$. Summing the triple indices, **outside** the remaining square root, costs at most $s^{3j_3}$. Each triple thus costs
$$
                \frac{s^3}{D^2}\sqrt{\frac{H}{D}}.                          \tag{5}
$$
This estimate uses no sunflower extraction. The extra signed contraction itself has no logarithmic loss in the exponent of $N$ beyond polynomial factors in $k$ and the indicated corner count. At the old summit the nominal exponent is $-1/3$ instead of zero. At $9/13$ it is $-3/13$. A test on four balanced signs gives $1/16$ against the section $B(y)=g(y)$ and zero if the triple sign is erased. Applying (4) after allowing arbitrary $B$ chosen with the entire table would be invalid. The slice description is essential.

## Loop 3 · Ordered trimming and the resulting degree tradeoff

For each of the $\ell$ copy slots prescribe a dyadic bin $w_i\le h_{K_i}<2w_i$. There are at most $s/w_i$ choices in slot $i$. Put $L_i=2^a k^{30} w_i$. The empirical bound before (4) still uses the full $H$. Only the next bound changes its dictionary.

Let $B$ be any subset of slots, $K$ the surviving tuple with its bins, and $C_{J,K}=\sum_j|\Delta_{J,K} f_j|^2$ on a fixed section from Loop 2. Write
$$
 E_{n,B}=\sum_{J,K}\mathbb E_X U_J
                      \left(\prod_{i\in B}\Lambda_i\right) C_{J,K},\quad |J|=n.
$$
All indices are distinct in $V$ and fresh indices $J$ are unbinned. For a fixed $K$, set $C=C_{\varnothing,K}$. Off base probability $\le e^{-k^4}$,
$$
 \left(\prod_{i\in B}\Lambda_i\right) C
 \le 6s\sum_{i\in B} U_i\left(\prod_{j\in B\setminus\{i\}}\Lambda_j\right) C
             +\|C\|_\infty\prod_{i\in B}6L_i.                              \tag{6}
$$

**Proof.** Process slots in *decreasing* $w_i$, ties broken by slot index. For every fixed prefix of earlier word values, integrate $C$ against the full measures of all strictly later slots. Call the resulting one-word marginal $b_i$ and put $m_i=sU_i b_i$. The test for a sample position is $b_i>m_i/L_i$. At zero mean take no tags. Otherwise the expected tag count is at most $2L_i$. The untagged sample sum scaled by $L_i/m_i$ is a sum of independent variables in $[0,1]$ of expectation at most $2L_i$ for each deterministic candidate marginal, where the expectation bound is on the sum. The exponential chord at one gives count at most $6L_i$ and untagged sum at most $5m_i$ except with probability $\le2e^{-L_i}$.

For that assertion condition on every pool except $i$ and enumerate **all prefix words**, without revealing any earlier successful tests. For each fixed prefix, the earlier differences can be evaluated at their fixed corners. On each of at most $2^a$ corners only current and later copy rows vary, with at most $2pw_i$ occurrences. The same contraction onto these rows and their active columns uses at most $2^a k^{12}w_i$ bits including the bases. The other measures are already fixed. Thus the union bound is valid even for the data-dependent section. Remove conditioning for each slot separately. This step would have cost the largest weight if smaller bins came first.

Partition the integral according to the first slot off its tags, using all uniform mass as untagged. For each retained prefix this contribution costs at most $6m_i$ times the prefix mass. Enlarge the tagged prefixes back to **all** prefixes by positivity, obtaining the full release term in (6). A path retained to the end has branching at most $6L_i$ at depth $i$. The choices may depend on every preceding sample position. This proves (6) without requiring a Cartesian product of the final lists. In the finite replay 424 cases have different second lists on different first-slot branches. Deduplicating repeated words also loses mass.

**Energy recursion.** Fix the copy indices and their alternatives, and the bases outside $V\setminus K$. The vector $G=(\Delta_K f_j)_j$ on the remaining rows has uniform componentwise approximants of row degree $\le d$ and error at most $2^{|K|}N^{-100p}$. The product orthogonal expansion by exact row support $S$ gives, for ordered fresh resamplings,
$$
 \sum_{|J|=n}\mathbb E\|\Delta_J G\|_2^2
       =2^n\sum_S (|S|)_n\mathbb E\|G_S\|_2^2.
$$
A centered factor has two orthogonal copies and a missing row kills the difference. Replacing $U_J$ by the base laws costs $(1-t)^{-n}$. Above $d$ the squared tail before counting is bounded by squared approximation error per component. Summing all indices, components and measures costs at most $(2s)^n(1+4s)4^{|B|}s^{|B|}(2s)^{|B|}$ times $N^{-200p}$. Below $d$ retain the mass of $G$. Consequently
$$
 (1-t)^n E_{n,B}\le (2d)^n E_{0,B}+N^{-100p}.
$$
In a release term of (6) drop the old bin constraint on the released index. It is then a fresh singleton distinct from the other copy rows. All removed pools stay outside $V$. Summing (6), using $C\le4^{|B|}$ and bounding failures by the full masses, yields
$$
 E_{0,B}\le6s\sum_{i\in B} E_{1,B\setminus\{i\}}+
         \prod_{i\in B}(24sL_i/w_i)+N^{-100p}.                              \tag{7}
$$
The ratio $L_i/w_i=2^a k^{30}$ replaces the old $k^{30}H$ in the terminal energy. The energy of the empty section is at most one. Expanding (7) gives at most $(p+1)!$ branches, or $(\ell+1)!$ when retaining the order dependence. Each release costs $12sd/(1-t)$ and each terminal slot $24sL_i/w_i$.

### Accounting and range of the theorem

Cauchy on the indices and bases after (4) gives count factor $s^{u/2}\prod_{i=1}^{\ell}(s/w_i)^{1/2}$ since the sum of singleton weights is at most $s$. The other square is $E_{u,[\ell]}$. The table omits factors $2^{O(a)}k^{O(1)}$ per position. Here $w_i=N^x$, $d=k^C N^\delta$. Each exponent is before the $128p$ discount on $\log s$.

| contribution | cost outside tilt | exponent at $v=(3-\delta)/4$ | power of $(1-t)^{-1}$ |
|---|---|---|---|
| singleton | $\sqrt{sd/D}$ | $(3\delta-1)/8$ | $1/2$ |
| released pair | $s\sqrt{Hd/w_i}/D$ | $-x/2$ | $3/2$ |
| terminal pair | $s\sqrt{H/w_i}/D$ | $-(\delta+x)/2$ | $1$ |
| triple | $s^3\sqrt{H/D}/D^2$ | $-\delta$ | $0$ |
| $b\ge4$ | $s^b/D^{b-1}$ | $1-b(1+\delta)/4$ | $0$ |

The new conditions include $v+\delta\le1$, $2v+\gamma+\delta\le2$, $2v+\gamma\le2$, $6v+\gamma\le5$, $4v\le3$ and $2v-\gamma\le1$. The second and last imply $4v+\delta\le3$. This is tight for these estimates. At $9/13$ the worst five exponents for $b=4$ are $-1/26,0,-3/26,-3/13,-3/13$. No rescaling of the old LP is used.

For $r$ releases the likelihood exponent is $\ell+(u+r)/2\le 3a/4$. The discount on $s$ is at least $64pa$ bits, as the coefficient is $u/2+\ell+3j_3+\sum b_i\ge a/2$. The sign loss and terminal lists together cost at most $a(u+j_3+\ell)/2+O(a)$ bits from the $2^a$ enumerations. All remaining factors including the dyadic bins, choices of partition, order and coloring cost $O_C(a\log k)$. For $1-t\ge N^{-4}$, errors from (4), (7) and the energy tail remain negligible. For example squared additive errors $N^{-80p}$ before the square root lose at most $(2s)^{2p}$ in tuple and measure sums, and even after the root the remaining index counts, powers of $H$, coefficients and tilt are bounded by $N^{12p}$ for large $k$. Empirical failures have the stronger $e^{-k^4}$ bound before crude enumeration. The $4s$ cells at order $p$ fit the discount since $k<(p+1)^2$. Integrating against $(1-t)^{p-1}/(p-1)!$ up to $1-N^{-4}$ costs at most $4\ln N$. On the last interval (2) costs at most $4s^{p+1}2^p N^{-4p}$ after integration. All positive orders sum to $o(1)$.

Thus the sum of the maxima over cells is $2^{O(\sqrt k)}$. A uniform name with independent rows on its fibers hits any projection in that clipping with probability at most $2^{-m}$ times this bound. For $m\ge k/4$ one piece is impossible and four fillings per piece give (1). The lists name used rows locally. Empirical estimates are per fixed tree and law, and only the table events have to hold simultaneously. No union over $m$ is needed. For a full uniform $g$ choose $D/2$ representatives of each sign without replacement. Both signs suffice with high probability and symmetry gives uniformly balanced signs conditional on their union. The full-domain hypothesis survives restriction. For $m<k/4$ program the first label as payload and fix the other rows. Counting simplified formulas gives $T=\Omega(N/\log k)$ with high probability, sufficient since $v\le3/4$.

**Attempt to dispense with the exponent $\delta$.** Balanced parity on $n$ first bits of distinct rows, $n$ a power of two, has a De Morgan tree of $n^2$ leaves, each row with $n$ occurrences. Select one of two payloads by that parity and its complement, costing $2n^2$ address leaves. The two projections force parity cells for any separating columns. Uniform approximation with error $<1/2$ requires row degree $n$ by taking the top parity coefficient. For $n$ the largest power with $2n^2\le s$ the rows are light, and $n=N^{v/2-o(1)}$. This defeats a uniform degree reduction for arbitrary clippings when $v>2/3$. It also saturates the order of the fresh energy at each fixed difference order by the support identity. It does **not** saturate signed contraction or show an upper bound on universal composition. To get an unrestricted improvement one needs a joint estimate using the sign cancellations of high-support cells, or an exclusion of those cells on the useful parts of the cut.

## Loop 4 · What survives for unrestricted binary gates

Use the [65F (17) selector](../seam_65f_centered_bernstein_to_twothirds_and_multiparty_b2/SEAM_REPORT.md). Its two literal records are parity blocks of width $w=\lfloor N/(2n_0)\rfloor$ at $n_0=\Theta(k^2)$ sites each. Write their parities as $U,U+V$ over $\mathbb F_2$. The binary matrix $F$ has $k^2$ rows and restricts to the identity on a set of $k^2$ systematic sites. Reshape $X=FV$ as $k$ words. The selector returns $P_{c(X)}$ with $c(X)=g^k(X)$. The table and payload have $N$ bits each.

### Three proposed transfers

* **Routing.** In #379 *The matrix multiplication exponent is nine fourths*, Lemma 4.1 requires a field without ports in the sense of Section 4.2 of that paper. On a fixed trivalent topology with $r$ input and $r$ output bits, every permutation in the support must be realizable as $r$ independent equality wires by some choice of local tables. Each input must have uniform destination on its own set of $q\ge2$ outputs. The Hadamard-space minimax then gives size $\Omega(r\sqrt{\log q})$. In particular a formula for `Tag(a,a)`, with $q=2^a$ records, after fixing tags to a permutation, realizes $r=aq$ independent bit equalities. Compile each binary gate to its deterministic graph tensor and copy each repeated input with binary equality forks, pinning the output to one. Summing the internal wires counts exactly one valid execution on acceptance. The topology has size $O(L_f+aq)$, so $L_f=\Omega(qa^{3/2})$ **under the no-ports hypothesis**. A field has ports if bounded-degree regular graphs of unbounded order admit a common Poincaré bound on mean squared distances for all placements in its Hadamard spectral spaces. We make no assumption that a particular finite field lacks them. Theorem 2.2 instead gives volume $>t(2a\,2^a)a^\sigma$ for all sufficiently large $a$, some $\sigma>0$ depending on the finite field, $1\le t\le2^a$, for the product of $t$ list-distinctness tests on $2^a$ words of $2a$ bits. The same compilation gives that order of formula lower bound unconditionally for that family. The reduction in Section 4.1 of that paper constructs the tagged test from **two distinctness tests**, in that direction. At a fixed address even adding an equality output bit to a single selector gives flattening rank 2 across payload versus output. The permutation tensor has rank $2^r$ across the record-value versus payload cut. Local maps across that cut cannot supply the missing rank.
* **Dyadic placement.** In #379 [*Paths, trees and grids separate Valiant’s hierarchy*](https://github.com/openai/math/blob/main/preprints/Paths-trees-and-grids-separate-Valiants-hierarchy-November-24-2026/paper.pdf), Lemma 6.2 extracts the formal coefficient tensor choosing one variable from each of $d$ slots of a depth-$a$ binary arithmetic formula over a field. There are at most $4^d d!(a+1)^{d-1}$ summands. Each is a local image of the shared addresses $\bigotimes_s\Delta_{B_s}(2^{\ell_s})$ on an ordered full binary split tree with $\sum_{s:v\in B_s}\ell_s\le a$. For a connected graph on $d\ge2$ slots, Lemma 6.3 displaces each leaf by $z_v=\sum_j(j/d)a_{C_j(v)}/\|a_{C_j(v)}\|$ over dyadic $j\le d/2$, where $a_C$ is the sum of signed edge axes and clusters greedily merge maximal subtrees of size at most $j$. Its width bound $C_0 |B_s|/d$ prices all the addresses at most $C_0a$ and the shortening is $\ge c_0\log d$. On the four-vertex path in path order the probe gives exactly $3/2+\sqrt2/2$ for the shortening before scaling. The obstruction precedes placement. Over $\mathbb F_2$ the binary AND formula $x\land x\land y$ has formal polynomial $x^2y$, with coefficient zero at $xy$. Its Boolean function has multilinear coefficient one there. Boolean agreement alone does not identify the tensor to which Lemma 6.2 applies. The planar rigidity results of Cao–Qi–Wang also require the relevant field and matrix structure. For instance their Theorem 1.1 assumes characteristic different from two and $n\ge100$ for the Walsh sign matrix of order $2^n$, which reduces to all ones in characteristic two.
* **Affine elimination.** [Braulov et al., *Explicit Lower Bounds on Multiplicative Complexity*, Lemma 3.4](https://arxiv.org/abs/2612.22834v1) gives a $j$-flat containing any specified pair and making $T:\mathbb F_2^n\to\mathbb F_2^d$ affine when $1\le j\le n$ and $C_\wedge(T)\le n-j$. For a first gate $AB$ with affine operands, a relation fixing $A,B$ individually or $A+B$ handles every pair. Precisely 40 of 64 ordered three-point operand patterns lie on a line. On each of the other $4\cdot3\cdot2$ patterns an affine flat retaining the three input points retains their sum. The operand images are then all four points. The gate values sum to one, whereas an affine output would sum to zero. **No codimension suffices** for those triples. Interpolation on just the three points overlooks the fourth. Moreover, after fixing the address the selector is linear in the payload, precluding a directional-disperser argument on that entire cube.

### A direct count that needs no auxiliary wire decoder

Let $B$ be a block of address variables, with $r_B$ occurrences. As all other inputs vary, write $M_B$ for the number of different Boolean functions on $B$ obtained. For $r_B\ge1$,
$$
                         M_B\le (5^{r_B}+3)/2.                              \tag{8}
$$
Contract all unary chains on the fixed induced binary skeleton, allowing every unary map independently, even at its root. A single leaf gives one nonconstant class modulo complementation. At a binary join with $u,v$ nonconstant classes on the two sides, at most $u+v$ classes come from fixing a child. For each nonconstant pair there are at most four classes from its two polarities on each side, since the gate is fixed and final complementation is free. Thus $1+4u_{\rm parent}\le(1+4u)(1+4v)$. Reintroduce both output polarities and the two constants. This proves (8). It is sharp for the relaxed skeleton with distinct variables and AND at all joins. Nonconstant pairs give nonempty proper product rectangles, determined by the two supports. Their complements are not product rectangles since both projections of such a complement are full. These products depend on both sides and so are separate from the one-sided classes. The induction is exact.

More generally use any family of blocks with nonnegative weights $\lambda_B$ such that each address variable is covered to weight at most one. Discard blocks with $M_B\le2$. Summing (8) gives
$$
 L_{\rm addr}\ge\sum_B\lambda_B\log_5(2M_B-3).                              \tag{9}
$$
Any block on which fixing the other addresses gives $M$ different names has at least $2^M$ subfunctions by programming the payload. This works with $g$ already fixed.

In particular fix **any** $g$ depending on every input bit. For each bit position $j$ choose an edge where $g$ changes in direction $j$. For each literal record and parity layer $1\le t\le w$ take the $k$ variables at that layer at systematic sites $(i,j)$, one per word $i$. Fix all other sites and layers so that word $i$ varies on the chosen edge. The identity columns of $F$ make these variations independent. The name is a bijection on the block, even if every output coordinate is complemented. All $2kw$ blocks are disjoint and the full payload is free. Therefore
$$
             \boxed{L_{\rm addr}\ge
                   2kw\,\lceil\log_5(2^{N+1}-3)\rceil.}                     \tag{10}
$$
For the explicit selector with the table as input, parity alone suffices as a restriction. Uniform balanced tables depend on all coordinates with high probability by counting tables that repeat on the $N/2$ edges in one direction. This also permits the same fixed table in Loop 5. The result is at the Nečiporuk scale. The packing count does not supply a repeated charge on the same variable.

## Loop 5 · A conditional transfer for arbitrarily long adaptive descriptions

### The allowed observation

Use 66F's least-used restriction on each parity block, any of its affine completions from uniform $X$, and its cut into $Q\le\max(1,12L_f/(wS))$ pieces with at most two child holes. Set
$$
 l=\lceil k^{1/4}\rceil,\qquad \sqrt k/2\le h\le2\sqrt k,\quad
 S=\lfloor N2^{-h-3l}\rfloor,\quad
 1\le b\le h/2,\quad r=\lfloor h/b\rfloor,\quad W=Sk^{14},                  \tag{11}
$$
with integers $h,b$. Write $\mu$ for uniform address law and $\mu_i$ for the law conditioned on $c(X)=i$ at a balanced $g$. Fix two distinct payloads and such a differing name $i$. At every wire allow an address-dependent relation on the two Boolean outputs, requiring equality or a subset thereof at the root. The event $E_v$ is that **some** assignment of child pairs in their relations gives an output pair outside the local relation. For leaves use the empty assignment. On $c=i$ at least one failure occurs by induction on the actual executions.

At each piece separately consider an envelope $B_v\supseteq E_v$. One can take $B_v=E_v$. Allow a single exceptional set $Z_0$ with $\mu_i(Z_0)\le\eta<1$. Outside $Z_0$ require, for each $v$, disjoint nonempty cells $\Omega$ covering those points, on each of which we have the following properties. Cells can extend into $Z_0$ if they remain disjoint and the description works on the whole cell.

1. A single cell, its conditional uniform sampler and the predicate $B_v$ there have a joint description of at most $W$ bits under a fixed decoder without a table oracle. The decoder can be computationally unbounded. This condition is per cell. **There is no sum of code lengths over cells, no global description of the partition and no common partition across pieces.**
2. The sampler supplies rows in successive bundles of size at most $b$, each row exactly once. At any given prefix, choose the next bundle and maps before drawing its fresh symbol $y$, uniform from a set of $M\ge N2^{-l}$ symbols. Each row in the bundle is an injective function of $y$ and the values within the bundle at that $y$ are pairwise distinct. The prefix may determine the order, the maps and the domain. The final law must be exactly uniform on $\Omega$. Duplicate values in **different** bundles are allowed.

For example, refine just the observation transcripts for the output wire and its at most two children at this piece, then decode their relations at a leaf. If the transcript cells and samplers have short descriptions and leave the indicated choices, the relations at each leaf can be arbitrary constants or have the old separate $Sk^{12}$ codes. The two fixed-payload piece tables add only $O(1+S\log k)$ bits each from their live skeletons and the affine completion adds polynomially many bits. A predicate of an entire transcript can be chosen *after* seeing $g$. No bound on the size of the tree of those choices is needed. Testing the three transcripts separately without checking their intersections would be incorrect.

### Uniform transfer theorem

With probability $1-o(1)$ over balanced $g$, simultaneously for all these choices, if $\epsilon_v\ge\mu(B_v\setminus E_v)$, then
$$
 \boxed{\quad \sum_v(\mu(E_v)+\epsilon_v)
       \ \ge\ (1-\eta)^{r/(r-1)}(32Q)^{-1/(r-1)} .\quad}                   \tag{12}
$$
In particular $b=1,\eta=0,B_v=E_v$ retains the full right side of 66F (18). We prove this from elementary moments, since uniformity across the huge adaptive decoder is the main issue.

Fix one description, name and parameters. For any family $\mathcal G$ of at least $2^{N-R}$ balanced tables, $R=\lfloor N2^{-h-2l}\rfloor$, define
$$
 Z(X)=\mathbb E_{g\in\mathcal G}\,2^k{\bf1}_{g^k(X)=i}.
$$
We show $\mathbb E_{\mu\mid\Omega} Z^r\le32$. First draw $r$ independent **unconditioned** random sign tables. At a fixed sampler prefix with bundle size $a\le b$, each symbol passes all prescribed signs in the bundle on all replicas with probability $p_0=2^{-ar}$. This uses distinct words within a symbol. For the dependence graph on symbols, an edge means the two sets of words intersect. A symbol meets at most $a^2$ symbols including itself, by injectivity in each row. Greedily color with $K=k^2+1$ colors. Within a color the indicators are independent.

With $\xi=k^{-2}$, the probability of more than $(1+\xi)Mp_0$ passes is at most
$$
 K\exp[-\xi^2 M p_0/(3K^2)] .                                               \tag{13}
$$
Indeed some color must exceed its mean by $\xi M p_0/K$. Apply the upper Bernstein bound for independent indicators with variance at most $Mp_0$ (or expand their exponential moments). There are at most $kN^k$ prefixes since each step has at most $N$ children. Now condition the replicas to lie in $\mathcal G$, at cost at most $2^{rR}$. Since $Mp_0\ge N2^{-h-l}$ and $2^l$ dominates every polynomial in $k$, after the union and conditioning the probability of any violation is $o(2^{-kr})$. This argument requires no independence of different prefixes.

On good replicas the conditional expectation of $2^{ar}$ times the pass indicator is at most $1+\xi$ at **every** prefix. Backwards induction through at most $k$ bundles bounds the conditional mean of the whole product by $(1+\xi)^k$. On bad replicas use $2^{kr}$. Averaging proves the claimed moment, including when a later bundle reuses a word value from an earlier one.

For the fixed local predicate $B$ on $\Omega$, if at least $2^{N-R}$ balanced tables violate
$$
 \mathbb E_{\mu\mid\Omega}
   [2^k{\bf1}_{c=i}{\bf1}_{B}]
       \le 32^{1/r}\mu(B\mid\Omega)^{1-1/r},                                \tag{14}
$$
take them for $\mathcal G$. Hölder and the moment contradict the strict average violation. There are at most $2^{W+1}$ codes, $N$ names and polynomially many parameter choices. Conditioning on balance costs at most $N+1$, and $R/W\to\infty$. Thus (14) holds simultaneously. Weight it by $\mu(\Omega)$, sum disjointly and use concavity, adding a zero contribution on the uncovered set. The left is the mass under $\mu_i$ on those cells since balanced names have mass $1/N$ under $\mu$. We obtain
$$
 1-\eta\le \sum_v\mu_i(B_v\setminus Z_0)
 \le 32^{1/r} Q^{1/r}\Big(\sum_v\mu(B_v)\Big)^{1-1/r}.
$$
This proves (12). In particular there is no artificial factor for the number of cells.

### Size, disclosure and a sharp warning

If $d_{\rm eff}$ bounds $Q^{-1}\sum_v\sum_i\mathbb E_P[\mu(E_v(P,P\oplus e_i))+\epsilon_v(P,i)]$ with a common upper bound $\eta$, averaging and solving (12) gives
$$
 Q\ge (1-\eta)32^{-1/r}(N/d_{\rm eff})^{1-1/r}.
 \qquad L_f\ge wS Q/12\quad\text{when the first lower bound exceeds one}.   \tag{15}
$$
At $h=\lceil\sqrt k\rceil$, fixed $b$, $\eta=o(1)$ and $1\le d_{\rm eff}\le N/2$, this gives $\Omega_b(N^3 2^{-(1+b)\sqrt k-3l}/(k^2d_{\rm eff}))$. It is the **average failure budget** in (15) that remains to be controlled. A length bound on a conditional decoder does not do this.

For a concrete disclosure, partition the $k$ words into bundles of size at most $b$. Give every difference from the first word of its bundle, in $\mathbb F_2^k$. Conditional on those shifts each first word remains uniform and independent. On distinct shifts all requirements hold, even with an arbitrary joint predicate of the shifts. Discard addresses with any same-bundle coincidence. Under $\mu_i$ two independently drawn words match with probability at most $2/N$, so $\eta\le k(b-1)/N$. At $b=2$ this can disclose $\lfloor k/2\rfloor k$ address bits. The $2^{2^{k\lfloor k/2\rfloor}}$ predicates are distinct since the shift map is onto. Most have no $Sk^{12}$-bit description. This is a strict enlargement. The same proof handles adaptive choices of disjoint bundles based only on earlier observed shifts, discarding any repeated word at cost $\eta\le k(k-1)/N$. At $b=1$ one can instead disclose up to $l$ bits per row by adaptive independent linear queries on that row, retaining affine sets of size $\ge N2^{-l}$. For example two bits per row already give $2^{2^{2k}}$ different terminal predicates for large $k$.

A large total cell size does not suffice by itself. Revealing a whole row allows the decoder to test its label by an arbitrary predicate. Revealing all rows permits the exact minimum below. The new proof spends its entropy allowance at the **next bundle**, including every conditional history.

## Loop 6 · Resolve the incoming TRY and attack the hypotheses

**PORT: `66X.adaptkern → 66F.kernb2` with conditional address choices.** For $b=1$ consider arbitrary adaptive matrix queries over $\mathbb F_2$ returning the **entire** kernel. Permit affine entries mixing many rows. At a local event refine the three relevant observation paths by the values of all entries. It suffices that for each address row, along each reached joint path, the span of the linear parts involving that row have dimension $\le l$. Indeed refine further by the values of those rowwise linear forms separately. This can be done along the path, since those values force all the entries and hence the next query. The final rectangles are products of affine sets of size at least $N2^{-l}$. A row basis and its values describe each rectangle in polynomial space in $k$, irrespective of path length. The relation values can be arbitrary functions of the original kernel transcript or given by short terminal codes. Therefore (12) applies with the original moment and zero exceptional mass. This permits different trees on neighboring wires subject to the **joint** rank condition. At larger $b$, the shift disclosure in Loop 5 itself is a full-kernel observation, since $[I\mid D]$ encodes the vector of disclosed differences $D$ in its unique nonzero kernel vector.

For the [66X, Loop 1](../seam_66x_high_chain_mass_ac0p_and_shared_score_or/SEAM_REPORT.md) variance step, write a local failure as an OR of subevents and enlarge groups to envelopes whose union is $B_v$. On each address there designate the first true envelope, giving regions $D_{vj}$. Let $Y_{vj}$ be a nonnegative weighted sum of the original indicators in that group. With $c_{vj}>0$ take
$$
 \epsilon_v=\sum_j\mu(D_{vj})
   \mathbb E_\mu[(1-Y_{vj}/c_{vj})^2\mid D_{vj}].                           \tag{16}
$$
Omit null regions. On a missed point the designated summand pays one, which proves the needed bound for (12). Choosing a positive conditional mean gives relative variance. This is measured under **uniform** addresses. The enlarged tests have to pass (14). Requiring only small variance on the named fiber would not bound the uniform cost added by enlargement. In a multistage replacement sum the errors on reached regions up to the first miss. Sum costs separately across pieces, even when their envelopes overlap.

**STOP: the 66X containment tail plus dense-group concentration alone cannot imply (18).** Flatten $X$ into $n=k^2$ bits. Observe the kernel of the affine matrix
$$
                           M(X)=[I_n\mid X].
$$
It is the line generated by $(X,1)$. In [66X (3)–(5)](../seam_66x_high_chain_mass_ac0p_and_shared_score_or/SEAM_REPORT.md) the excess floor is one, $A_1=1$, and $A_j=0$ for $j\ge2$ on every nonempty conditioning. This is one query with dimension budget at least $n+1$, excess budget one, and exact kernel reconstruction below every positive overflow cutoff. After this answer an arbitrary predicate can return the actual pair of outputs at every nonroot piece. At the root require equality. Nonroot tests never fail, and for a payload flip the root fails exactly when the name is the flipped coordinate. Conversely actual execution forces a failure there for **every** choice of relations. Thus the unrestricted minimum is exactly $1/N$. Take the root event as its own envelope, even with many identical positive copies in the group. Its relative variance on the designated region is zero. The observation defeats (18) whenever $32Q<N^{h-1}$. This regime occurs asymptotically, since the explicit selector has a polynomial-size direct formula by expanding the parity, table and payload lookups. The observation fails our next-bundle condition. No simulation error estimate alone repairs this.

**Finite attacks.** Use $k=4$ and $g(x)=x_2\oplus x_0x_1$ with low bit numbered zero. For words $x,y,z,t$ first read the kernel of the one-column matrix $x\oplus y\oplus1$, then that of $z\oplus t\oplus a$ with $a=2$ after a zero first column and $a=3$ otherwise. Each of the 16 names has transcript counts $(3600,240,240,16)$ on the 65,536 addresses. All 16 transcript predicates preserve the name distribution. For the opposing full observation the probe recovers 65,536 different lines and 4,096 occurrences per name. On a three-piece masked XOR test at $h=3$ the ratio $32Q(1/N)^{h-1}=3/8<1$. This is a finite control of the local relations and the numerical inequality, without a large-$k$ cut assumption. The variance fixtures give (miss fraction, relative variance) equal to $(0,0),(1/4,1/2),(1/2,1)$. A separate two-replica enumeration on four words compares the square of the mixture with all ordered pairs of balanced tables.

### Replay and audit

Run from the repository root.

```sh
d=rhofloor/sketches/blueprints/seam_68f_cat0_tensor_comp_and_uncapped_b2
p="$d/probe_seam68f.py"
taskset -c 6 python3 "$p"
taskset -c 6 python3 -O -W error -B "$p"
taskset -c 6 ./tools/mutate "$p" --data-checks --check-opt
taskset -c 6 ./tools/mutate "$p" --seed 68 --limit 16 --check-opt
```

* Source SHA-256 `30ba69419583e9dfeedc669e05a048a1c532f67117c7bb2d25af94f1ebcf55a8`. Ordinary and optimized executions returned zero, with empty stderr and byte-identical 452-byte stdout, SHA-256 `03d4ef52b4d4375060a5f0b3da9e9739823d09ded4684e279d8407bf6e7189e9`.
* Both modes killed **46/46** targeted corruptions at the intended checks and **16/16** sampled source edits by exception out of 1,603 candidates. Earlier edits survived when a zero numerator hid a denominator mutation, a Boolean idempotence masked formal degree loss, and an altered adaptive branch preserved aggregate counts. The final checks share the actual volume with a nonzero test, track formal multiplicities and evaluate outside the Boolean cube, and compare each kernel declaration with the intended branch. Signed-vector entries are checked against a separate bit unpacking.
* The replay covers 159 price and bin choices, 1,023 nonempty combinations of cost counts, 256 signed two-slot arrays, 8,192 ordered trimming cases (380 need the terminal term), all 196 ordered full binary split trees through seven leaves starting at two, 274 nonzero raw differences and all parity masks at widths 1, 2, 4 and 8, and the 16 binary gates on the balanced skeletons through five leaves. It checks the 24 four-record permutations on 256 payloads, both affine pattern counts and the transcript controls above.
* Finite checks do not certify the asymptotic probability estimates or the imported lemmas. Review should focus on the shared triple word in (3)–(4), removal of the tagged prefix in (6), and the order of the replica conditioning in (13)–(14). There is no unrestricted gain over $2/3$ here and no unrestricted explicit $\omega(N^2/\log N)$ lower bound. No Lean changes or formal verification are claimed.
