# Seam 49W · Counting threshold circuits by the inputs that contribute

Stage 1 research report, December 2026. Claims for independent audit. Logarithms are binary. The [probe](probe_seam49w.py) tests small cases. The asymptotic claims rely on the proofs below. No claim of priority or formal verification.

## Results

Fix rational $0<\epsilon<1$. Size may be **quasipolynomial**, including descriptions. In fact throughout the main results we allow
\[
 \lambda=\lceil\log(n+2)\rceil,\qquad
 S(n)=2^{\lambda^{\lceil\log\lambda\rceil}},\qquad K=\lfloor n^{2-\epsilon}\rfloor .
\]
This explicit envelope dominates every fixed quasipolynomial and $\log S=n^{o(1)}$. The constants below need not be uniform in $\epsilon$.

* **A. Deterministic exact counting.** For $\mathrm{THR}\circ\mathrm{THR}\circ\mathrm{THR}$, let $d_j$ count inputs of middle gate $h_j$ (at least one). An immediately usable sufficient condition is $\sum_{j:h_j(x)=1}d_j\le K$ **on every input**. No weight restrictions at any layer. Thus even the static condition of at most $K$ middle input wires works, with no charge to this budget for bottom fan-in. In particular this gives #SAT for depth-three majority with $n^{2-\epsilon}$ total wires. For depth two one may take $d_j=1$. Loop 2 gives a stronger condition per binary position, with input-dependent charges even inside the middle gates. It can allow all $S^{\Omega(1)}$ top inputs to fire at once.
* **B. Deterministic CAPP.** A different sufficient condition is $\max_j d_j\le K$ and
  \[
                     \sum_j d_j\, I(h_j)\ \le\ n^{3-\epsilon},            \tag{1}
  \]
  with $I$ uniform total influence on the original inputs. This permits arbitrary real top weights and dense simultaneous firing. The error is at most $n^{-\epsilon/2}$ for large $n$. A measured tail in place of (1) gives an explicit accuracy tradeoff. For depth two this recovers the $5/2-\epsilon$ gate exponent and allows much larger banks at small total influence.
* Both algorithms handle **any fixed Boolean combination** of a constant number of instances, including XOR of two and signed triples. Time is $2^{n-\Omega(n^\delta)}$ for a fixed $\delta>0$. They extend to bottom features such as conjunctions of arbitrarily many threshold tests or of linear MOD 6 tests. Loop 5 gives a smaller positive power budget for general $\mathrm{ACC}^0[6]\circ\mathrm{THR}$ features, including $\mathrm{MOD}_6\circ\mathrm{AND}$ and $\mathrm{MOD}_6\circ\mathrm{THR}$.
* **C. Algorithmic lower bound.** There is one advice-free language in $\mathrm E^{\mathrm{NP}}$ and a fixed $\eta>0$ such that at infinitely many lengths every circuit in the union of A and B, including the stronger versions specified below, has uniform error greater than $\eta$. Thus in particular no quasipolynomial family in that union computes it. This is a structured superpolynomial separation with arbitrary top weights. We use a direct proof with a short PCP and a PCPP. It also handles (1), which can fail badly on individual address restrictions.

The dynamic conditions refer to a representation. No general polynomial-size separation for unrestricted depth two, depth-three majority, or the modular targets follows. No larger unrestricted gate or wire exponent than the depth-two literature is claimed. In particular the general depth-three **counting** result should not be read as an improved wire lower bound for majority-output circuits.

### Baseline audit

1. [Williams, Theory of Computing 2018, Theorems 1.1–1.3 and 1.5](https://theoryofcomputing.org/articles/v014a017/v014a017.pdf) separates **truth-table printing** for $\mathrm{SYM}\circ\mathrm{ACC}\circ\mathrm{THR}$ from **counting** for $\mathrm{ACC}\circ\mathrm{THR}$. The NEXP separation there is for the latter. The stated premise about a general $\mathrm{SYM}\circ\mathrm{THR}$ separation is incorrect. Even polynomial-size $\mathrm{MAJ}\circ\mathrm{MAJ}$ does not follow by that argument. See also [Chen–Williams, Theorems 1, 3, 5, 8](https://drops.dagstuhl.de/storage/00lipics/lipics-vol137-ccc2019/LIPIcs.CCC.2019.19/LIPIcs.CCC.2019.19.pdf) on the accuracy and size quantifiers. The [ACC separation](https://doi.org/10.1145/2559903) and [Murray–Williams easy witness results](https://people.csail.mit.edu/rrw/easy-witness-nqp.pdf) have different targets.
2. [Kane–Williams, Theorems 1.1 and 1.3](https://arxiv.org/pdf/1511.07860) already rule out $o(n^{3/2}/\log^3 n)$ gates and $o(n^{5/2}/\log^{7/2} n)$ wires for an explicit function against $\mathrm{MAJ}\circ\mathrm{LTF}\circ\mathrm{LTF}$ under their majority convention. So a linear or slightly superlinear wire lower bound for that model is not open. A polynomial-weight top charged once per distinct predecessor need not preserve this quantitative majority budget. [Chen–Santhanam–Srinivasan](https://theoryofcomputing.org/articles/v014a009/v014a009.pdf) give the small superlinear wire regime at general constant depth. [Chen–Tell](https://eccc.weizmann.ac.il/report/2018/199/) study bootstrapping across depths.
3. [Tamaki](https://eccc.weizmann.ac.il/report/2016/100/) and [Alman–Chan–Williams, §§7–8](https://tmc.web.engr.illinois.edu/thr8_16.pdf) are the subquadratic depth-two predecessors. ACW also give randomized SAT at top and middle fan-in $O(n^{6/5-\epsilon})$ in Theorem 1.9. A counts exactly, deterministically, under a different aggregate constraint. [Chen–Tal–Wang, Theorem 6.1 and Corollary 6.2](https://eccc.weizmann.ac.il/report/2026/039/) give deterministic $o(1)$-error XOR-CAPP and $\mathrm E^{\mathrm{NP}}$ hardness for $O(n^{5/2-\epsilon})$ unrestricted depth-two gates. Their theorem uses $2\epsilon$ slack for the algorithm and then rescales.
4. The [near-cubic wire report and author update](https://eccc.weizmann.ac.il/report/2026/167/) are not the end of the comparison. Nag's preprints report [exponent $7/2$ for wires](https://doi.org/10.5281/zenodo.23925761) for both top types and [near-cubic gates and near-quartic wires](https://github.com/devnag/wire4_gate3/blob/main/paper/paper.tex) for symmetric tops, with different correlation guarantees. The latter uses a witness-assisted certified estimate and charges weights in its integer extension. See the [version and scope notes](https://devnag.com/). These comparisons are to stated results. None of those proofs or their formalizations is a premise here.
5. The polynomial tools have substantial precedent. See [Srinivasan](https://drops.dagstuhl.de/storage/00lipics/lipics-vol024-fsttcs2013/LIPIcs.FSTTCS.2013.201/LIPIcs.FSTTCS.2013.201.pdf), [symmetric probabilistic degree](https://arxiv.org/abs/1910.02465), [limited randomness for small thresholds, §3](https://eccc.weizmann.ac.il/report/2024/130/), and [Limaye–Srinivasan–Srinivasan, Lemma 9 and §3](https://drops.dagstuhl.de/storage/00lipics/lipics-vol345-mfcs2025/LIPIcs.MFCS.2025.67/LIPIcs.MFCS.2025.67.pdf) for counting via probabilistic rank. For a different notion of sparsity, [Vyas–Williams](https://arxiv.org/abs/2001.07788) bound the number of accepted Hamming **weights** of a symmetric output. The claims to audit here concern the per-input composition, the anchor comparison and the transfer of the average charge. Each is proved below.

## Loop 1 · Why direct rounding and matrix printing miss the count

Use Boolean inputs and $[\sum w_i x_i\ge\theta]$, including equality. A real gate on $m$ inputs has an equivalent integer representation with $O((m+1)\log(m+2))$ bits per entry. Separate the two finite score sets strictly by moving the bias, rescale to margins at least one, split signed unknowns into nonnegative parts, and take a basic feasible solution of the resulting pointed system. Cramer's rule and the determinant bound for a square matrix of dimension $O(m)$ with entries of magnitude at most one give the claim after clearing a common denominator. Constants are immediate. This is existence for nonuniform lower bounds. Algorithms read explicit binary integers, or rationals cleared exactly, never an oracle for reals. For a digit condition the **supplied** representation matters. For the unsigned activity and influence conditions the normalization leaves the relevant Boolean functions and incidences unchanged.

The symmetric lookup of an unweighted population has $m+1$ addresses. Powers of two already give $2^m$ distinct subset sums on independent bits. This defeats literal tabulation, even though those particular weights are easy by comparison. Also, printing all $2^n$ bits takes at least $2^n$ bit operations even for one simple gate. A counting algorithm needs a way to aggregate before printing.

**Best possible generic rounding envelope.** Preserve any heavy terms exactly. If the sum of the absolute errors in the remaining coefficients and bias is $r$, the error of the resulting acceptance probability is bounded by $\Pr[|G(x)|\le r]$ for original signed score $G$. For grid mesh $\Delta$ and $l$ rounded coefficients including the bias when rounded, $r\le l\Delta/2$. The triangle inequality proves this without independence. For an absolute worst-case example let $b$ be a balanced bit and take $G=H b-H b-\tau$ with $H$ a grid multiple and $0<\tau<\Delta/2$. Bias rounding gives the opposite answer everywhere. Even with exact bias, use $G=H b-H b+\tau x_1-\tau/2$ and round only the small coefficient. The probability error is $1/2$. More substantively, on a central Hamming layer the gates $[|x|\ge i]$ and $[|x|\ge i+1]$ can differ only on that layer, despite distinct truth tables. Two families of distinct, balanced-up-to-$o(1)$ thresholds can be paired as $g,1-g$ with equal positive coefficients. Each pair sums to one. Arbitrarily many equal light coefficients can therefore give a point mass, with largest normalized coefficient tending to zero. Add an independent tiny deciding bit as above. Even nonnegative weights and a regular coefficient vector give no Littlewood–Offord or normal-approximation guarantee on these dependent features.

A separate obstruction uses distinct gates with no complement pairs. For fixed split inputs $u,v$ representing $d$-bit integers, $[u\ge v]$ has an order-$2^d$ unit lower triangular bit matrix. Every exact sum of separable products requires at least $2^d$ terms, attained by the columns. A degree-one threshold on the differences still computes the comparison. This is a rank obstruction to one expansion, not an approximate counting lower bound. We next keep the comparison and count its binary inputs.

## Loop 2 · Count only what contributes, at both layers

Call a bottom feature a threshold, a linear MOD 6 test, or any fixed-depth AND/OR/NOT circuit on such tests. Fan-in and sharing are allowed. Parity of literals is also a linear MOD 6 test by tripling coefficients. Direct input wires can be represented by identity features. For a plain depth-three circuit use one threshold per feature. Write
\[
 h_j=[\sum_i a_{ji}g_i\ge b_j],\qquad
 F=[\sum_j w_j h_j\ge\theta].
\]
Let $d_j=\max(1,\#\{i:a_{ji}\ne0\})$ after merging parallel edges. Constant middle gates can be removed. At depth two use identities. General signed coefficients use the binary digits of absolute values in separate positive and negative columns. The bias is handled by the final comparison.

**Precise A.** For each $j$ and input $x$, count the true $g_i$ in each signed digit column of $a_{ji}$. Set $c_j(x)$ equal to the maximum of one and all those counts. For every signed digit column $P$ of the top weights require
\[
             \sum_{j\in P} c_j(x) h_j(x)\ \le K .                 \tag{2}
\]
Ignore zero top weights. This covers the introduction since $c_j\le d_j$. For arbitrary top weights one can replace every $P$ by the whole bank. At depth two (2) charges only simultaneous ones in a digit column. For instance all bits of a long bank of thresholds can fire simultaneously with powers of two as top weights. One may also superimpose up to $K$ overlapping contributions per bit with arbitrary carries. With completely unrestricted weights, an address selecting one of many banks of $K$ gates gives another example. Conjoin an address equality with a data threshold by subtracting a sufficiently large multiple of the address Hamming distance from its score. The result is still one threshold. These examples witness width, not function lower bounds.

### A small-count primitive

For $m$ Boolean inputs, a cap $1\le D\le S^{O(1)}$ and accuracy $2^{-v}$, compute the exact count if at most $D$ and a distinguished overflow otherwise. Here and below $\ell$ bounds $\log(m+D+2)$ and all similar description logarithms, $R$ is an even integer sufficiently large compared with $v+\ell$, and field computations of the approximants are over $\mathbb F_2$. The following elementary construction uses $O(R\ell^2)$ random bits and degree $O(\ell R^2\sqrt D)$ for one-hot output including overflow. It is pointwise correct except with probability $2^{-v}$, simultaneously over the outputs.

Start with the input set. At each of $L=\lceil\log(m+1)\rceil$ steps thin the preceding set by a fresh $R$-wise independent fair mask on the original positions. One may use a degree-below-$R$ random polynomial at distinct points of a binary field with at least $2m$ elements and take one coordinate bit. Vandermonde interpolation gives the stated independence. Write $s_i$ for the count of ones after step $i$. Conditional on the preceding set of $s$ ones, $s-2s_{i+1}$ is a sum of $s$ limited-independent signs. Its $R$-th moment is at most $R^R s^{R/2}$ for $s\ge1$ by pairing equal indices in the surviving products. Thus except with probability $2^{-R}$,
\[
                         |s-2s_{i+1}|\le 2R\sqrt{s}.
\]
The zero case is exact. At the last level the indicators of survival across all masks are still $R$-wise independent across positions. For $m\ge R$,
$\Pr[s_L\ge R]\le {m\choose R}2^{-LR}\le1/R!$, and for $m<R$ this event is empty.

Set $D_0=\max(D,R^2)$ and take the least power of two $p$ strictly greater than $16R\sqrt{D_0}+32R^2$. Work at cap $D_0$, finally merging all counts above $D$ into overflow. The degree bound is
\[
                         O((L+1)p)=O(\ell R^2\sqrt D).                       \tag{3}
\]
At every level all residue indicators $[s_i\bmod p=a]$ have degree $<p$. Indeed the elementary symmetric polynomial of order $2^b$ returns the $b$-th bit of the count, by comparing coefficients in $(1+X)^{s_i}=\prod_{b:(s_i)_b=1}(1+X^{2^b})$ over $\mathbb F_2$. Multiply the bit or its complement for each low bit. This also works at the final level, where the residue gives the whole count on the good event.

Decode backwards. In this paragraph rename the working cap $D_0$ to $D$. If the child overflowed so did the parent. Otherwise with child count $t\le D$ the good event implies $\sqrt{s}\le R+\sqrt{R^2+2D}\le 3\sqrt D$, so $|s-2t|\le 6R\sqrt D$. There is at most one candidate with the specified residue in that interval. Missing candidates default to overflow. Start from the final clipped residue, then use this deterministic transition on the previous one-hot state and the current one-hot residue. Each output is a sum of products of one indicator of each kind. Thus degrees **add** over levels, and the good event suffices even when the true count is far above the cap. The union error is at most $L2^{-R}+1/R!$. The state tables, masks and elementary symmetric polynomials have polynomial-size arithmetic circuits (use the elementary symmetric recurrence). The construction has polynomial cost in $m,D,R$ before expansion. Empty columns have constant output.

### Exact addition of the counts

Given a vector of true binary-position counts bounded by $M$, the signed comparison needs only a fixed-depth Boolean circuit of size $2^{O(\log^2(S+2))}$ when all lengths and $M$ are polynomial in $S$. Choose base $B=2^b>M+1$, $b=O(\log(S+2))$. For each block of $b$ positions tabulate $\sum_{i<b}2^i c_i<B^2$ by a disjunction of input equalities, on each sign side. A low digit and a shifted high digit yield two ordinary numbers per side. Add each pair in constant depth by the carry rule (a generating position followed entirely by propagating positions), then compare by the highest differing bit. Move the bias to the appropriate side and use sufficient leading zeros. This also works for polynomially many summands per position by first feeding their bits into the small-count primitive **when a cap is available**. In the construction below the few bucket counts for one position are combined by a direct table on $O(\log^2(S+2))$ bits, avoiding any extra large count gate.

For clarity, the elementary probabilistic polynomial for an OR of $m$ bits uses one test per trial. Over a binary extension field with at least $2m$ elements take uniform independent $a,b$ and output a fixed nonzero linear functional of $b\sum_{i=0}^{m-1}x_i a^i$. For a nonzero vector this test hits with probability at least $1/4$ by the root bound, and for zero it never hits. OR together $O(R)$ trials exactly using a product of complements. AND follows by negation. Share trials across gates, using true gate inputs in the union bound over the first possible failure. A fixed depth $H$ costs degree $O(R)^H$ and $O(R\log(\text{size}+2))$ random bits. All masks can be produced by exhaustive search for irreducible binary polynomials in time polynomial in the field size. This construction also handles the final lookup and carry operations.

### Composition and the behavior on invalid guesses

Test caps $D=1,2,4,\ldots,2^{\lceil\log K\rceil}$ for each middle column. Assign gate $j$ to the smallest $D$ that contains all its counts, dropping it if none does. At level $D$ the assignment is determined by tests at $D$ and (if applicable) $D/2$. No larger-cap computation feeds this level. This detail matters even if an input would later be dropped. Use its counts to compute $h_j$ exactly when assigned. For each $P,D$ count the ones of
\[
                   [j\text{ assigned to }D]\,h_j,\quad j\in P,
 \qquad\text{up to }\quad T_D=\lfloor 2K/D\rfloor .
\]
On a bucket overflow define the whole output to be zero. Otherwise add the bucket counts and perform the exact signed comparison. These rules define a **total Boolean function**, also when (2) fails. On (2), no dropped gate could fire and each assigned gate has $c_j>D/2$, so the output agrees exactly with $F$. Negations for external tests are applied after this convention.

For fixed seeds an assigned middle output at scale $D$ has degree $\sqrt D$ times overhead. Its outer count has degree $\sqrt{T_D}$ times overhead **in those outputs**. As $DT_D\le2K$, taking the maximum over scales and then the shallow final circuit costs only $\sqrt{2K}$ times overhead. Using one largest middle cap everywhere would lose this bound. The same proof counts predicates on individual bucket totals and a fixed Boolean function of several final decisions. All guarantees hold simultaneously for a fixed input by a union bound, even if random bits are shared. Nothing assumes independence of the bottom outputs.

## Loop 3 · Exact aggregation, randomness and rectangular multiplication

Here are explicit resources for a fixed depth bound on the Boolean parts. Fix an integer $H\ge100$ larger than the sum of the depths of all ordinary AND/OR/NOT circuits on any path (including the split comparisons below and auxiliary tests), with room for ten further levels. Use
\[
             a=\epsilon/(100H),\qquad k=\lfloor n^a\rfloor .
\]
For all uses, circuit descriptions may have length $S(O(n))^{O(1)}$. Counts, bit lengths and number of operations before polynomial expansion are bounded by $2^{n^{o(1)}}$. In particular one can take $\ell=n^{o(1)}$, the maximum of their logarithms and $\log(n+2)$. For exact grouping with $b\le k$ free input bits take $R$ an even integer of order $k$, with large enough constant for total error $<2^{-k-3}$ per input. The total number of gates times a fixed exponential in $-R$ is below this, since $\ell=o(k)$. The same random strings can serve all instances of a given primitive. For a uniform implementation use a common field large enough for the largest instance and share masks at matching levels. Evaluating all approximants conceptually on their true input bits makes the union bound independent of seed reuse. Across the constantly many stages we need
\[
           r\le n^{a+o(1)}\text{ seed bits},\qquad
           D_*\le n^{1-\epsilon/2+(H+6)a+o(1)}
\]
as a degree bound by (3) twice and the shallow Boolean circuits. If using recurrences, discard monomials above the known syntactic degree of the desired expression, or use truncated elementary symmetric orders below $p$. The state transition has one multiplication per level along a path, with the other factor a fresh residue indicator. Thus these are bounds on expansion cost as well as on the degree after cancellations.

Split the other $n-b$ coordinates evenly into $u,v$. For each fixed free string $y$, a threshold leaf compares two integers computed on opposite halves (move a partial sum and the bias to one side). Represent those **bits** as local variables. Signed order with bounded bit length is a constant-depth comparison. A linear MOD 6 leaf needs only two local residues and a fixed lookup. The AC parts of the features are then ordinary Boolean gates. The number of local variables per $y$ is $2^{n^{o(1)}}$. For each seed $\sigma$ expand the resulting polynomial over $\mathbb F_2$ as a sum of monomials, and let $P_{y,\sigma}$ be its zero-one coefficient integer lift. This lift has the correct **parity**, a distinction needed for counting.

Put $t=b+r+2$ and
\[
 A_t(X)=\sum_{i=t}^{2t-1}{2t-1\choose i}X^i(1-X)^{2t-1-i}.
\]
For even $X$ this vanishes modulo $2^t$. For odd $X$ the omitted terms of the binomial expansion of one vanish modulo $2^t$. Build the single integer expression
\[
            \sum_{y,\sigma} A_t(P_{y,\sigma})\pmod{2^t}.            \tag{4}
\]
Distribute for each parameter pair separately and concatenate. The product degree exponent satisfies
\[
             1-\epsilon/2+(H+7)a < 1-\epsilon/3 .
\]
Hence the log of the number of terms is bounded by $b+r+O(tD_*\ell+t\log(t+1))=o(n)$, also for naive multiplication of the expanded lists at the lift. Before lifting use coefficient arrays indexed by monomials of bounded degree, with schoolbook products and like terms combined at every gate. Even a fixed polynomial in the list bound costs $2^{o(n)}$. Coefficients can always be reduced modulo $2^t$.

Each resulting monomial is a product of a row function and a column function. Absorb the coefficient on the row side. Pad to $N=2^{\lceil(n-b)/2\rceil}$ and write $J=2^{o(n)}$ for the inner dimension. Preparing entries, including partial sums, takes $2^{n/2+o(n)}$ time. For large $n$, $J\le N^{1/10}$. Use [Williams, Lemma 2.5](https://theoryofcomputing.org/articles/v014a017/v014a017.pdf) with $1/10<0.172$, giving $N^2\operatorname{polylog}N$ field operations. No assumption about the square exponent occurs. For example use nonnegative coefficients below $2^t$, and multiply modulo sufficiently many small distinct primes that their product exceeds $J2^t$. Primes through $n^3$ suffice for large $n$ by the prime number theorem. Sieve, CRT and reduction modulo $2^t$ cost polynomial time per entry. This avoids applying a field theorem over a composite ring.

For each $(u,v)$ the least residue in (4) equals the ordinary number of accepting pairs $(y,\sigma)$ since this is at most $2^{b+r}$. Divide by $2^r$ and round to the nearest integer. The total discrepancy is below $2^b2^{-k-3}\le1/8$, so we recover the **exact** number of accepting $y$ for each column $(u,v)$. The time is $2^{n-b}\operatorname{poly}(n)+2^{n/2+o(n)}$. In A take $b=k$. Iterating over seeds *outside* the matrix product would invalidate this saving. So would paying $N^{2+o(1)}$ with an unspecified overhead.


## Loop 4 · Unrestricted top weights under an average change budget

For a Boolean function set $I(h)=\sum_{i=1}^n\Pr[h(x)\ne h(x\oplus e_i)]$ under uniform $x$. Keep the static bound $d_j\le K$ for each middle gate. A top score need not itself be sparse. Set $b=\lfloor n^{a/2}\rfloor$. Choose a common set $J$ of $b$ coordinates and anchor string $p$. Write $x=(y,z)$ with $y=x_J$ and $x'=(p,z)$. Define
\[
                 L(x)=\sum_j d_j [h_j(x)\ne h_j(x')].
\]
With $J,p,x$ uniform independently, resample one chosen coordinate at a time. The current point is uniform at each step, and replacement flips a bit with probability $1/2$. The union bound on the path proves
\[
                    \mathbf E L\le \frac b{2n}\sum_j d_j I(h_j).      \tag{5}
\]
For several circuits we can use the sum of their costs. In particular there is a common $J,p$ with overflow fraction at most $O(bn^{-\epsilon})$ under (1).

**Finding and certifying.** Enumerate all $\binom nb2^b=2^{o(k)}$ choices. For each circuit, put $d_j$ into the smallest power-of-two bucket $D\ge d_j$. Compute both $h_j$ copies by ordinary full counts at cap $D$, test disagreement, then count the disagreements per bucket up to $\lfloor2K/D\rfloor$. Call a point bad if any bucket overflows. This test needs no promise and is covered by the degree proof of Loop 2, with a final OR and no digit advice. Every bad point has $L>K$. Count the union of the bad events exactly on **all $n$ variables** by Loop 3 with grouping parameter $k$, unrelated to $J$. Minimize this count. The cost remains $2^{n-\Omega(k)}$. This also gives a deterministic procedure returning its measured error bound if (1) is unknown. It avoids inferring uniform control on any single cofactor from mean influence.

**The advice problem.** On a good point the signed score is compared as follows.
\[
  U(x)=\sum_j w_j(h_j(x)-h_j(x')),\qquad
  F(x)=[U(x)\ge B(z)],\qquad B(z)=\theta-\sum_j w_j h_j(x').
\]
Use the same disagreement buckets split by sign of the change and signed weight digit. They compute all bits of $U$ on good points by Loop 2, with a fixed fallback on bad points. Offset both integers to nonnegative words of common length $l$ using a public bound, for example $2\sum|w_j|+|\theta|+1$ as offset and enough high bits for twice the offset. The word length is $2^{n^{o(1)}}$. We can compute $B$ per column in $S(O(n))^{O(1)}$ time. There may be far too many **different** words to print a separate matrix for each. Nor can the bits of $B$ simply be treated as row-local.

**Short prefix tests.** Index bits most significant first. For two words $u,v$ the following integer sum equals $[u\ge v]$.
\[
 [u=v]+\sum_{i=1}^l [u_i=1][v_i=0][u_{<i}=v_{<i}].                \tag{6}
\]
Replace each equality of length at most $l$ by a fingerprint collision. Use the polynomial with word bits as coefficients evaluated at a uniform element of a binary field of size $Q$. The error on unequal words is at most $l/Q$ by the root bound. Equal words always pass. For a product of at most $q=O(1)$ comparisons, there are at most $(l+1)^q$ terms, each with false-positive probability at most $l/Q$ if any required equality is false, even with a shared seed. Thus the expected overestimate is at most $(l+1)^q l/Q$. General Boolean combinations use their fixed integer multilinear expansion (e.g. $s+t-2st$ for XOR). With $C_q$ bounding the sum of absolute coefficients, take $Q$ the next power of two at least $4C_q(l+1)^{q+1} n^A$ for any fixed integer $A\ge2$. The total additive error from hashing is at most $n^{-A}/4$.

For each field element, term, and possible tuple of target fingerprints, count the predicate on $U$ words including the indicated bit tests and a **common good-point mask**. Fingerprint bits are linear over $\mathbb F_2$, and their equalities use only shallow gates. Loop 3 with $b$ grouped bits gives exact answers for all columns. At each $z$ select the target tuple from $B(z)$, multiply by the required $B$-bit indicators, sum with the expansion coefficients, then average over field elements and normalize by $2^n$. The entire Boolean combination, even its constant term, contributes zero on discarded points. There are $2^{n^{o(1)}}=2^{o(b)}$ calls, with the same order of overhead in processing each column. The resulting deterministic time is $2^{n-\Omega(b)}$. The error is at most the measured bad fraction plus $n^{-A}/4$, hence at most $n^{-\epsilon/2}$ eventually under (1). If the measured fraction is at most $\frac12 n^{-c}$, taking $A>c$ gives $n^{-c}$ accuracy. The method does not give arbitrary inverse powers under (1) alone.

**Examples and limitations.** For a bottom LTF of fan-in $f$, complement the decreasing coordinates to make it monotone. On independent uniform signs $\xi_i$ the sign output $H$ has $\mathbf E H\xi_i=I_i$ by conditioning. Thus $I\le\sqrt f$ by Cauchy–Schwarz against $\sum\xi_i$. With identity middle gates this proves the $n^{5/2-\epsilon}$ specialization. At depth three $I(h_j)\le\min(n,\sum_{i:a_{ji}\ne0}I(g_i))$. For middle fan-ins at most $n^\alpha$ on LTFs, the middle wire count $n^{5/2-\alpha-\epsilon}$ suffices when the individual cap holds. For an arbitrary MOD 6 leaf one only gets $I\le n$ for free.

A bank of $2^r$ address-gated arbitrary thresholds, one for every $r$-bit address, has sum of influences at most $2r+\sqrt n$. On an address flip at most two outputs change, and on data flips we average the selected threshold. Complement any subset and adjust the top weights and bias. This gives dense banks as well. One can add $n^{5/2-\epsilon}/4$ completely unrestricted bottom gates and duplicate the address construction in many independent banks within (1). Neither the number of truth-table entries nor the numerical range of the top score appears in (5).

The degree bill for a large middle gate is still paid even when it changes only rarely. A middle gate can have influence of order $n$ with $O(\sqrt n)$ threshold inputs. Take Hamming cutoffs on a central interval of width $4\sqrt n$ and sum with alternating signs so as to output parity inside. On the inner interval all neighbors flip the output, and the inner interval has constant probability by Chebyshev. Mere counting of surviving bottom gates cannot supply a $\sqrt n$ upper bound on *middle* influence.

## Loop 5 · Composite moduli and a matching polynomial obstruction

**Where a MOD 6 sits matters.** A linear MOD 6 splits into a constant table. Thus $\mathrm{THR}\circ\mathrm{AND}\circ\mathrm{MOD}_6$ and $\mathrm{THR}\circ\mathrm{AND}\circ\mathrm{THR}$ use the full budgets with $d_j=1$ and the AND as feature. If the MOD 6 instead reads nonlinear terms from both halves, treating it as a single linear residue on the original variables is wrong. For example three copies of each $u_i v_i$ produce a test for even inner product. The sign matrix has mutually orthogonal rows by cancellation on a differing bit, hence full rank. Its bit version also has full rank since its all-ones first row allows one to recover all sign rows. This blocks a small exact separable expansion. It does not rule out a probabilistic one.

**Smaller budget extension.** Fix a constant depth bound and use features in $\mathrm{ACC}^0[6]\circ\mathrm{THR}$. This includes both $\mathrm{THR}\circ\mathrm{MOD}_6\circ\mathrm{AND}$ and $\mathrm{MAJ}\circ\mathrm{MOD}_6\circ\mathrm{THR}$ with identity middle gates in our notation. There is a fixed rational $\beta>0$ such that A and B remain valid with $K=\lfloor n^\beta\rfloor$, (1) replaced by $\sum d_j I(h_j)\le n^{1+\beta/2}$, and B error $n^{-\beta/4}$. Here is the full resource change.

Treat each feature as an indivisible Boolean variable in Loop 2. With $y$ fixed, a lifted monomial is now an AND of restricted features on $z$. The sum in (4) modulo $2^t$ can be implemented as a count with multiplicities below $2^t$ per monomial. Output each bit via a symmetric lookup on that count. The resulting circuits are $\mathrm{SYM}\circ\mathrm{ACC}^0[6]\circ\mathrm{THR}$ at fixed depth (include the extra AND and constant substitutions). Use the quantitative [Williams Theorem 1.1](https://theoryofcomputing.org/articles/v014a017/v014a017.pdf) time $2^{n-b}\operatorname{poly}(n,\log s)+2^{O((\log s)^c)}$ for size $s$, with fixed $c\ge1$ for this depth and modulus. Choose rational $0<\beta<1/(4c)$, and $a=\beta/(100H)$. Then
\[
   \log s \le n^{\beta/2+(H+7)a+o(1)}\le n^\beta
\]
eventually, including repetitions, the lookup table and feature descriptions. The second time term is $2^{o(n)}$, and $t$ calls cost a polynomial factor. In Loop 4 the mean bad fraction becomes $O(b n^{-\beta/2})$. This proves the extension. For lower bounds we use a further fixed slack factor in $\beta$ below. There is no assertion of a near-quadratic budget with these deeper features.

**Sharp degree scale in the independent-input model.** The $\sqrt K$ in the composition cannot in general be replaced by $K^{1/2-\rho}$ for any fixed $\rho>0$ for pointwise probabilistic polynomials over $\mathbb F_2$ on unconstrained feature bits. Let $m=2s+1$ and suppose a degree-$d$ polynomial agrees with majority except on $E$. For $0\le d\le s$,
\[
                 |E|\ \ge\ \sum_{i=0}^{s-d}\binom mi .            \tag{7}
\]
Otherwise a nonzero multilinear polynomial $Q$ of degree at most $s-d$ vanishes on $E$ by dimension. The original polynomial times $Q$, multilinearized, has degree $\le s$ and vanishes on weights $\le s$. Successive evaluation on subsets in increasing size forces all coefficients to vanish. Thus $Q$ vanishes also at every weight above $s$, and complementing inputs gives the same contradiction. Averaging proves (7) for random polynomials. The right side divided by $2^m$ is at least $1/2-O(d/\sqrt m)$ by the central binomial estimate. This is the standard low-degree annihilator argument, included to locate the obstruction.

Take $m$ odd near $K$, identity middle gates and a single unit-weight column. Then (2) holds. Constant error below $1/3$ requires $\Omega(\sqrt K)$ degree in that model. At $K\asymp n^2$ this is linear in $n$. A generic dense multilinear list at degree $\Theta(n)$ on $\Theta(n^2)$ features has $2^{\Theta(n\log n)}$ entries. A sparse list could fare better, and on actual $n$-bit inputs those features cannot all be independent. Hence (7) is a sharp obstruction to a **uniform degree guarantee followed by dense expansion**, not a runtime lower bound for arbitrary CAPP.

## Loop 6 · From the counters to one hard language

We prove C for any fixed feature depth. Include both versions of A and B from Loops 2 and 4, and the Loop 5 extension choosing $\beta<1/(8c)$. In the following, a finite list of allowed models can be combined by guessing one model for a whole proof. All exponents are fixed rational constants. The construction uses the two-stage mechanism of [Bathie–Williams, §§3.2–3.3](https://eccc.weizmann.ac.il/report/2023/184/) and the incidence averaging idea of [Nag, Appendix on the transfer](https://github.com/devnag/wire4_gate3/blob/main/paper/paper.tex), also used in the local 40M analysis. We spell out the changes because an average influence promise is not a projection-closed syntax.

### External inputs and scales

* Use a unary language $L\in\mathrm{NTIME}[2^u]\setminus\mathrm{NTIME}[2^u/u^{10}]$ by the [unary nondeterministic hierarchy, as used by Williams](https://people.csail.mit.edu/rrw/natural-journal.pdf#page=18).
* Use the [short oracle-circuit PCP as stated by Murray–Williams, p. 15 of the manuscript](https://people.csail.mit.edu/rrw/easy-witness-nqp.pdf#page=16) for the fixed verifier on $1^u$, allowing polynomial overhead in its exponential clock. There is a uniformly constructible polynomial-size oracle circuit on $q=u+O(\log u)$ seed bits with oracle addresses of the same length. Invert its rejection bit. On YES some oracle then gives acceptance on every seed. On NO every oracle rejects on at least half the seeds eventually. No locality of the query maps is assumed. Use padding to fixed computable widths.
* Use [Chen–Williams Lemma 24](https://drops.dagstuhl.de/storage/00lipics/lipics-vol137-ccc2019/LIPIcs.CCC.2019.19/LIPIcs.CCC.2019.19.pdf#page=13) at proximity $1/8$. It gives a polynomial-time constructible PCPP for circuit evaluation with perfect completeness, constant rejection $\gamma>0$ on far inputs, logarithmic randomness in instance size, three signed literals per OR test and a polynomial-time honest prover. Take a smaller positive rational $\gamma$ if necessary.

Use final length $m=4u$ and put $G=S(m)^{100}$. Ordinary fan-in-two circuits of size $G$ will be guessed for the oracle. The seed circuit $D$ obtained by substituting one such circuit at each oracle gate has size $\operatorname{poly}(G,u)$. This substitution is **only in an ordinary circuit**. All circuits of our target description size $S(m)$ can be simulated by at most $S(m)^{10}$ binary gates for large $u$ by schoolbook comparisons, additions and Boolean gate expansion. We use a conventional explicit listing with one bit per input occurrence or more, and no succinct repetition macros.

For each seed $x$, encode it systematically and append Hadamard encodings of the evaluations over a binary field of size in $[4q,8q)$ of the polynomial whose coefficients are its bits. Each encoded position is a parity of seed bits. Two distinct polynomials disagree on over three quarters of the field and distinct Hadamard words differ in half the positions. Including the systematic prefix gives relative distance at least $1/4$ eventually. Apply the PCPP to the circuit checking that a word is a valid encoding and that $D$ accepts its systematic part. When $D(x)=0$, the encoding of $x$ is far from every accepting word. Enumerating all PCPP coins thus gives $M=\operatorname{poly}(G,u)$ clauses (a power of two) on parities and auxiliary names. If $D(x)=1$, one polynomial-time filling satisfies all. Otherwise every filling violates at least fraction $\gamma$.

### A fast nondeterministic test

Guess the general proof circuit, then one target model and one target circuit on $q$ seed bits for each auxiliary **name**. Reuse it at every occurrence. Allow description length $S(m)^3$ for cofactors and the following capacities in the test.

* In the main models use $K'=\lfloor q^{2-\epsilon/2}\rfloor$ and for B allow influence charge $q^{3-\epsilon/2}$.
* For the deeper modular models use $K'=\lfloor q^{2\beta}\rfloor$ and for B allow charge $q^{1+\beta}$. The choice $2\beta<1/(4c)$ gives the required time.
* Check the syntax and individual static bounds of B. The influence test can even be done exactly by counting each disagreement $h_j(x)\ne h_j(x\oplus e_i)$ with the full individual cap. Each is a shallow combination of two allowed individual gates, and there are $2^{q^{o(1)}}$ calls. Sum the numerators and compare with the rational power by clearing denominators and taking fixed integer powers. Reject failed tests. In A always use the total function of Loop 2. There is no unverified semantic promise.

Estimate the mean fraction of violations by counting the AND of the three negated literals of each clause. A parity is a free feature here (for the deeper model use MOD 6 of tripled literals). A constant number of separate such bits can be inserted into any counted predicate, including (6), without changing the degree exponent. Complemented target outputs are likewise external tests. For B use its certified estimates with the enlarged capacity. Reject if the certified error bound exceeds $\gamma/32$. Equation (5) guarantees sufficient accuracy eventually for valid guesses. Accept if the estimate is below $\gamma/4$. Every call takes $2^{q-\Omega(q^\delta)}$ for some common fixed $\delta>0$, and the number of calls and the costs of describing all guesses and clauses are $2^{q^{o(1)}}$. Together these fit $2^u/u^{10}$ eventually. The procedures can run with sequential tables and polynomial-logarithmic overhead for the arithmetic printing and table joins (sort records by column and parameter, or scan one parameter choice at a time). Fix arbitrary bounded behavior on small lengths.

On NO, every proof guess is a single actual oracle and at least half of seeds reject. The exact violation rate is at least $\gamma/2$ for **every** consistent filling, including clipped outputs. Therefore no accepting path exists eventually. There must be infinitely many YES lengths on which all guesses reject, or finite exceptions could be hardwired to contradict the hierarchy.

### Producing the hard function without advice

Off lengths $4u$ and on NO lengths output zero. Determine YES by an NP query with the exponential computation written out as a Boolean formula. On YES compute the lexicographically first oracle truth table accepted on every seed by prefix search. For each query the guessed completion can be checked over all $2^q$ seeds in $2^{O(u)}$ deterministic time given the completion. Padded queries or Cook–Levin reductions and even $2^q$ adaptive calls fit $\mathrm E^{\mathrm{NP}}$. Ask for the first ordinary circuit of size at most $G$ computing this particular table by the same method.

**If such a circuit exists**, use it for $D$. At inputs specifying a seed, a clause and one of four slots return the honest value of the indicated name **before** negation, duplicating the last slot of the triple. Use exact parity values for parity names. Ignore extra input bits. The address length is $q+\log M+2<4u$ eventually. The honest prover runs in $\operatorname{poly}(G,u)$ time. This describes a single uniform table for the length.

Suppose a target at length $m$ approximates this table to error $e$. Fix all bits except the seed, separately at every clause-slot address and every padding value. For A, (2) holds on every such restriction, with the old counts retained by leaving pins as constants. For B, write $C_\rho$ for the influence charge of a restricted circuit. Since only the seed coordinates contribute after restriction,
\[
                   \mathbf E_\rho C_\rho\le\sum_j d_j I_m(h_j).
\]
Do not assume a bound on the worst $\rho$. Discard candidate cofactors exceeding the enlarged charge. Their fraction is $O(u^{-\epsilon/2})$ in the main case and $O(u^{-\beta/2})$ in the modular case by Markov. The individual caps and A budgets fit eventually since $m/q$ is bounded and the exponents have slack. Constants can replace discarded candidates. The resulting mean error is at most $e+o(1)$. For each auxiliary name choose its least-error candidate over all its occurrences and padding strings. This only improves the average because the honest value is a function of name and seed alone. Use exact parities. A violated clause requires at least one wrong occurrence, so the violation rate is at most $4(e+o(1))$. For $e\le\gamma/64$ this admits an accepting guess eventually. Thus on the infinitely many failing YES lengths of this case no such approximator exists.

**If no such circuit exists**, encode the hard oracle table itself for constant-error hardness. Here are the details to control the length. Let $h=2^{\lceil\log u\rceil}$, $l=\lceil q/\log h\rceil$, and choose a binary field of size $Q=2^{\lceil\log(100lh)\rceil}$. Embed the table by digit blocks in $H_0^l$ for a fixed $h$-element set $H_0$, filling unused grid entries by zero. Interpolate with individual degrees $<h$. Output the binary Hadamard encoding of its value at a specified field point. The address width is $(l+1)\log Q=(2+o(1))u<4u$. Ignore padding. Interpolation by a direct sum fits $2^{O(u)}$ time.

An approximator of error at most $1/1000$ gives a binary circuit after some fixing of ignored bits. Nearest Hadamard decoding by exhaustion makes symbol errors on at most $4/1000$ of the field cube. Through any requested grid point $x$ take a uniform direction $b$ and decode every $x+tb$ for $t\ne0$. Each marginal is uniform. The probability that at least a quarter are wrong is at most $16/1000$. Recover the restriction of degree $\le l(h-1)<Q/100$ by solving $B(t)=E(t)y_t$ on all nonzero parameters with monic $E$ of degree $j=\lfloor(Q-1)/4\rfloor$ and $\deg B\le l(h-1)+j$. On a good line the product of the error factors with padding factors works. Every solution agrees with $E$ times the true polynomial on more points than the degree, hence gives the correct quotient. Use any fixed default on failure. With $O(q)$ independent repetitions, the probability of majority failure at any one point is at most $2^r(16/1000)^{r/2}$ for $r$ repetitions. Fix directions correct simultaneously on the entire table by a union bound. This is nonuniformity only on the contradicting circuit side. The binary size is $\operatorname{poly}(u)S(m)^{10}<G$, impossible.

Taking $\eta=\min(1/1000,\gamma/64)$ proves C. The argument does not require that $\mathrm E^{\mathrm{NP}}$ be contained in NEXP. It makes no almost-everywhere or vanishing-advantage claim. Ordinary circuit guesses, all address bits, the two possible hard cases, the depth bound and the choice of lengths have been accounted for. In particular neither XOR closure inside a threshold circuit nor a claim that weighted influence survives arbitrary substitutions is used.


## Audit summary and reproduction

The inputs to the algorithmic method here are additive estimates on explicit sums of signed triples, with exact counts when using A. A mixed promise was never handed to a generic transfer theorem. At depth two, a polynomially large bank of simultaneous independent-looking changes can exceed both budgets. At depth three, even a bank with relatively few middle inputs per gate can saturate the influence bound. Equation (7) explains why a uniformly low-degree polynomial on independent gate outputs cannot simply remove those budgets. The remaining question is whether one can use relations among the actual outputs on the original cube, or count without such an expansion.

Run the commands from the worktree root.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 3 python3 -W error -B rhofloor/sketches/blueprints/seam_49w_williams_capp_sat_thr_of_thr_and_mod6_circuits/probe_seam49w.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 3 python3 -O -W error -B rhofloor/sketches/blueprints/seam_49w_williams_capp_sat_thr_of_thr_and_mod6_circuits/probe_seam49w.py)
~~~

Both returned 0 with empty stderr and byte-identical 790-byte stdout, SHA-256
~~~text
f9203c647fd3be5d3c24ecc2a311dbf6aa159cee1871c433781b5b4c507aabcb
~~~

The six-bit majority and weighted examples accept 32 and 31 rows, with XOR count 29. The three direct modular targets accept 18, 28 and 32 rows. All 16 conditional counts agree after distributing a toy lifted polynomial into a rectangular product. The finite test uses a truth-table-derived polynomial and controlled seed faults to isolate the lift. Separate tests exhaust small masks and check wrapped counts. A deliberately narrow one-step window on the majority example incurs mean error $44545/131072$ with 28 inputs at the two central top weights. This is a stress test of error accounting, not the asymptotic choice of $R$.

For 40 anchor choices the mean charge is $283/160\le19/10$. The fingerprint estimate of the XOR probability $11/32$ has absolute error $7/32768$ against the bound $25/256$. The probe also checks three tie scales, two full-rank families through order 16, all 65,602 polynomials through degree two on five variables counted separately by degree cap, 1,584 exact exponent tuples and 32,896 bucket cases. The exponent samples supplement the symbolic inequalities. No finite run verifies the external PCP or matrix multiplication theorems.
