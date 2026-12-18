# Seam 49I · Shared conjunctions, sparse parity and successful modular tests

Stage 1, 17 December 2026. [Exact probe](probe_seam49i.py). Logs are binary. Write
\[
 W=\sum_{i=1}^m x_i y_i\bmod5,\qquad F=[W=0],\qquad N=2m
\]
on independent fair bits. The three-block version uses $x_i y_i z_i$ and $N=3m$. All lower bounds below with a rigidity input are conditional on the specific CQW statement below. There is no claim of priority or independent verification of its geometric foundations.

## Findings

* **All 64 tables, with a condition on the binary terms only.** At error $\le N^{-a}$ for any fixed $a>0$, including exact computation, the binary projection of any of the 18 exceptional tables needs $\Omega_a(N\log\log N)$ inner conjunctions if its terms are arbitrary equality comparisons between left and right labels. This includes **unbounded** ANDs of arbitrarily dense affine modular equalities, with different moduli dividing six allowed inside a term. Terms used only in the ternary projection can still use **arbitrary** bottom tables in polynomial quantity. The result holds more generally for a sum of square roots of rectangle probabilities. It also handles two successful CRT branches. For the other 46 the previous stronger unrestricted lower bound applies. The new step is to cancel only the large rectangles and simulate the surviving parity at a cost depending on its expected number of ones. See §§2–4.
* **Unrestricted reverse polarity has a smaller upper bound at constant error.** OR of successful mod-six equalities computes $F$ within $1/100$ using $2^{O(N^{1/4}\log N)}$ inner ANDs and $O(\sqrt N)$ equalities. So do its AND dual and a single modular output on these disjoint successes. This rules out a proposed $2^{\Omega(\sqrt N)}$ bound there. For scores symmetric in the product bits the fourth-root exponent, including the log for explicit monomials, is tight. Any one top table computing the target in that symmetric model needs square-root degree. See §5.
* **Reverse OR lower bounds.** Even at $1/100$ error, small unrestricted circuits force simultaneous binary and ternary witnesses with different indices on mass at least $0.71-o(1)$, even after certain input-dependent deletions. This gives $2^{\Omega(\sqrt N)}$ for routed families with arbitrarily many dense mixed children, including examples with a virtual checkerboard. With **three** ungrouped successes, at least one binary success has rank $\Omega(N\log N)$ against polynomial ternary ranks and arbitrary binary ranks. This handles cases in which no complementary-pair conclusion is valid. It is a rank statement for the unrestricted simulation. See §§5–6.
* **Scope.** Sharing arbitrary Boolean boxes by itself costs only a constant factor in a representation of two native matrices. We do not get a superlinear count of inner ANDs on the 18 with arbitrary bottom accepting sets, a stretched exponential lower bound for the full reverse OR, or a power improvement for generic constant-error XOR rank. The obstructions below apply to specified methods. No separation for unrestricted $\mathrm{AC}^0[6]$ or P versus NP follows.

### Model and dependencies

An inner term $E_j$ is the AND of any number of predicates $[L\bmod6\in A]$ on integer affine forms in the bits. Charge each distinct term once, including bypasses. A score has arbitrary affine coefficients on the common list, reduced modulo its prime. A $2\times3$ table reads the two scores. A single affine mod-six score realizes any pair by coefficientwise $3u+4v$ including the bias. Gate complements at a Boolean layer change its indicated truth table. Unless specified, no wire, bottom count, activity, locality or support bounds are imposed.

We use the following inputs, distinguishing proofs reused from the local predecessors from external theorems.

1. [Cao–Qi–Wang v1, Theorem 3.1 (5), p. 10](https://arxiv.org/pdf/2612.21418v1#page=10) (CQW). For our uses $K=5^r$, $L=\log K\ge100$, $a_{\rm CQW}=1\le\sqrt L/10$. Over $\overline{\mathbb F}_q$, $q=2,3$, rank $\le2^{\sqrt L}$ incurs more than $K^2/512$ errors on $(\theta^{w\cdot y})$. The group is additive $\mathbb F_5^r$ of exponent five, its order is a unit, and $X^5-1$ splits with distinct roots. Take $\theta$ of order five. Testing unit vectors distinguishes all $K$ characters and minors preserve rank on extension. All comparisons use **entry disagreements**, with coins fixed by averaging. Complex roots used for probability calculations are separate.
2. 48I (§§3–5, local commit `c2a3c93`), 47I (§§1–3, `74e6cb8`) and 42I (Loops 1–4, `db4c4b8`) supply the list selection, masked grid, decision tree and native marginal tests. We state the precise forms used and give the selection argument for our weighted variant below. In particular 42I already handles constant error for the grouped polarities. The reverse OR is different.
3. On fair bits a common list of $s$ terms can be replaced simultaneously outside mass $\eta$ by Boolean underestimates with rank $\le((s+1)/\eta)^{O(1)}$ per term in **both** fields. This is the decision lemma of 48I §5.3. Its input law is important. It first uses a per-term affine query tree of depth $O(\log((s+1)/\eta))$, stopping at zero on a large witness of disjoint guards and disjoint invertible minors. The exponentially small witness bound is under the original law, with a union bound over the earlier nodes. Each fixed query answer is a disjoint union over partial residues on a given cut. Multiplying along paths and summing accepting leaves gives the **same disjoint rectangles per term** in both fields. There is no disjointness promise across terms. We use this result before restricting the input, or on a fresh independent bit cube.
4. For any fixed $\rho>0,D>0$ and sufficiently small $c_\rho>0$, a Boolean event $H$ with native log rank at most $c_\rho\sqrt m$ obeys
\[
 |\Pr[H,W=j]-\Pr[H]/5|\le\rho\Pr[H]+m^{-D}.                    \tag{1}
\]
Here and below log rank can use $\log(2+R)$. This is 48I §5.1, conditional on CQW. On a field grid a discernible range among the five masses separates any two cyclic translates by at least one fourth of that range. Independent row and column translations change the label by a sum of two local offsets. Restricting that sum to one value costs rank factor five. At mass $\Delta>m^{-D}/2$ use $O_\rho(1/\Delta)$ trials. Variance at most the expected count lets the five counts identify the translate with error $<1/512$ at bounded count values. Binomial interpolation on a constant box gives log rank $O_\rho(\log(2+R)+D\log m)$, contradicting CQW. Smaller masses are harmless. The bit transfer uses the full grid described in §3 without a last-symbol condition, averaging over grids with exponentially small discarded mass. For polynomial ranks we may take deviations $o(1)$ by varying the fixed $\rho$. For a fixed gap and exponential ranks we use sufficiently small **fixed** $\rho$, not a vanishing one at a fixed exponent.

## 1. Try to force cooperation on a common list

Let $A,B$ be arbitrary Boolean matrices of ranks $h$ over two and $g$ over three. Expand the first into $h$ binary rectangles. For each outer product $u(x)v(y)$ over three use the four rectangles $[u=c][v=d]$ for $c,d\in\{1,2\}$ with weights $cd$. Lift binary terms with weight 3 and ternary terms with weights $4cd$ modulo six. Merge coincidences. The common list has at most $h+4g$ boxes. For any exceptional table take the binary row $A$ and ternary column
\[
                  z_0+(z_1-z_0)B
\]
where columns $z_0,z_1$ have types $01,10$ in row order. The answer is $A\oplus B$. In the other direction a box list of length $R$ gives scores of ranks at most $1+R$, and any ternary predicate has rank at most $(1+R)^2$ by degree two. A constant number of CP factors works the same way, splitting nonzero values on each factor.

Even insisting every coefficient be a unit need not help. With repetitions, replace weight $w\in\{1,\ldots,5\}$ by $w$ unit copies. To require distinct predicates, add three ignored bits on one side. For each merged nonempty box make $w$ different two-cell partitions by the first $w$ nonzero binary parities of these bits. Include both pieces of each partition at weight one. Every original hit contributes exactly $w$, the pieces are distinct by projection and by their parity cells, and they are still boxes. For actual conjunctions the same trick appends one legal parity test per piece. Empty terms can be removed. On a fixed input length this last formulation is a padded-target example. Exact replacements already obey one-sidedness. A **globally disjoint** common dictionary is much weaker since its final output is constant off the boxes and constant on each box, so has native rank $\le1+R$.

This reduction concerns arbitrary rectangle sides. A side can be an arbitrary truth table, so a single legal conjunction need not implement it. Conversely, a pair of affine scores on separate legal conjunction lists is already a single CRT score on their union. Even when a ternary bit is obtained by a quadratic predicate of a score, all products $E_i E_j$ are legal conjunctions, at quadratic cost. Thus choosing a particular pair of opposite columns among the 18 cannot by itself avoid the XOR problem.

**Matching-vector check.** The [Grolmusz construction](https://www.cs.utexas.edu/~danama/courses/codes/grolmusz.pdf) uses a zero diagonal versus nonzero off it, building on Barrington–Beigel–Rudich. To see the relevant size scale directly, group $n$ OR bits in blocks of $b=\lceil\log n\rceil$, with $l=\lceil n/b\rceil$ blocks. On their nonemptiness bits test the count $k$ modulo $P=2^i$ and $Q=3^j$, the first powers above $\sqrt l$ for large $n$. The failure bits $[k\not\equiv0]$ in the respective fields have degrees below $P,Q$ by binomial interpolation (§5). Combine them by CRT and test **nonzero**. Only the all-zero input gives zero. Expanding each block OR as $1-\prod(1-x)$ costs at most two signed conjunction terms per factor, giving $\exp(O(\sqrt{n\log n}))$ terms. This is an OR construction. Even its residue behavior differs from XOR. Already $P=4,Q=3$ and $1\le k\le11$ give all of $3,4,1$, the last for two failures. Accepting these while rejecting zero forces a three-ones minor. The nonzero table belongs to the 46. On the restricted image $\{0,1,3,4\}$ the exceptional table accepting $\{1,2,3,4\}$ works too. Its columns are $01,11,10$, and it uses the constant-one column for a simultaneous failure. On OR this behavior is allowed. On IP5 at small size and error, (1) makes that column rare. An upper bound of this order on OR provides neither an upper bound of that order on IP5 nor a counterexample to the 46-table lower bound.

## 2. Price sparse parity by the number of active rectangles

We generalize the ternary carry computation of [CQW v1, Lemma 4.1, pp. 12–14](https://arxiv.org/pdf/2612.21418v1#page=12). The following proof is self-contained. In particular, the input bits below may be arbitrarily correlated.

**Sparse parity lemma.** Let $H$ Boolean rectangles be evaluated on a random entry from any law. Suppose the expected number of hits is at most $w$, $w\ge1$. There is a Boolean matrix over three predicting the parity with error at most $\epsilon$, $0<\epsilon\le1/2$, and
\[
 \log(2+\mathrm{rank}_3)\ \le\
       C\epsilon^{-1/2}\sqrt w\,\log(2+H/w).                       \tag{2}
\]
Empty lists cost a constant. The prediction can be taken to be a polynomial in the rectangles.

Take the least $h\ge0$ with $81^h\ge w$. Divide the $H$ positions evenly among $81^h$ bins, padding with empty bins. At each leaf sum the active bits in that bin with independent fair signs. Each node with child sum $U$ returns
\[
 Y=(U+c(U\bmod3))/3,\qquad (c(0),c(1),c(2))=(0,2,-2).
\]
This odd integer function preserves parity. Conditional on all bits, disjoint subtrees are independent and each output has mean zero. At level $i$ let $V_i$ be the square root of the sum over nodes of the second moments, including both signs and inputs. Then $V_0\le\sqrt w$ and
\[
 V_i\le V_{i-1}/3+(2/3)9^{h-i}.
\]
This follows by orthogonality of the children and the triangle inequality on the vector of node outputs. Thus $V_h=O(\sqrt w/3^h+3^h)=O(w^{1/4})$. An interval of $O(\epsilon^{-1/2} w^{1/4})$ consecutive integers about zero misses the root with probability at most $\epsilon$.

Write $B_j(z)=\binom zj\bmod3$ for all integer $z$, using formal power series for negative powers. On any $b$ consecutive integers the first $b$ such functions are a basis by unit triangularity at zero and binomial convolution for shifts. For $U=3v+a$, $0\le a\le2$, $B_{3j+b}(U)=B_j(v)B_b(a)$ for $0\le b<3$ by Frobenius. Since $Y=v+[a=1]$, for $j\ge1$
\[
 B_j(Y)=B_{3j}(U)+B_{3j-2}(U)+B_{3j-1}(U).
\]
A bin of size $M$ costs at most $(2+M)^{O(j)}$ monomials for $B_j$ of its signed sum. Expand the product of the generating series, with each positive-order coefficient on one signed bit a scalar times that bit. For order $\ell$ on a child sum allocate $\ell$ labelled objects to the 81 children to bound the number of weak compositions by $81^\ell$. If log monomial count at level $i-1$ is at most $K_{i-1}j$, we can use $K_i=3K_{i-1}+O(1)$, hence $K_h=O(3^h\log(2+H/w))$. Interpolate parity on the interval. Squaring the resulting polynomial if necessary makes it Boolean everywhere, without altering zero or one there. Every monomial is a rectangle. Fix signs by averaging, giving (2). A direct truth-table conversion would charge all $H$ even when $w\ll H$.

**Control and upper bound for a single table.** For independent product bits $x_i y_i$ or $x_i y_i z_i$, use the same tree with $w=m$, unsigned leaves and $c=(0,5,10)$. Now $3Y\equiv U\bmod5$ and $Y=v+2a$. Center each node at its expectation for the variance recursion. Children are independent because they use disjoint input triples or pairs. The correction has bounded centered norm, so the same estimate holds for root standard deviation. On the final interval around its mean, interpolate $[3^hY=0\bmod5]$. For $B_j(v+2a)$ the term $B_j(v)$ costs order $3j$ on $U$. Each other term $B_{j-l}(v)B_l(2a)$, $1\le l\le\min(j,4)$, uses orders $\le3(j-l)+2$ by interpolation in $a$. Thus the same recurrence applies. At fixed error this gives $2^{O(\sqrt m)}$ product monomials over three, each one actual inner conjunction of literals. Any table with two different values in a row can use a fixed binary row and two columns, in particular **all 18**. This also shows why a lower bound based on symmetry of the final target cannot assume symmetry of its native score polynomials.

## 3. Cancel a prefix and keep the costs of the other slots under control

On a finite product probability space let
\[
 P=b_0\oplus\bigoplus_{R\in\mathcal R} [R],\qquad
 \mathcal L=\sum_{R\in\mathcal R}\sqrt{\Pr[R]} .                   \tag{3}
\]
Use a multiset of rectangles and allow unlimited overlap. Omit null rectangles. The other bit $Q$ has polynomial rank over three. We prove that $P\oplus Q$ predicting IP5 within inverse-polynomial error requires $\mathcal L=\Omega(N\log\log N)$ on the uniform bit cut. Only the binary share needs this representation.

**Grid transfer.** Partition bit pairs into groups of 16. On a four-by-four square encode $x\in\{0,\ldots,4\}$ by filling the first $x$ rows, and $y$ by filling the first $y$ columns. The overlap is $xy$. Mark a group if both strings are codewords, independently with probability $25/2^{32}$. Keep the first $2n+1$ marked groups for sufficiently small fixed $n/m>0$, fixing the unused bits and flags. With probability $1-o(1)$ enough groups exist. Require the last left symbol to be 1 at cost factor five. The last right symbol plus the unused offset supplies $e$. Conditional on the retained grid the free variables are independent uniform, giving
\[
              [a\cdot z+u\cdot v+e=0],\qquad
       a,u,z,v\in\mathbb F_5^n,\quad e\in\mathbb F_5.              \tag{4}
\]
Row and column restrictions preserve rectangles and cannot increase rank. The error expectation is at most a constant times the original. For each rectangle its expected square-root probability on these grids is at most the square root of its expected probability, hence at most a constant times its old charge. Markov and a union bound give a single grid preserving both upper bounds up to constants. This works even with exponentially many rectangles. Use grid probabilities from now on.

**Weighted selection.** Suppose $1\le d\le n/20$, the binary matrix $P_0$ has rank at most $nd/100$, and a nonnegative function $G$ on (4) is at most $n^{O(1)}$ with mean at most two. There is one $z$ and a set of at least $5^{n-d}/4$ values of $u$, with two ordered address lists $X,X'$ of length $d$ for each such $u$, satisfying

* their sums of $P_0$ rows are equal over two across **all** columns,
* $X'z=0$ and $Xz$ has just one 1, all other symbols $0,2,3$,
* at this $u,z$ the expected **sum** of $G$ over all slots, averaged over $v,e$, is $O(d)$.

Here are details of the weighted version of 48I §3. Keep at least half the $u$ with mean $\le4$ and, for each, nonzero addresses with mean $\le8$, at least one third of all addresses. Let $g_a(z)$ be the remaining mean over $v,e$. With independent uniform rows for $X$, require full rank, all rows good and
\[
               \mathbb E[g_{X_i}(z)\mid Xz=\beta]\le 81
                    \quad\text{for every }i,\beta .
\]
For a fixed nonzero good row $a$ at $i$, sum $g_a(z)$ on nonzero $z$ satisfying its equation times the indicator of the other equations. The mean is $\le40\cdot5^{n-d}$. Independent evaluations except at scalar multiples give variance at most $4\|G\|_\infty^2 5^{n-d}$ since at most four multiples per point can contribute and joint probability is at most $5^{-(d-1)}$. The missing zero costs $\|G\|_\infty$. On full rank the denominator is $5^{n-d}$. Chebyshev and a union bound over $d5^d$ tests, plus the $d5^{d-n}$ dependence bound, lose $o(3^{-d})$ of the unconditioned lists. At least $5^{nd}3^{-d}/2$ lists survive.

Group by row sum and retain a fibre of size $\ge5^{0.98nd}$ for large $n$. Under uniform measure there, fix any new independent coefficient combination of rows having a value of probability $>5^{-n/2}$ to such a value. Repeat, updating the law. After $k$ fixes the size is between $5^{0.98nd-kn/2}$ and $5^{(d-k)n}$, so $k\le d/10$. Let $D$ be the coefficient span, $B$ the $k$ fixed combinations as rows, and take $z$ uniform on $\ker B$. The rows of $B$ are independent by full rank. For $c\notin D$ the squared bias of $c^\top Xz$, averaged over $z$, is at most $5^{k-n/2}$. Indeed for independent $X,Y$ in this last fibre it equals the probability $c^\top(X-Y)$ lies in the row span of $B$, by fifth-root orthogonality. Fix $Y$ and apply the stopping rule. Except on fraction $\le5^{d+k-n/4}$ all the biases have modulus $\le5^{-n/8}$. Fourier inversion gives probability $\ge(3/4)5^{k-d}$ simultaneously for each word in $D^\perp$.

There is a pivot word there. For the columns $b_i$ of a check matrix with row span $D$, maintain the subset sums $S$ of the previous $2b_j$. If $b_i\in S-S$ we have a relation with coefficient 1 here and $0,\pm2$ elsewhere. Otherwise every line parallel to $b_i$ has at most two points in $S$ (no neighbors on a five-cycle), and adjoining the translate by $2b_i$ increases size by factor at least $3/2$. Failure throughout would contradict $(3/2)^d>5^k$.

For this word and zero, each $X$ has its full word fibre inside $\ker B$ with relative size $5^{k-d}$. The expected indicator of a specified word times the sum of the $g$ values is $\le81d5^{k-d}$ over the last fibre and $z$. Markov at three times the sum of the two bounds, intersected with the bias condition, leaves at least half of $\ker B$. Divide by the word probabilities and take one list at most the corresponding conditional mean for each word. At least $5^{-d}/2$ of the original $z$ work per retained $u$, giving the common $z$ and set by averaging. This normalization is why the rare pivot does not cost an exponential factor in the tail budget.

**Decoding after cancellation.** Put $r=n-d-12$. Some linear map $L:\mathbb F_5^n\to\mathbb F_5^r$ misses at most $4\cdot5^{-12}$ of the outputs on the retained set. For a random matrix and random output the preimage count has mean at least $5^{12}/4$ and variance at most the mean by pairwise independence of the hit events. Fix the map by averaging, and a representative $u(w)$ and its lists on each present row. For $W'=w\cdot y$, $j\in\mathbb F_5$ and $\lambda\ne0$ use a uniform translation $\tau$ and substitute
\[
             v=\lambda L^\top y+\tau,\qquad
             e=-1-\lambda j-u(w)\cdot\tau.                       \tag{5}
\]
For fixed $w,y$ the new $v$ is uniform. The dependent offset costs at most five for any nonnegative expectation by summing over its possible values. Thus the bound $O(d)$ holds in expectation for each substitution. For fixed coins the pullback of any rectangle splits into at most five rectangles by the row-dependent $e$. The corresponding rank factor for $Q$ is at most five. Put zeros on missing rows.

Write $P=P_0\oplus P_{\rm tail}$ for the moment. Form the parity $D_{\lambda j}$ of the $2d$ pulled-back $Q$ bits **together with** the bits of all their tail rectangles. On correct slots the $P_0$ contributions cancel. At $W'=j$ the target vector has a single 1 since the offset is $-1$. For $\lambda(W'-j)=2$ the offset is $+1$ and the vector vanishes. Thus $\prod_{\lambda\ne0} D_{\lambda j}=[W'=j]$ whenever all predictions are correct. This works with intersecting lists. Sum the five products weighted by $\theta^j$ to recover the character table. Over three, parity of bits $b_i$ is $(1-\prod_i(1-2b_i))/2$, so log rank is at most the sum of $\log(1+\operatorname{rank}_3 b_i)$ plus a constant. We apply this to the $Q$ slots and to **one parity prediction per tail scale**.

## 4. Force a cost at every probability scale

Assume the grid error is $\le n^{-b}$ for fixed $0<b\le1$, reducing the original exponent slightly if necessary. Suppose $\mathcal L\le n\log^2 n$ since otherwise we are done. At scale $i\ge0$ group rectangles of mass $\mu$ with
\[
             2^{-i-1}<\sqrt\mu\le2^{-i},\qquad
       f_i=\sum_{\text{scale }i}\sqrt\mu .
\]
Their number is at most $2^{i+1} f_i$ and expected hit count at most $2^{-i} f_i$, with multiplicities. Drop $i>J=\lceil6\log n\rceil$ at error $o(n^{-3})$ by summing the latter bound. Denote the error indicator of this truncated XOR by $E$. For each integer $1\le k\le\lfloor (b/5)\log n\rfloor$ put
\[
 B_k=n2^{-k/4}+\sum_{i=0}^J 2^{-|i-k|/2} f_i,\qquad
 d=\left\lceil 500\,2^k B_k/n\right\rceil .                       \tag{6}
\]
All constants below are uniform in this range. The prefix $i<k$ plus bias has binary rank at most $1+2^{k+1}B_k\le nd/100$. Also $d=O(n^{b/5}\log^2 n)$ and $d\le n/20$ eventually. Let $T_i$ be the number of active rectangles at scale $i$. Use §3 with this prefix and
\[
 G=n^{b/2}E+
    \frac{\sum_{i=k}^J 2^{(i-k)/4}T_i}{2^{-k}B_k}.
\]
The first term has mean $o(1)$ and the second mean $\le1$ by (6). The polynomial bound on $G$ follows from the count bound, the cutoff $J$ and the base term in $B_k$. The expected total slot error over the twenty substitutions is $O(d n^{-b/2})=o(1)$. For a fixed substitution, at $i=k+l$ the expected number of pulled-back hits is at most $C A 2^{-l/4}$ where
\[
 A=d2^{-k} B_k=\Theta(B_k^2/n).
\]
For fixed $\tau$ there are at most $H_i=20d\,2^i f_i$ rectangles including the split into five offset masks. The expected hit estimate includes the random $\tau$. Apply (2) on the law including $\tau$, since the sign and bin construction uses just the count bound and that expectation. Equivalently regard $\tau$ as a parameter of the list of bits and bound rank only after fixing it. The actual list length is deterministic by padding with empty terms.

Use $w_i=\max(1,CA2^{-l/4})$ with sufficiently large $C$, and error $10^{-6}/(l+1)^2$. Since $f_i\le 2^{l/2}B_k$,
\[
  H_i/w_i\le C'2^{2k+7l/4},\qquad
  \sum_{i=k}^J O\big((l+1)\sqrt{w_i}\log(2+H_i/w_i)\big)
       =O\big((k+1)B_k/\sqrt n+\log^3 n\big).                    \tag{7}
\]
Indeed the square-root term beyond 1 decays as $2^{-l/8}$. The $Q$ slots add $O(d\log n)=o(\sqrt n)$ to log rank. Taking the four products and five-term sum changes these estimates by constant factors only. The expected fraction lost, including missing rows, is at most $4\cdot5^{-12}+o(1)+40\cdot10^{-6}<1/512$. Fix the translation and all signs jointly. CQW over three on $r=\Theta(n)$ forces
\[
                 B_k\ge c\, n/(k+1)
\]
for each such $k$. Summing (6) over $k$ costs only $O(n+\sum f_i)$ by the convergent geometric series. The lower bounds sum to $\Omega_b(n\log\log n)$. This proves the claim about (3). Charging $\log n$ at every scale in (7) would lose the harmonic gain.

### Gate consequences and an adversarial cover

An equality $[L(x)=R(y)]$ between arbitrary labels is a disjoint union over matched labels. For label masses $p_z,q_z$ its cost in (3) is $\sum_z\sqrt{p_z q_z}\le1$ by Cauchy–Schwarz. A conjunction of affine congruences modulo divisors of six is such an equality, by bundling all left and negated right residues with the offsets. This permits unboundedly many tests and dense coefficients on both sides. In fact, if binary term $j$ has $b_j$ arbitrary bottom tables in addition to any number of coset tests, its charge is at most $3^{b_j}$. Expand each arbitrary test with accepting set $A$ over two as either the XOR of its accepted equalities or one plus the XOR of rejected equalities, whichever uses fewer summands. The smaller of $|A|,7-|A|$ is at most three. Distribute products over these sums. Thus $\sum_j3^{b_j}=\Omega_a(N\log\log N)$, a superlinear gate bound even for $b_j\le(1-\delta)\log_3\log\log N$ at fixed $0<\delta<1$. Complementation of a **whole term** in a score is absorbed in its bias and coefficient. More generally any available rectangle XOR expansion of bounded cost per binary term suffices, measured on the original bit cut.

For an exceptional table take $P$ to be the original binary bit and $Q$ the row-zero value of the selected column. A constant column, if present, forces an error on at least one label. Approximate just the ternary list at error $m^{-D}$ for a sufficiently large fixed $D$. With polynomially many terms its column indicators have polynomial ternary rank. Equation (1) with $\rho=1/10$ bounds the constant-column mass by $O(\mathrm{err}+m^{-D})$. The simulated $Q$ therefore gives inverse-polynomial XOR error. If counting total gates one may assume $s\le N^2$, the other case being immediate. It suffices to assume a polynomial count for terms used by the ternary projection when charging just the binary list.

For an OR of two CRT successes $A_1B_1\vee A_2B_2$, the $00$ event in either family misses positives and has mass $O(\mathrm{err}+m^{-D})$ by (1). A $11$ event on a negative forces a false positive or the opposite $00$, so has the same order of mass. Use simultaneous replacements for **estimating** the mass of each native pattern, retaining the original binary bits afterwards. Outside these exceptions the answer equals both $A_1\oplus B_2$ and $A_2\oplus B_1$. Apply (3) to each binary success of equality-type terms, allowing arbitrary ternary terms of polynomial total count. On GIP5 fix a third word of weight at least $m/3$ and inactive bits by averaging, losing a constant error factor. Equality tests remain equalities. For abstract rectangle costs on a singleton cut keep that singleton live and use Jensen as for the grid.

**Try to remove the condition.** For $h$ independent pairs, disjointness is one legal AND of $[x_i+y_i\ne2\bmod6]$. It has $3^h$ ones. Every contained rectangle uses at most $2^h$ entries since the possible left and right coordinate supports are disjoint. Thus every cover by contained rectangles, even overlapping, costs at least
\[
                 (3/4)^h / 2^{-h/2}=(3/\sqrt8)^h
\]
in the square-root measure. The same proof with a factor $1/2$ works for contained boxes capturing half the ones. In particular one-sided disjoint accepting leaves need not have bounded cost. This argument says nothing against XORs using boxes spilling outside the support. Conversely a single equality on $2^h$ uniform labels has rank $2^h$ in both fields but cost exactly one. Thus (3) goes beyond a bounded-rank charge.

## 5. Depth four, both polarities

### Which child tables can carry a reverse witness?

Call a rectangle table an accepting set $I\times J$ on the two residues. There are $1+3\cdot7=22$, and as many complements. Among the 46 nested tables, the 22 complements group under OR. The remaining 24 each have an AND minor. Indeed a nonrectangular zero set contains two diagonal zeros with an off-diagonal one, and the fourth entry must be zero by nesting. Permute rows and columns to put the one last. The dual split applies to AND. This counts constant and single-prime tables without double-counting the empty set. A family containing **any one** of the 24 as its allowed repeated child type can realize arbitrary ORs of successful CRT equalities. Feed the binary success to the two rows and map the ternary success to the two columns as in §1, expanding the ternary quadratic at most once over the common term list. Conversely an arbitrary OR of arbitrary tables expands to at most six singleton tests per child on the very same list. Thus the hard OR cases among the 46 are polynomially equivalent under this compilation. This includes the 6 tables with columns $00,01,11$ in some order and their row swaps, as well as the nondegenerate rectangular cases.

For a single nested table orient the row bit so each switch outputs that bit. Write $c,s_0,p_0$ for the probabilities of a constant-one column, switching column and row one. With the marginal laws fixed, the output range is
\[
   [c+\max(0,p_0+s_0-1),\ c+\min(p_0,s_0)] .
\]
Both endpoints are attained by allocating row-one mass last or first to the switching columns. Its width is at most $1/2$. Applying (1) separately to the three marginals gives error $\ge1/10-O(\rho+m^{-D})$, since if the endpoints are $L,U$ the ideal lower bound is $(1-U+4L)/5$. Fair switches and row bits paired identically on positives and oppositely on negatives, with the other column constant zero, attain $1/10$. This recovers the 46-table bound after a common constant-error simulation. The 22 grouped OR tables give a complement of a rectangle on the two whole lists, with the same marginal reasoning or the stronger grouped estimate in 42I. Two successful singleton children already realize XOR by testing the opposite pairs, with unique witnesses.

### An obstruction after input-dependent deletions

Write a reverse OR as $C=\bigvee_i A_i B_i$ with native binary and ternary predicates respectively, after splitting child tables as necessary. Each is a constant-degree polynomial on the actual $E_j$ in its field. Permit **any** pruning to
\[
 U=\bigvee_i (M_i A_i),\qquad V=\bigvee_i(N_i B_i),
\]
where $M_i,N_i$ are Boolean functions with polynomial representations of fixed bounded degree on the list in their respective fields. Row-only or column-only coefficients are allowed on one chosen side of the cut, consistently for the entire family. Suppose $C\Rightarrow UV$ on actual inputs. There need be no implication on independent virtual vectors. For any fixed $\gamma>0$ either $s\ge2^{c_\gamma\sqrt m}$ or
\[
 \boxed{\Pr[F=0,C=0,U=V=1]\ \ge\
       4/5-8\Pr[F=1,C=0]-\Pr[F=0,C=1]-\gamma .}                 \tag{8}
\]
In particular, at error $1/100$ take $\gamma=1/100$. At least $0.71$ of **all** inputs must have surviving witnesses with different indices and no joint success. This holds for every permitted pruning. There is no charge for the number of children. The constant in the exponent can depend on the degree.

To prove it, approximate the common list to sufficiently small constant error. For either prime $p$, a uniform linear combination of the pruned native bits is nonzero with probability $(1-1/p)$ times their OR, exactly, by exposing the coefficient of a nonzero bit last. On simulated bits the nonzero test is the $(p-1)$-st power. Its log rank is $O(\log(2+s))$ with degree and accuracy fixed, even with uncharged fan-in. Indeed expand in common monomials of the simulated list, collecting all coefficients first. A row-dependent coefficient is a rank-one mask. This step uses the shared list essentially for uncharged, row-dependent choices. Average (1), rescale and pay the common simulation error once. Thus $|\Pr[U=0,F=0]-4\Pr[U=0,F=1]|$ is arbitrarily small. The positive joint mass is at most $\Pr[F=1,C=0]$, and likewise for $V=0$. Subtract the two negative losses and the false positives from $\Pr[F=0]=4/5+o(1)$ to get (8). In the equal-marginal relaxation the factor eight is sharp for small missed mass and no false positives. On positives use identical active sets for the two events, missing a fraction $l$. On negatives use disjoint missing sets of fraction $l$ each. Distinct witness indices can implement these event laws by swapping two uniformly chosen complementary indices on negatives and using the same index on positives whenever active.

**A depth-four consequence.** Take arbitrary groups of successful equalities. In group $g$ use a common binary score predicate $P_g$ and as many different ternary tests $Q_{gi}$ as desired. Let $D_g$ be pairwise disjoint selectors on the actual input, each an AND of any number of bottom tests. Use children testing $D_g P_g$ and $Q_{gi}$ jointly. The binary products distribute over the score by making $D_g E_j$ additional inner conjunctions and using $D_g$ for its bias. Count the resulting terms, including selectors. The ternary projection can be completely dense. Prune the ternary side by $D_g$. The two ORs now agree jointly with $C$ because at most one group is live, so (8) gives $2^{\Omega(\sqrt m)}$ at error $1/100$. More generally the selectors can overlap if on each input all selected groups with children have identical binary success bits. Even violations on up to $0.70$ of inputs are allowed by (8) at the stated gap. No length or activity bound applies inside a group. Complementing yields the dual AND result (with labels interchanged in the proof when predicting $1-F$).

This class can have incomparable full virtual rows. Use a selector $D$ and its complement, both unary, independent binary predicates for the two groups, and independent ternary tests. Two separate formal binary assignments can select either group and produce rows accepting on the first or second ternary test. They are incomparable. Actual disjointness of the selectors enables the common pruning in the two fields. Without some such restriction (8) is a necessary condition only. Two complementary successes in the fair-mask XOR coupling already produce crossed witnesses on every negative. In the dual statement for $1-F$ the analogous lower bound on crossed mass is $1/5-\tfrac12\Pr[1-F=1,C=0]-\Pr[1-F=0,C=1]-\gamma$. Use disjoint selectors or a violation bound below this smaller cutoff.

### A fourth-root construction and a sharp symmetric test

Let $Z$ be the **integer** number of product bits equal to one. It is binomial with parameter $1/4$ or $1/8$. Keep an integer interval $I$ of length $O(\sqrt m)$ about its mean containing probability $\ge99/100$, by variance. Let $P,Q$ be the first powers of two and three strictly above $\sqrt{|I|}$, respectively. For each $t\in I$ with $5\mid t$ use one successful mod-six test of
\[
           3(1-[Z=t\bmod P])+4(1-[Z=t\bmod Q])=0\bmod6 .
\]
Here the notation inside the brackets means congruence. For example, $[Z\equiv a\bmod P]=\sum_{j=a}^{P-1}(-1)^{j-a}\binom ja\binom Zj$ in characteristic two for $0\le a<P$, by binomial inversion, and likewise over three. The native equality predicates are linear combinations of $B_j(Z)=\binom Zj$ for $0\le j<P$ or $Q$, respectively, in their own field. On the first period the evaluation matrix is unit triangular. Periodicity follows from $(1+X)^{p^i}=1+X^{p^i}$ modulo $p$. Each $B_j$ is the corresponding elementary symmetric polynomial in the product bits. Its monomials are single legal inner conjunctions. The common list has size $2^{O(m^{1/4}\log m)}$. Different retained $t$ have different residues modulo $PQ$, hence the tests are disjoint **even outside the interval**. Their OR is correct on $I$. A top mod-six test for one, or a parity gate, works equally well. For the AND use inequalities on the complementary list of $t$. A threshold for at least one also works, and majority can be padded with constants. Taking the full interval gives exact size $2^{O(\sqrt m\log m)}$ for this depth-four order.

**Symmetry restriction for the converse.** Require each native child score individually to be a symmetric function of the $m$ product bits, of multilinear degree at most $D$ over its field. Uniqueness of multilinear polynomials on the cube follows by subset inversion. Thus coefficients depend only on subset size. The period in that field divides the first power of its prime strictly exceeding $D$. Call these powers $P,Q$ again. Every decoder of arbitrarily many such children has period $PQ$. This hypothesis is on the scores, much stronger than symmetry of the target.

For a shift $h$, total variation of the binomial law from its translate is at most $|h|\,O(m^{-1/2})$ by unimodality, telescoping and the central mass bound from Stirling's formula. The residue modulo five tends to uniform by the geometric sum of fifth roots applied to the independent bits. Since $5\nmid PQ$, $F(Z)$ differs from $F(Z+PQ)$ with probability $2/5+o(1)$. The output is unchanged, so $2\mathrm{err}+O(PQ/\sqrt m)\ge2/5-o(1)$, extending by periods to all integers. Hence $D=\Omega(m^{1/4})$ at error $1/100$.

For **one** top table with $D\le c\sqrt m$ and small $c$, any native event is approximately independent of the label with additive error $O(c+m^{-1/2})$. Compare its joint masses after shifts by $0,\ldots,4$ times its own period, which traverse the labels. For the 46 this contradicts the coupling test. For the 18 the one possible constant column has mass at most $5\mathrm{err}+O(c+m^{-1/2})$ by charging its wrong label. The resulting XOR predictor has error $\le6\mathrm{err}+O(c+m^{-1/2})$. Its binary mixed difference at offsets $0,P,Q,P+Q$ vanishes identically since each share cancels in pairs. The target mixed difference is one on at least two residues, as the four offsets include zero once or twice and $P,Q$ are nonzero modulo five (if $P=-Q$ the other two are distinct). Four shifted error probabilities sum to at most $24\mathrm{err}+O(c+m^{-1/2})$, a contradiction. Thus $D=\Omega(\sqrt m)$. Interpolating on the central interval in a single prime attains this order for any nonconstant gate by fixing one projection and choosing two distinguishable values in the other.

For an explicit list of positive product monomials these bounds give $2^{\Omega(m^{1/4}\log m)}$ at depth four and $2^{\Omega(\sqrt m\log m)}$ for one table. First discard degrees above $m/2$ at exponentially small binomial tail cost, applying the argument with that slack. A surviving nonzero degree $d$ requires all $\binom md$ monomials of that degree by symmetry, and $\binom md\ge(m/d)^d$ with binomial counts increasing up to the midpoint. This matches the corresponding interval constructions. For exact computation repeat on a uniform integer weight in $[0,\lfloor m/2\rfloor]$ after the same truncation. The shift cost becomes $O(|h|/m)$ and residue imbalance $O(1/m)$. The degree bounds become $\Omega(\sqrt m)$ and $\Omega(m)$, respectively, giving $2^{\Omega(\sqrt m\log m)}$ and $2^{\Omega(m)}$ monomials. The full interval construction and direct single-prime interpolation on all $m+1$ weights meet them in exponent order. No such inference about monomial count is valid for the dense modular bottom model. In fact the carry upper bound in §2 need not use symmetric score polynomials.

## 6. Three successful branches under noise

The step beyond two branches here is to **change the weight of the positive label before pairing lists**. We work with ordinary native ranks and (1). Suppose
\[
 C=\bigvee_{i=1}^3 A_i B_i,\qquad
 \Pr[C\ne F]\le1/100+o(1),
\]
where the $B_i$ have polynomial ternary rank. We may assume all $A_i$ have binary rank at most $m^2$ since otherwise the next conclusion is immediate. Then
\[
                 \max_i\operatorname{rank}_2 A_i=\Omega(m\log m).
                                                                    \tag{9}
\]
In particular (9) holds after any simultaneous simulation of polynomial size with polynomial native ranks and added error $o(1)$, for arbitrary bottom tests. It counts actual inner gates if each binary term costs bounded binary rank, for example with bounded fan-in. It does not count arbitrary conjunctions at unit cost.

Write $e_+,e_-$ for error conditional on positives and negatives. Let $h_+,h_-$ be the respective means of $[A_i=B_i]$ for an additional uniform $i$. Put $a=|A|$, $b=|B|$ for the two support sizes and $c=|\operatorname{supp} A\cap\operatorname{supp} B|$. By (1), the two conditional expectations of $a+b$ have a common value $\mu$ up to $o(1)$. On positives $\mu\ge2(1-e_+)-o(1)$ and $\mathbb E_+ c\ge1-e_+$. On negatives $\mathbb E_- c\le3e_-$. Since the number of agreements is $3-a-b+2c$,
\[
  3(h_+-\tfrac83 h_-)
     \ge \tfrac13-\tfrac{16}3 e_+-16 e_- -o(1)
     \ge \tfrac1{15}-o(1),                                       \tag{10}
\]
using $e_++4e_-\le1/20+o(1)$. Let $f(0)=-1$, $f(j)=2/3$ otherwise. Every normalized Fourier coefficient on five has magnitude $1/3$, including the constant. For some fixed $i$ take $P=1-A_i$, $Q=B_i$. The sign of their XOR is negative on agreement. Averaging over $i$ first shows that this choice can attain
\[
 \mathbb E (-1)^{P+Q} f(W)
    \ge \tfrac13+\tfrac25(h_+-\tfrac83h_-)-o(1)
    \ge 77/225-o(1).                                              \tag{11}
\]
The numerical bound is attained for this marginal calculation. On each label take both supports empty with probability $1/20$. Otherwise use uniform matching singletons on positives and uniform distinct singletons on negatives. The conditional agreement rates are $1$ and $11/30$, respectively, and the positive missed mass is $1/100$. This is a coupling without rank assumptions. An unweighted XOR error estimate does not give the needed margin here. Use a full field grid of $n=\Theta(m)$ pairs as in §3 **without** fixing the last symbol, hence with fixed shift $e_0$. The mean (11) holds up to $o(1)$ on some grid by averaging, and ranks cannot increase.

### Why this margin suffices

Here are details of the variant of 48I §4.4 needed for (9). For any fixed bounded real $f$ on five with maximum Fourier magnitude $M>0$ and absolute Fourier sum $S$, a mean $\mathbb E(-1)^{P+Q}f(x\cdot y+e_0)\ge b>M$ forces binary rank $\Omega_b(n\log n)$ for fixed $f$ and polynomial ternary rank. Take $d=\lfloor c_0\log n\rfloor$, with $c_0>0$ sufficiently small depending on $f,b$. Draw $d$ independent uniform rows $X$ with replacement and let $\sigma$ be the binary sum of their $P$ rows. Draw an independent copy $Y$ conditional on the same $\sigma$. For $T=(X,Y)$ and $V$ the parity of the $2d$ selected $Q$ bits, cancellation of the binary signs gives
\[
 \Gamma=\mathbb E_{T,y}(-1)^V\prod_{x\in T} f(x\cdot y+e_0)
 =\mathbb E_{y,\sigma}\left|\mathbb E_{X\mid\sigma}
      \prod_{x\in X}(-1)^{P(x,y)+Q(x,y)} f(x\cdot y+e_0)\right|^2
 \ge b^{2d}.
\]
Average over $\sigma$ before squaring, then use independence and convexity. In (11) take any fixed $1/3<b<77/225$.

For clarity, the correlation input used on each projected frequency is the following special case of 48I (14). With a subprobability on $T$ under which a vector $v(T)$ has point masses $\le5^{-n/2}$ and uniform independent $y$, the absolute correlation of $(-1)^V$ with $\omega^{v(T)\cdot y}$ is $O(n^{-1/8})$ for complex primitive fifth root $\omega$. Indeed the parity has ternary log rank $O(d\log n)\le n^{1/8}$ eventually. On a full grid of dimension $\lfloor n/4\rfloor$ a label-mass range $>n^{-1/8}$ would allow the translate decoder of (1) with $\lceil10^7 n^{1/4}\rceil$ trials, now using direct multilinear interpolation on the trials. Chebyshev and a union bound at tolerance $n^{-1/8}/16$ give failure $\le5\cdot256/(4\cdot10^7)<1/512$. The log rank is $O(n^{3/8})=o(\sqrt n)$, contradicting CQW. Summing against the fifth roots for the bit and the constant one gives the full-grid bound. To transfer, project the vectors by a random linear map $L$ to that dimension. The expected squared Euclidean distance of the masses from uniform of equal total mass is $\le5^{-n/2}$ by collision expansion. Fix a map with exponentially small absolute-sum distance by Cauchy–Schwarz. Substitute $y=L^\top y'+\tau$ with uniform translation. For fixed $\tau$ replace projected masses by uniform ones at that cost, sample a representative per projected row conditionally, and split the extra phase into five row masks. Use dummy constant rows for missing vectors. Apply the full-grid estimate and average. There is no division by a small total mass.

Relative to $2d$ independent uniform rows the paired law has density $1/\Pr[\sigma]$ on matching sums and zero elsewhere, of second moment at most $2^{\operatorname{rank}_2 P}$. For each $\lambda\in\mathbb F_5^{2d}$ mark it at $T$ if $\lambda^\top T$ has paired mass $>5^{-n/2}$ for this combination. There are at most $5^{n/2}$ heavy values per combination. If $k=\lceil\delta d\rceil$ independent combinations are marked, a union bound and Cauchy–Schwarz give probability at most
\[
 5^{2dk}2^{\operatorname{rank}_2 P/2}5^{-nk/4}.
\]
Indeed under the independent law the fixed $k$ images are independent uniform. For sufficiently small $\operatorname{rank}_2 P\le c_1 nd$ relative to fixed $\delta>0$ this is $5^{-\Omega(nd)}$. Otherwise (9) already follows. On good tuples fewer than or equal to $5^{k-1}$ frequencies are marked. Expand the product of $f$ in Fourier characters. For each frequency apply the projected estimate on the subprobability where it is unmarked. For marked terms bound directly by absolute values. We obtain
\[
 \Gamma\le O(n^{-1/8}) S^{2d}
                 +5^{\delta d}M^{2d}+5^{-\Omega(nd)}S^{2d}.
\]
Take $\delta$ with $5^\delta M^2<b^2$ and then $c_0$ so that $2c_0\log(S/b)<1/8$. This contradicts the lower bound. The binary complement in (11) adds at most one rank, proving (9).

**Failure tests.** For uniform singleton supports agreeing on positives and uniformly distinct on negatives the two full marginal laws match. Over arbitrary XOR predictors on the two singleton indices, the best ratio of positive to negative acceptance is $3,3,5/2$ at three, four and five indices. For fixed sets of accepted indices of sizes $a,b$ on the two sides and symmetric difference size $h$, the ratio is $(t-1)h/(t(a+b)-2ab-h)$ when the denominator is positive. Zero denominator forces zero numerator for $t\ge3$. The probe enumerates all choices. At five this prevents a strict $8/3$ ratio even with perfect computation in this relaxation. At three, a uniform binary doubleton and ternary singleton chosen uniformly inside it on positives and outside on negatives also give perfect separate marginals with no complementary-pair requirement.

The flat coefficients reduce $S$ from $11/5$ to $5/3$ here, but **any fixed** $S/b>1$ leaves the displayed absolute-sum proof at logarithmic $d$ with an inverse-polynomial saving. Even replacing the tail estimate for translating trials by Chernoff does not change their inverse-square dependence on the distinguishing gap. For an independent sign noise of error $\epsilon$ the unconditioned product bias on $d$ distinct observations is exactly $(1-2\epsilon)^d$. This last example tests the Jensen input only, with no paired-fibre or rank claim. Neither a different fixed nontrivial alphabet with the same strict ratio nor merely sharpening concentration establishes $\Omega(N^{1+\epsilon})$ for constant-error generic XOR. No general impossibility of other methods is asserted.

## Verification and remaining questions

Run from the checkout root.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -W error -B rhofloor/sketches/blueprints/seam_49i_shared_ands_18_tables_and_depth4_ac0_6/probe_seam49i.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -O -W error -B rhofloor/sketches/blueprints/seam_49i_shared_ands_18_tables_and_depth4_ac0_6/probe_seam49i.py)
~~~

Both Core 4 runs exited zero. Comparing the complete encoded streams, including the last newline, gave identical stdout, 444 bytes with SHA-256 `c28f6a24e05d5be7585d56fb1a6fa2e1f978ca8172d64cf7a67a2ddc87d22a65`. The checks use integers, rational probabilities and prime fields, with explicit exceptions in both interpreter modes.

* All 64 tables give the $46+18$ classification and both $22+24$ polarity splits among the 46. The 432 shifted XOR lifts use the two specified column types. All 9,016 coupling fibres at denominator six attain every integer between the two endpoints, with minimum error $1/10$.
* The 1,296 independent dot-product inputs check CRT packing. Example native ranks are 2 and 5. On four rows the constant and linear span grows from three to four on adjoining a quadratic product. The simultaneous-failure test covers residues $1,3,4$.
* The signed Lucas and mod-five carry tests cover integers $-200$ through 200 and orders 1 through 9. A smaller arity-three tree with nine signed leaves has output counts $4921,9841,4921$ at $-1,0,1$. This checks the carry algebra, separate from the arity-81 variance estimate.
* The scale test uses three matchings with 2, 4 and 8 labels. On four-pair disjointness all nonempty choices of left family give maximum contained area 16 against 81 ones, hence cost at least $81/64$.
* The cancellation tests use 108 pivot words, 10,800 shifted evaluations with both offsets and 32,768 dense-parity and residual masks. Three-branch checks cover all 64 pairs of support patterns, the $77/225$ bias and the three singleton ratios.
* The CRT window uses periods 8 and 9 on 72 consecutive weights starting at 34, with 5,184 ordered comparisons. Among 80 mixed differences 48 are one, with the minimum per pair of shifts $2/5$. The old $12/25$ paired baseline is checked separately from the weighted bound.

These are finite tests of steps, not numerical certifications of asymptotic rigidity. The main missing gate argument is a way to control the binary tail of **arbitrary** accepting sets without paying for a positive rectangle cover. For reverse OR, crossed witnesses are necessary but compatible with exact opposite-pair masks. For constant-error rank, the projected correlation estimate still must compete with an exponentially shrinking paired signal. The fourth-root construction leaves room for smaller stretched-exponential lower bounds at depth four.
