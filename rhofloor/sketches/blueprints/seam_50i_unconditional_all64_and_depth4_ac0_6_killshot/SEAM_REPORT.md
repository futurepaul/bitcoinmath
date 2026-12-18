# Seam 50I · Conditioning on ternary witnesses and the cost of signed cancellation

Stage 1. [Exact finite checks](probe_seam50i.py). All logs are binary. The local proof references are 47I at `74e6cb8`, 48I at `c2a3c93` and 49I at `c1e1db0`. These are separate commits, outside the branch based at `eb09d00`.

Write $W=\sum_{j=1}^m x_j y_j\bmod 5$, $F=[W=0]$, $N=2m$, with independent uniform bits. A term $E$ is an AND of arbitrarily many predicates $[L\bmod 6\in S]$ on integer affine forms. Count distinct terms, including bypasses. Each branch has two affine scores on the list, over two and three. Coefficientwise $3u+4v$ packs both into one mod-six score. A table is any Boolean function of the two scores. Reverse OR means $C=\bigvee_{i=1}^t A_i B_i$ with binary and ternary success bits, respectively. The rank results also allow arbitrary Boolean matrices in place of these bits. Ranks use the $x\mid y$ cut and the indicated prime fields.

## Results and dependencies

* **No CQW theorem is needed.** Loop 1 derives the required constant-error rank estimate directly from the earlier spectral plane and Fourier rectangle theorems. This gives $2^{\Omega(\sqrt N)}$ terms for the 46 nested depth-three tables, even at error $1/10-\gamma$ for fixed $\gamma>0$, and for an indicated grouped depth-four class. These are unconditional consequences of existing mathematical theorems in the usual sense. The proof still uses tensor geometry. It is **not** a self-contained elementary proof of rigidity. The estimates below can alternatively use the CQW input indicated in Loop 1. None requires both routes.
* **Growing ungrouped reverse OR.** At error $1/100+o(1)$ with polynomial ternary ranks and $t=o(\log N)$, some parity of a subset of the $A_i$ has binary rank $\Omega(N\log N/(1+t))$. Thus some individual rank is $\Omega(N\log N/(t(1+t)))$, superlinear for $t=o(\sqrt{\log N})$, including growing $t$. The first bound charges a shared binary dictionary only once. A bound using the effective number of ternary patterns can be stronger. Loops 5–6 prove this by conditioning on one pattern and resampling inside a row-sum class.
* **All 64, arbitrary tests, a necessary tradeoff.** Loop 4 replaces the rectangle requirement by a scale-by-scale tradeoff between binary approximation rank and residual mass. The approximants must have controlled ternary rank. A bounded sum of these costs per binary term suffices for $\Omega_a(N\log\log N)$ terms at error $N^{-a}$, $a>0$. There is no bottom syntax restriction in the tradeoff. A separate six-residue construction improves 49I's $3^{b_j}$ charge to $2^{b_j}$ for $b_j$ arbitrary tests alongside unlimited equalities.
* **Why this still falls short.** Loop 3 proves that even with spill and cancellation a single $h$-pair Disjointness term costs at least $2^{(0.04)h}$ in 49I's square-root measure for large $h$. It uses a second geometric result on Kronecker powers. A separate elementary proof gives $\Omega(\sqrt h)$. Loop 4 builds linear lists passing the numerical tradeoff at every scale, even allowing arbitrary individual binary approximations. Loop 2 tests the absolute Fourier estimate against joint weights. I do not get superlinear **term count** on all 64 without a cost hypothesis, a power improvement over $N\log N$ for general constant-error XOR ranks, or a stretched exponential for unrestricted reverse OR. No separation for general $\mathrm{AC}^0[6]$ or P versus NP follows.

## Loop 1 · Remove the invocation of CQW and check the error budget

### External inputs and a direct calculation

Use [OpenAI, *The logarithmic exponent of finite Fourier transforms*, Theorems 2.1–2.2](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/paper.pdf), over the algebraic closure of the working field. See also the precise [Kominers–Thaler restatement, §§2–3](https://hexagonmath.org/pdf/2612.01917v1#page=9), whose Theorem 1.2 already suffices for the applications. The calculation below is a fixed-aspect-choice version of this geometric argument. No priority claim is intended.

For a $K$-square matrix $M$, place the two copies of the row index at the left corners and of the column index at the right corners of a rectangle of height $l$ and width $w$. The tensor has coefficient $M_{ij}$ on $(i,i,j,j)$ and zero elsewhere. Write $P_M(l,w)$ for its price, $L=\log K$. We use the following facts.

1. The price is subadditive in the pair of dimensions by convexity and homogeneity in the placements. At $(0,w)$ it is $w\log\operatorname{rank} M$ and at $(l,0)$ it is $l\log|\operatorname{supp} M|$. The two resulting two-site matrices are $M$ padded with zeros and the diagonal of its entries. Basis changes reduce each to a copy tensor.
2. For a matrix sum, $2^{P/(l+w)}$ is subadditive by folding the direct sum at each site, with value zero on the zero matrix. In particular the price of a sum of two is at most the larger price plus $l+w$.
3. The universal upper bound is $L(l+\sqrt{l^2+w^2})$, with equality for the full character table of an admissible finite abelian group. For the upper bound copy each label to the center from its two corners, then apply $M$ as a functional there. The two triangle semiperimeters add to the indicated length. Saturation is the substantive Fourier theorem.

Take the group $\mathbb F_5^r$, $K=5^r$, either characteristic two or three. The group order is a unit, $X^5-1$ is separable, and a primitive root $\theta$ gives $K$ distinct characters by testing unit vectors. Extension preserves ranks by minors. Put $T_{xy}=\theta^{x\cdot y}$. Suppose $T=A+E$, $L\ge100$, $\log\operatorname{rank} A\le\sqrt L/10$ and $|\operatorname{supp}E|\le K^2/512$. Ignore any zero summand. At $(1,w)$ with $w=2/\sqrt L$,
\[
\begin{aligned}
 P_T&=2L+4/(1+\sqrt{1+4/L})>2L+1.9,\\
 P_A&\le 2L+w\log\operatorname{rank}A\le 2L+0.2,\\
 P_E&\le (2L-9)/2+L(1/2+\sqrt{1/4+w^2})\le 2L-1/2 .
\end{aligned}
\]
The last line splits off $(1/2,0)$ and uses $\sqrt{1/4+w^2}\le1/2+w^2$. The sum costs at most another $1.2$, a contradiction.

Thus log rank $\le\sqrt L/10$ forces error $>1/512$. This derivation assumes no rigidity theorem. If one instead assumes [Cao–Qi–Wang v1, Theorem 3.1 (5)](https://arxiv.org/pdf/2612.21418v1#page=10), abbreviated CQW, it allows $\sqrt L$ here. Only the smaller constant is used. References below to local proofs involving rigidity substitute **the smaller bound just proved** wherever needed. I have not reverified the source papers' underlying spectral construction or run any proof assistant.

### From a native event to the circuit

Here are the transfer details so the dependence on rigidity can be checked. On uniform $x,y\in\mathbb F_5^n$ let $W=x\cdot y+e_0$ for fixed $e_0$. For every fixed $\rho>0,D>0$, any bit $H$ of rank $R$ over one prime with $\log(2+R)\le c_\rho\sqrt n$ satisfies
\[
 |\Pr[H=1,W=j]-\Delta/5|\le\rho\Delta+n^{-D},
 \qquad \Delta=\Pr[H=1].                                      \tag{1}
\]
Indeed assume $0<\rho\le1$, $\Delta>n^{-D}/2$. If the range of the five joint masses exceeds $\rho\Delta$, different cyclic translates are separated in sup norm by at least $\rho\Delta/4$, by traversing the cycle. Translate both vectors by independent uniform $a,b$. The change in label is $x\cdot b+a\cdot y+a\cdot b$. Testing that change for a specified value costs five rectangles for fixed coins. Count successes of the translated bit with each change on $M=\lceil B/\Delta\rceil$ independent trials. At fixed input the means divided by $M$ are the cyclic translate indexed by $W$. Each variance is at most $M\Delta$. With $B$ a sufficiently large constant depending on $\rho$, Chebyshev and a union bound give simultaneous tolerance $M\rho\Delta/16$ except with probability $<1/512$. Nearest translate identifies the character, and all counts then lie in $[0,2(B+1)]$ for integral $B$.

On this fixed box interpolate the decoder over the algebraic closure using products of $\binom{z}{i}$ reduced after integer evaluation. Unit triangularity suffices. On counts these are elementary symmetric polynomials of bits. Thus at fixed coins log rank is $O_B(\log(2+R)+\log M)$ by expanding products of rank-one factors. Fix coins by averaging and use the preceding contradiction for small enough $c_\rho$. The smaller masses are harmless. The bit transfer partitions pairs into groups of 16, with the left string filling the first $x$ rows of a four-by-four square and the right filling the first $y$ columns for symbols $0,\ldots,4$. Overlap is $xy$. Mark groups where both are codewords, with probability $25/2^{32}$. Except with exponentially small probability there are $\Theta(m)$ such groups by a binomial tail bound. Retain a small fixed linear number, fixing everything else and conditioning on the flags. The retained symbols are independent uniform. Averaging (1) with a larger $D$ absorbs the tail. For an average-error argument some such grid has error at most the bit error plus $o(1)$. No conditioning on a particular label is needed here.

We use the elementary simultaneous decision lemma of 48I §5.3 (proof also in 47I §6.2). One legal term on fair bits has a Boolean replacement at error $\eta$ of rank $(1/\eta)^{O(1)}$ over **both** fields, via a tree of $O(\log(1/\eta))$ affine readings. Its proof stops at a large disjoint-guard witness with disjoint invertible reading minors, charging its exponentially small pass probability under the original law and union bounding over earlier nodes. In the absence of such a witness, querying a maximal smaller one reduces a guard count or removes a reading by elimination. The constant number of reading and guard types permits geometrically increasing thresholds. Each path expands into disjoint rectangles by recording the partial residues. We use this only before grid selection. For $s$ terms take $\eta$ divided by $s+1$ per term to obtain simultaneous error $\le\eta$. The affine binary bit and any ternary column event then have log ranks $O(\log((s+1)/\eta))$, since functions on three symbols have degree at most two over three.

Among $4^3$ triples of columns, $4^3-2\cdot3^3+2^3=18$ contain both $01,10$ in binary row order. On the other 46 orient the binary bit so that every switch reads it. Write $p,c,u$ for the masses of row one, constant one and switch. The interval of possible acceptance at these marginals is
\[
 [L_0,U_0]=[c+\max(0,p+u-1),\ c+\min(p,u)].
\]
Its width is at most $1/2$. Apply (1) to each marginal, including the constant function, and bound the switch intersection on each label. Error is at least $(1-U_0+4L_0)/5-O(\rho+m^{-D})\ge1/10-O(\rho+m^{-D})$. Choose $\eta,\rho$ small compared with $\gamma$. This proves the claimed $2^{\Omega_\gamma(\sqrt N)}$ bound. The same proof covers OR of arbitrarily many children each accepting the complement of a rectangle on residues. The output is the complement of an intersection of two same-prime family events. For each family a random linear combination of its failure bits is nonzero with probability $(1-1/p')$ times their OR over prime $p'$. The nonzero test raises the combination to power $p'-1$. Collect coefficients on the common simulated list before taking ranks, so the degree is bounded independent of the family length. Average the **additive** form of (1), divide by $1-1/p'$ and complement. The resulting two marginals suffice for the interval argument.

**Adversarial check.** Fair row and switch bits equal on positives and opposite on negatives, with the remaining column constant zero, realize error $1/10$ in the ideal marginal relaxation. The estimate cannot reach that endpoint from the marginals alone. The grouped argument would fail for reverse OR because the two surviving witnesses could have different indices.

## Loop 2 · Try a joint Fourier test for constant-error XOR

Consider $D$ independent uniform five-symbol labels $z_i$, $s(j)=(-1)^{[j=0]}$, and independent sign errors $\xi_i$ of probability $\epsilon$. Even a **nonfactorizing** weight $g$ on all $D$ labels satisfies
\[
 \left|\mathbb E\,g(z)\prod_{i=1}^D s(z_i)\xi_i\right|
 \le \big((1-2\epsilon)3/5\big)^D
             \sum_{\lambda\in\mathbb F_5^D}|\widehat g(\lambda)|,\quad
 0\le\epsilon\le1/2.                                             \tag{2}
\]
Indeed the noise contributes exactly $(1-2\epsilon)^D$. Every Fourier coefficient of the remaining product is a product of $3/5$ at zero and $-2/5$ elsewhere. Expand $g$ with normalized coefficients and use the triangle inequality. The constant weight attains (2). For nonuniform independent labels replace $3/5$ by the largest single-coordinate absolute character correlation with the sign.

More generally expand $g$ in **any** linear combination of bounded atoms of modulus at most one, including joint polynomial phases or matrix entries of unitary word representations. Even without independence of the labels, the absolute correlation with a noisy sign product is at most $(1-2\epsilon)^D$ times the absolute coefficient sum when the atoms and clean signs are independent of the noise. This follows by conditioning on everything except the errors. Thus a proof seeking a signal larger than $n^{-c}$ times that sum, for fixed $c$, cannot guarantee it on this test for $D=\omega(\log n)$ at $\epsilon=1/100$. Changing only the basis in the independent product step cannot give the requested power improvement. The fixed three-party singleton-cut specialization of GIP5 also retains the original five-symbol problem by fixing the other block and then the inactive coordinates. This is not a reduction of general NOF sums to a matrix rank.

**Attempt to break the obstruction.** Conditioning on equal row sums can make the second moment much larger than the independent product. Even a random sign of mean zero has squared conditional mean one if the class reveals it. Equation (2) only tests a lower bound obtained **before** that conditioning, such as the Jensen step in 48I §4.4. The noise model need not admit low native ranks. It is not an upper bound on the paired statistic for actual low-rank shares, or an obstruction to a higher-order norm argument that avoids the absolute expansion. Loops 5–6 change the conditioning itself.

## Loop 3 · Let rectangles spill arbitrarily

Put $K=2^h$ and $D_h(x,y)=[x\wedge y=0]$ on $h$ bit pairs. This is one conjunction of $[x_i+y_i\ne2\bmod6]$. The charge of a rectangle on $a$ rows and $b$ columns is $\sqrt{ab}/K$.

### Elementary test

Complement the columns, making the matrix $[x\subseteq y]$. At every internal prefix of the depth-$h$ binary tree take rows in the left child and columns in the right child. The block is a smaller subset matrix, triangular with diagonal one in a linear extension. Its rank is the number of leaves in either child. The sum of these ranks is $hK/2$ over any field.

A rectangle contributes rank at most one per hit block. The number of hits is at most $h\min(a,b)$ by counting ancestors, and at most $a+b$ since each hit is a branching node of the tree spanned by the union of its row and column leaves. Their geometric mean is at most $\sqrt{2hab}$. One changed entry lies in at most one block, by the first differing position. Therefore even with $e$ arbitrary entry errors a field sum of supported rank-one terms must have charge at least
\[
                 (h/2-e/K)/\sqrt{2h}.                            \tag{3}
\]
A free bias costs at most one extra charge. This already rules out dimension-free exact XOR charge. It gives no useful bound when $e$ is much larger than $hK$.

### An exponential obstruction including approximation

Here we additionally use [Tomar v5, Theorem 4.2 and Lemma 4.11](https://arxiv.org/pdf/2612.00720v5#page=37). The maximal-price theorem uses the spectral plane input (Hypothesis F there). We use the nonzero-entry case on an auxiliary matrix. The following argument controls **geometric mean** of the two sides of each box directly. A lower bound on the sum of the two wire counts by itself would not imply this.

For fixed $0<\alpha<1$, $\beta\ge0$, suppose
\[
             \alpha^2+(2\beta+1-\alpha)^2<1 .
\]
Then over two, for sufficiently large $h$,
\[
 \operatorname{rank}_2 A\le K^\alpha
 \quad\Longrightarrow\quad
             |\operatorname{supp}(D_h-A)|>K^{1+\beta}.            \tag{4}
\]

To see the geometric implication first, let an order-$K$ matrix $M$ saturate the rectangle bound in Loop 1. It cannot be a sum of rank $O(K^\alpha)$ and support $O(K^{1+q})$ with $q\ge0$, $\alpha^2+q^2<1$. Choose $w>0$ with $\alpha<w/\sqrt{1+w^2}$ and $q<1/\sqrt{1+w^2}$. At $(1,w)$ divide prices by $\log K$. Split $(0,z)$ off the low-rank summand and $(z,0)$ off the sparse one for small fixed $z>0$. Their upper bounds are, respectively,
\[
 1+\sqrt{1+(w-z)^2}+z\alpha+o(1),\qquad
 1+\sqrt{(1-z)^2+w^2}+zq+o(1).
\]
Both derivatives at zero are strictly negative ignoring the vanishing terms. Both prices thus fall short by $\Omega(\log K)$ while addition costs only $1+w$. This proof works with any fixed constant factors in the budgets.

Over the algebraic closure choose $\phi\ne0,1$. For $D=D_1$ and $P$ the two-row swap,
\[
 \begin{pmatrix}1&1\\1&\phi\end{pmatrix}
 =\operatorname{diag}(1,\phi)\,P D\,\operatorname{diag}(1,(1-\phi)/\phi)\,D .
\]
Tensor $h$ times. The left side now saturates by Tomar's theorem. Suppose $D_h=A+E$ violates (4). Terms having at least one $A$ in the product have combined rank $\le2K^\alpha$ by grouping $A$ times the full right factor and $E$ times $A$, retaining the monomial factors. In the remaining $E$ times diagonal times $E$, remove middle indices whose left column has more than $K^{1+\beta-\alpha}$ nonzeros. Their contribution has rank at most $K^\alpha$ by counting. Each remaining nonzero on the right produces at most $K^{1+\beta-\alpha}$ entries on the left, giving support $\le K^{2+2\beta-\alpha}$. The outside monomial factor preserves support and rank. This contradicts the preceding implication with $q=2\beta+1-\alpha$. Using a square of the total error count instead would lose this conclusion.

Take $\alpha=19/20,\ \beta=13/100$, so $q=31/100$ and $\alpha^2+q^2=4993/5000$. If a signed expansion has normalized charge $L_*$, keep only boxes with $\sqrt{ab}>K^{9/100}$. Their rank sum is at most $K^{91/100}L_*$. All others together affect at most $K^{109/100}L_*$ entries. Thus
\[
                   L_*>K^{1/25}                                  \tag{5}
\]
for exact expansion by (4). At up to $K^{1+\beta}/2$ errors the same argument gives $L_*>K^{1/25}/2$. The general cutoff exponent is $(1+\beta-\alpha)/2$, giving any exponent strictly below $(\sqrt{10}-3)/4$ by taking $\alpha=3/\sqrt{10}$ and $2\beta+1-\alpha$ just below $1/\sqrt{10}$. No positivity occurs anywhere.

**Checks against overreach.** Over two the all-nonzero $2$-square matrix has rank one, so the scalar extension in the product is essential. Applying saturation to $D_h$ itself would fail already on the support axis. For errors at least $(3/4)^h$ as a fraction of entries the zero predictor suffices. The lower bound concerns small errors on a single term and says nothing by itself about the rank of a parity of terms.

## Loop 4 · Cancel approximants, then charge the residual bits

Here is a necessary condition that does not start from a box decomposition. Take
\[
 P=b_0\oplus\bigoplus_{j=1}^s E_j,\qquad Q\ \text{of polynomial ternary rank},
 \qquad \Pr[P\oplus Q\ne F]\le N^{-a}
\]
for fixed $a>0$. Allow a constant factor in this error. Assume $s\le N\log^2 N$ for the tradeoff. For any fixed $C_0\ge2$, and separately for each integer $1\le k\le c_a\log N$, choose **any** Boolean $U_j$ with $\log(2+\operatorname{rank}_3 U_j)\le C_0(k+1)$. Write
\[
 r_j=\operatorname{rank}_2 U_j,\quad \delta_j=\Pr[U_j\ne E_j],\qquad
 B_k=N2^{-k/4}+\sum_j (2^{-k}r_j+2^k\delta_j).
\]
Then for small enough fixed $c_a>0$,
\[
 B_k=\Omega\left(\frac{N}{k+\log(2+s/N)}\right),\qquad
 \sum_j\sum_{k\le c_a\log N,\ k\ge1}
        \min_{U_j}(2^{-k}r_j+2^k\delta_j)=\Omega_a(N\log\log N). \tag{6}
\]
Constants may depend on $C_0$ and the polynomial ceiling. The second claim follows by harmonic summation since $\log(2+s/N)=O(\log\log N)$ and the base terms sum to $O(N)$. The minima have the displayed ternary rank constraint.

In particular if the sum of the costs per term over scales averages $O(1)$, this gives a superlinear term count. For example one can use the cheaper of zero and the term itself whenever admissible. If $r=\operatorname{rank}_2 E\ge1$, $\operatorname{rank}_3 E\le(2+r)^C$ and $r\Pr[E]=O(1)$ uniformly, switching at $\max(1,\lceil\log r\rceil)$ gives bounded total cost for suitable $C_0$. For equality of arbitrary labels retain just the matched boxes with $\sqrt{\Pr[R]}>2^{-k}$. At most $2^k$ survive by Cauchy–Schwarz, and each box contributes $O(\sqrt{\Pr[R]})$ over all scales by geometric sums. The criterion also allows approximation and nonrectangular residuals.

### Proof with simultaneous rank and activity accounting

Use $b=\min(a/2,1/2)$ and, for example, $c_a=b/8$. We give details of the change to the weighted selection proof of 49I §§2–4. Suppose $B=B_k\le N$, since otherwise the first inequality holds. Set
\[
 L_0=\lceil 2k+\log(2+s/N)\rceil,\qquad J=\lceil 10\log N\rceil .
\]
For $0\le l\le J$ choose Boolean decision replacements $V_{jl}$ of $E_j$ at errors $\le2^{-L_0-l}$ on the original bits. Form
\[
 Z_{j0}=U_j\oplus V_{j0},\qquad Z_{jl}=V_{j,l-1}\oplus V_{jl}\quad(l>0).
\]
At any input the parity of $U_j$ and all these increments equals $V_{jJ}$. Each increment has ternary log rank $O(L_0+l)$ since XOR is a quadratic polynomial there. With $T_l=\sum_j Z_{jl}$ as an integer,
\[
 \mathbb E\sum_{l=0}^J 2^{l/2}T_l=O(2^{-k}B).
\]
Indeed $\sum\delta_j\le2^{-k}B$ and $s2^{-L_0}\le N2^{-2k}\le2^{-k}B$. The new prediction error indicator $I$ has mean $O(N^{-a}+N^{-8})$. These estimates require no independence between gates.

Use the grid of Loop 1 with $2n+1$ retained symbols, $n=\Theta(N)$, fixing the last left symbol to 1 at probability cost five. The last right symbol absorbs the fixed shift. On the resulting grid the target is
\[
 [a'\cdot z+u\cdot v+e=0],\qquad a',z,u,v\in\mathbb F_5^n,\quad e\in\mathbb F_5.
\]
By averaging fix a grid with bounded mean of the nonnegative function
\[
             G=N^{b/2}I+\frac{\sum_{l=0}^J 2^{l/2}T_l}{2^{-k}B}.
\]
Its maximum is polynomial. Divide by a fixed constant to make its mean at most two. All restrictions are separate on the two sides. Choose $d=\lceil 500\cdot2^k B/n\rceil$. Then $1+\sum r_j\le nd/100$, $d=O(2^k)=o(N^{b/2})$, and $d\le n/20$ eventually.

For clarity the precise elementary selection lemma used from 49I §3 is as follows. For a binary matrix of rank $\le nd/100$ and such a weight on this grid, a common $z$ works for at least $5^{n-d}/4$ values of $u$. At each one there are two length-$d$ address lists whose matrix rows have the same sum on **all** columns. The second word of dot products with $z$ is zero. The first has one 1 and all other entries among $0,2,3$. The sum of weights in all slots has expectation $O(d)$ over $v,e$ at that $u,z$. This is the weighted, all-words version of 48I §3. In its proof one first filters lists for bounded conditional cost on *every* projected word using the variance on nonproportional seed pairs. A large equal-sum class remains. Fixing combinations of addresses with atom larger than $5^{-n/2}$ costs at most $d/10$ independent checks by counting. On the kernel of those fixed vectors Fourier inversion gives comparable probabilities for all surviving words on most seeds. The pivot word exists since in the absence of a pivot the subset sums of twice the check columns grow by factor $3/2$ per column, exceeding $5^{d/10}$. The all-words bound cancels the word probability when selecting cheap lists. We use this lemma only for the prefix $b_0\oplus\bigoplus U_j$, with the **same** $G$ for every increment.

As in 49I §3, a linear map $L$ to dimension $r=n-d-12$ misses at most $4\cdot5^{-12}$ of outputs on these good data rows. For a random map and random output the preimage count has variance at most its mean by pairwise independence. Pick a representative $u(w)$ for each present $w$. For $j'\in\mathbb F_5,\lambda\ne0$ use
\[
 v=\lambda L^\top y+\tau,\qquad e=-1-\lambda j'-u(w)\cdot\tau
\]
with common uniform $\tau$. Each nonnegative cost increases by at most five in expectation since $v$ is uniform and the dependent $e$ can be charged by summing over offsets. At fixed coins rank increases by at most five per slot by splitting rows on $e$. Zero missing rows where needed. The expected sum of slot errors across twenty substitutions is $O(d N^{-b/2})=o(1)$.

In each substitution take parity of all pulled-back $Q$ bits and all increments. On correct slots the prefix cancels and this equals target parity. If $w\cdot y=j'$ only the pivot is one. If $\lambda(w\cdot y-j')=2$ all targets are zero. Multiplying the four answers per $j'$ gives $[w\cdot y=j']$ on correct entries. Summing with coefficients $\theta^{j'}$ recovers the character table on those entries.

For each increment level the number of bits is $H=2ds$, with expected hits at most $w_l=\max(1,Cd2^{-k}B2^{-l/2})$ for sufficiently large constant $C$, including the random $\tau$. The sparse parity lemma of 49I §2 for bits of log rank at most $D'$ gives a Boolean prediction of ternary log rank
\[
       O\big(\epsilon^{-1/2}\sqrt{w_l}\,[D'+\log(2+H/w_l)]\big).   \tag{7}
\]
Indeed the signed carry polynomial there has degree $O(\epsilon^{-1/2}\sqrt{w_l})$ as well as the stated log monomial count with $D'=0$. For the degree, start with $81^h$ bins for least $h\ge0$ with $81^h\ge w_l$, sum with independent signs, and recursively send $U$ to $(U+c_{U\bmod3})/3$ with $c=(0,2,-2)$. This preserves parity. The root second-moment norm is $O(\sqrt{w_l}/3^h+3^h)$ by orthogonality of disjoint children conditional on the bits. Interpolate on the resulting interval of length $O(\epsilon^{-1/2}w_l^{1/4})$ using binomial polynomials. Each level multiplies maximum binomial order by at most three, from $B_i(Y)=B_{3i}(U)+B_{3i-2}(U)+B_{3i-1}(U)$ for $i>0$, by Frobenius. A signed bin at order $i$ costs degree at most $i$. Squaring to ensure Boolean output changes bounds by a factor two. Substituting matrices costs at most $D'$ per unit of degree in log rank. Coins need only work on the averaged law, and the rank estimate holds after fixing them and $\tau$.

Here $D'=O(L_0+l)$ and $H/w_l=O(2^{k+l/2}s/B)$, with $B\ge N2^{-k/4}$. Use $\epsilon_l=10^{-6}/(l+1)^2$. Summing (7) gives
\[
 O\big(L_0 B/\sqrt N+\log^3 N\big)
\]
because $\sqrt{d2^{-k}B}=O(B/\sqrt N)$ and the part above the unit floor decays as $2^{-l/4}$. The $Q$ slots add $O(d\log N)=o(\sqrt N)$ by exact parity over three, using the product of signs. The total error is at most $4\cdot5^{-12}+40\cdot10^{-6}+o(1)<1/512$ after averaging. Loop 1 forces (6).

### Gate consequences and a simultaneous obstruction

For one of the 18 use $P$ equal to the original row bit and $Q$ the acceptance bit of row zero at the simulated column. With a polynomial ternary list simulate to sufficiently small inverse-polynomial error. Any constant column forces error on some label, so (1) with $\rho=1/10$ makes its mass $O(N^{-a})$ with a suitable choice of accuracy and $D$. On all switches the answer is XOR. Thus (6) applies. In a total gate lower bound first dismiss sizes above $N\log^2 N$. For two CRT successes, to charge **each** binary list separately require polynomial **total binary and ternary** counts. Then by simultaneous simulation and (1), either family's $00$ has mass $O(N^{-a})$ because it misses positives. Its $11$ forces a false positive on any negative label unless the other family is $00$, giving the same bound. Outside those events both families are singletons and the answer equals $A_1\oplus B_2=A_2\oplus B_1$. Keep the original binary bits for (6). Without the total premise take $A_1=[x=0], B_1=[y_1=0], A_2=F, B_2=1-[x=0,y_1=0]$. This computes $F$ exactly, with a single first binary term and two cheap ternary bits. The second binary success can be expanded by minterms. The total-size dichotomy is unaffected.

### A smaller charge for arbitrary bottom tests

Use row and column residues $i,j$ so the test accepts $j-i\in S$ in $\mathbb Z/6$. It is an XOR of boxes with each row and each column participating at most **twice**. Translates of $S$ just permute the columns.

* Any coset of a subgroup is a label equality, with one participation per side. Sizes zero through two are immediate by singletons. For size five XOR the full array with the missing equality. Size six is constant.
* At size three, an opposite pair and a singleton suffice if an opposite pair occurs. Otherwise one chooses one of each opposite pair. Of the eight choices two are parity classes and six are translates of $\{0,1,2\}$. For this last set, for each even $i$ take rows $\{i,i+1\}$ against columns $\{i+1,i+2\}$ and add the two cells $(i,i),(i+1,i+3)$. Each column occurs once in a square and once in a cell.
* At size four, if the missing residues are opposite, use the other two opposite pairs. If they have the same parity, use the other parity class and the remaining singleton. Otherwise the missing residues are adjacent. Translate to $S=\{0,1,2,3\}$. Use the six squares with rows $\{i,i+2\}$ and columns $\{i+2,i+3\}$. Row $i$ obtains its first two columns from square $i-2$ and its last two from square $i$.

Pull back each side by its partial residue and distribute the products over XOR. A term with $b_j$ arbitrary tests plus any number of equalities now has participation at most $2^{b_j}$ on each side. By Cauchy–Schwarz on the two lists of marginal masses its square-root charge is at most $2^{b_j}$, including all multiplicities. More generally, if the vector of partial residues of those arbitrary tests takes only $r_j'$ distinct values on one side, group by that vector on that side **inside each matched label**. Each group is one rectangle, with participation bounds $1,r_j'$ since matched labels are disjoint. One may take the smaller image size on the two sides.

Apply the box theorem of 49I §§3–4 with the smaller rigidity constant from Loop 1. Its only final comparison is a ternary log-rank upper bound $O((k+1)B_k'/\sqrt n)+o(\sqrt n)$ on the recovered character table at error $<1/512$, where $B_k'$ is the smoothed box mass in 49I (6). Thus the sum over scales still gives $\Omega_a(N\log\log N)$ charge. With the polynomial ternary premise for each exceptional table this yields
\[
        \sum_j\min(2^{b_j},\sqrt{r_j'})=\Omega_a(N\log\log N).
\]
In particular $b_j\le(1-\delta)\log_2\log\log N$ gives $\Omega_a(N(\log\log N)^\delta)$ terms for fixed $0<\delta<1$, improving the previous base three. The same total-size dichotomy applies. This box argument is separate from (6), since an arbitrary XOR of rank-one boxes need not have low ternary rank.

### Stress test of (6)

For each $1\le k\le c_a\log N$ include $\lceil N2^{-k/30}\rceil$ distinct Disjointness terms with $h=\lceil 10k/9\rceil$ pairs, using different subsets of the $m$ positions. There are enough since $h\ge2$ and $h=O(\log N)$. Finitely many small $k$ are already handled by the base $N2^{-k/4}$. The whole list is $O(N)$. For each term in this batch, even dropping the ternary constraint, (4) gives
\[
    2^{-k}r_j+2^k\delta_j\ \ge\
       \min(2^{-k+.95h},\,2^{k-.87h})\ \ge\ 2^{k/30-.87}
\]
for all large enough $k$. Indeed fix the unused row and column bits by averaging to obtain a square of no larger error or rank. This works for every term separately. Thus $B_k=\Omega(N)$ at **every** scale simultaneously, even at optimal individual choices. Arbitrarily large fixed factors can be obtained by multiplying the counts and handling finitely many early scales with nonzero terms. This defeats the numerical inference from (6) to a superlinear unrestricted count. It does not model joint cancellation between gates or exhibit a circuit for $F$.

## Loop 5 · Condition a paired test on a ternary event

On a uniform $n$-dimensional field grid with fixed offset $e_0$, let $P$ be a bit of binary rank $h$. Let $H,Q$ be bits of ternary log rank at most $n^{1/16}$, and $\Delta=\Pr[H=1]$. Put
\[
       f(0)=-1,\qquad f(j)=2/3\quad(j\ne0),\qquad
       u=\lceil\log(1/\Delta)\rceil+6 .
\]
If $\Delta>0$, $u\le(\log n)/1000$ and
\[
           \mathbb E[(-1)^{P+Q} f(W)\mid H=1]\ge 9/20 ,
\]
then
\[
                         h=\Omega(n\log n/u).                     \tag{8}
\]
This is a conditional correlation test with no independence assumption on $H$. One may set $Q=0$ throughout for the application.

### A projected estimate

We record precisely what is needed from 48I §4.4, with the rank estimate from Loop 1. For row data $T$ of subprobability mass at most one, let $b(T)\in\mathbb F_5^n$ have each atom of mass at most $5^{-n/2}$. For a bit $V(T,y)$ of ternary log rank $\le n^{1/8}$ and independent uniform column $y$,
\[
               |\mathbb E V(T,y)\omega^{b(T)\cdot y}|=O(n^{-1/8}) \tag{9}
\]
where $\omega$ is a complex primitive fifth root. The expectation is unnormalized. A signed difference of two such bits satisfies the same estimate.

On a full grid of dimension $\lfloor n/4\rfloor$ use the translation proof in Loop 1 for a mass range $>n^{-1/8}$. Take $\lceil10^7 n^{1/4}\rceil$ trials, tolerance $n^{-1/8}/16$ for the empirical means and variance per trial at most $1/4$. The union bound is $5\cdot256/(4\cdot10^7)<1/512$. Interpolate an arbitrary decoder on all the trial bits at log rank $O(n^{3/8})=o(\sqrt n)$. Thus the range is $O(n^{-1/8})$, which bounds the character correlation.

For general rows choose a linear projection $L$ to that dimension. By expanding collisions, the expected squared Euclidean distance of the projected masses from uniform of equal total mass is at most the original sum of squared atom masses, $\le5^{-n/2}$. Fix $L$ with exponentially small absolute-sum distance by Cauchy–Schwarz. Substitute $y=L^\top y'+\tau$ with independent uniform $\tau$. At fixed $\tau$ replace the projected masses by uniform ones at this cost, sampling one representative $T$ conditionally for each projected row. Give missing rows zero bits. Split the extra phase $\omega^{b(T)\cdot\tau}$ into five row masks and apply the full-grid bound. Averaging proves (9).

### Pay for rare masks once in the main term

Let $p_y=\Pr_x[H(x,y)=1]$ and let $b_y$ be the corresponding conditional signed mean from (8), set to zero for empty columns. Keep the column set $Y_*$ where $p_y\ge\Delta/32$ and $b_y\ge2/5$. Its uniform mass is at least $\Delta/32$. Indeed $\mathbb E p_y(b_y-2/5)\ge\Delta/20$ and each positive difference is at most $3/5$. Discarding low-mass columns loses at most $\Delta/32$ of $p_y$ mass. The column mask costs rank one.

Choose $d=\lfloor\log n/(1000u)\rfloor\ge1$ and $J=\lceil n^{1/32}\rceil$. Draw a list $X$ of $d$ independent uniform rows. Let $\sigma$ be the sum of its $P$ rows over two across all columns. Draw $J$ further lists independently from the original list law conditional on $\sigma$. For column $y$ require $X$ to pass $H$ in every slot. Pair it with the **first** further list passing $H$ throughout. Score zero if either condition fails or $y\notin Y_*$. Otherwise score the product of $(-1)^Q f(W)$ on all $2d$ slots. Call the expectation $\Gamma$. The two products of binary signs would cancel.

For fixed $y,\sigma$, let $p$ be the probability a list passes in this class and $v$ the conditional mean of its product of $(-1)^{P+Q} f(W)$ given passing, or zero when $p=0$. On kept columns the expected score is exactly
\[
                     p(1-(1-p)^J)v^2 .
\]
The first success has the conditional passing law and is independent of $X$ given the class and column. The shortfall from $pv^2$ is at most $1/(J+1)$ since $p(1-p)^J\le 1/(J+1)$. Averaging over the original class probabilities gives $\mathbb E_\sigma p=p_y^d$ and $\mathbb E_\sigma pv=(p_y b_y)^d$ by independence before class selection. Weighted Cauchy–Schwarz gives
\[
 \Gamma\ge (2/5)^{2d}D_* - 1/(J+1),\qquad
 D_*=\mathbb E_y [y\in Y_*]p_y^d
       \ge (\Delta/32)^{d+1}.                                    \tag{10}
\]
This keeps one power $p_y^d$ instead of $p_y^{2d}$. The probability of scoring on a kept column is at most $p_y^d$.

### The trial count affects only small remainders

Suppose $h\le nd/100$. For a fixed trial $j$ the pair $T=(X,X^{(j)})$ *before* checking the column has the ordinary paired law $\pi$. Against $2d$ uniform rows its density is $1/\Pr[\sigma]$ on matching classes and zero otherwise. Its second moment is the number of occupied classes, $\le2^h$. For each $\lambda\in\mathbb F_5^{2d}$ mark it on $T$ if $\lambda^\top T$ has mass $>5^{-n/2}$ at that value under $\pi$. With $k=\lceil d/10\rceil$ the probability of $k$ independent marked combinations is at most
\[
                     5^{2dk}2^{h/2}5^{-nk/4}=5^{-\Omega(nd)} .
\]
Indeed for each fixed independent system the images of uniform rows are independent uniform, with at most $5^{n/2}$ heavy values each. Use Cauchy–Schwarz for the density and a union bound. Outside this bad event at most $5^{k-1}\le5^{d/10}$ frequencies are marked.

The normalized Fourier coefficients of $f$ have magnitude $M=1/3$, with absolute sum $S=5/3$. Expand each pair's product of $f$ values. For unmarked terms include all trial history as row data and restrict the row measure at that frequency to unmarked pairs. Its projected atoms still meet (9), since the marginal before column tests is $\pi$. The column-dependent indicator for trial $j$ is the product of the kept-column mask, the pass bits on $X$ and trial $j$, and the complements of whole-list pass bits at earlier trials. Multiply by the parity sign of the $Q$ slots. Separating the two signs gives two Boolean bits each of ternary log rank $O(Jd(1+n^{1/16}))\le n^{1/8}$ eventually, by row pullbacks and products. Thus (9) applies to the entire selector times sign. The fixed shift contributes only a scalar phase.

For good marked terms count frequencies pointwise **after** selecting the first success. At most one trial contributes and its mass is bounded by $D_*$. For bad pairs use a union bound. Consequently
\[
 \Gamma\le
      5^{d/10}M^{2d}D_*+
      O(J n^{-1/8})S^{2d}+J5^{-\Omega(nd)}S^{2d}.                 \tag{11}
\]
Here $5^{1/10}M^2/(2/5)^2<0.82$. Also $u(d+1)\le 2\log n/1000$, so $(2/5)^{2d}D_*\ge n^{-1/200}$ and $S^{2d}\le n^{1/500}$. The remainders in (10)–(11) are negligible even if $d=1$. This proves (8).

**Failure tests.** With only one candidate the class term would be $p^2v^2$. Dividing the final answer by $\Delta^{2d}$ would also divide the marked bound, where that power is unavailable. Treating the selected pair as independent of $y$ in (9) is invalid. Unrolling the first success as a low-rank predicate is crucial. The $O(Jn^{-1/8})$ term still prevents a power-length list in this proof.

## Loop 6 · Reverse OR beyond the five-singleton test

Suppose the $B_i$ have polynomial ternary ranks, $t$ is polynomial and the error is at most $1/100+o(1)$. Assume some set of at most $M_0$ ternary patterns $B=(B_1,\dots,B_t)$ covers at least $99/100$ of inputs, with $\log(2+M_0)=o(\log N)$. One can always take $M_0=2^t$ if $t=o(\log N)$. Then there is a pattern $b$ in the set and $S\subseteq\operatorname{supp} b$ such that
\[
 \boxed{\displaystyle
 \operatorname{rank}_2\left(\bigoplus_{i\in S}A_i\right)
          =\Omega\left(\frac{N\log N}{\log(2+M_0)}\right).}       \tag{12}
\]
The same argument works if the pattern test has log rank $\le n^{1/16}$ on the selected grid. For a pattern with many coordinates a direct product bound might exceed this. We give the general polynomial-$t$ justification below.

Use Loop 1's grid without a last-symbol restriction. Select a grid by averaging the sum of the error indicator and the event of leaving the specified set. This sum has expectation at most $2/100+o(1)$ on the selected grid. The field label is uniform up to $O(5^{-n})$ since all nonzero rows are balanced. At each fixed $b$ choose $S$ uniformly among subsets of its support. Conditional on an input with that pattern the expected parity sign is $[C=0]$, since one contributing coordinate suffices to balance the parity when $C=1$. Therefore the sum over the chosen patterns of their masses times the expected conditional correlations with $f$ is at least
\[
                    (2/3)(4/5)-2/100-o(1)>1/2 .
\]
This charges missed positives at one and false positives at $2/3$. Patterns with mass below $1/(50M_0)$ contribute at most $1/50$ in total. Some remaining pattern and one fixed subset give conditional correlation at least $0.47$. This uses no marginal estimate on the individual successes.

For $t=o(\log N)$ use $H=[B=b]$ exactly by a product. For general polynomial $t$, make a Boolean superset of this event by testing $l=\lceil\log_3(10^5 M_0)\rceil$ independent random ternary linear combinations of $B-b$ for zero. At every nonzero difference the chance to pass is $3^{-l}$. Fix coins with added mass at most $1/(10^5M_0)$, at most $1/2000$ of the pattern mass. The conditional correlation stays above $9/20$. The ternary log rank is $O(l\log N)$ since each equality has degree two and the ranks of a sum add at worst. Apply (8) with $Q=0$ and use monotonicity under grid restriction. This proves (12) without a promise on binary ranks.

If the selected patterns all have weight at most $b_*$, divide (12) by $b_*$ for the maximum individual rank (an empty pattern cannot supply a high-rank parity). With $M_0=2^t$ and $b_*=t$ this gives the claimed growing-branch bound. With singleton ternary witnesses one can take $M_0=t$ and $b_*=1$ for $t=N^{o(1)}$. At five perfectly matched singletons on positives and distinct ones on negatives, conditioning on the ternary singleton permits testing the **same** binary coordinate. It has conditional correlation $11/15$ with the sign convention of (8) for balanced label masses within each pattern. The unconditional single-index ratio obstruction in 49I §6 is compatible with this.

For actual circuits of polynomial size make a common simulation of all terms to total error $N^{-2}$. Pattern mass outside a specified family increases by at most that much, absorbed into $o(1)$ above. Every binary parity in (12) has rank at most one plus the sum of the ranks of the distinct simulated binary terms, since each binary success is affine. **There is no extra factor $t$ in this shared sum.** If every binary term already has bounded binary rank, keep it exact and (12) counts binary terms up to a constant, allowing completely arbitrary ternary terms. With unrestricted bottom terms (12) is a rank bound after simulation. The same rank conclusions hold for the three-block product target on any fixed pair of singleton cuts by leaving both indicated blocks live (or another if they coincide), fixing the third block of weight at least $m/3$ and inactive bits by averaging the two losses together. This preserves the hypotheses up to $o(1)$ by concentration. For CP rank, a CP product becomes a rectangle on the surviving blocks.

**Attack the scope.** A ternary pattern can be uniformly distributed on $2^t$ values by taking distinct fair row bits, each of rank one. This illustrates a genuine cost of locating one pattern, without claiming the resulting circuit is accurate. More specifically the equal-marginal relaxation allows both sides to have uniform supports of weight $t/2$ for even $t$. Choose the same supports on positives and complementary ones on negatives. This is perfect with $\binom t{t/2}$ equally likely ternary patterns. Single-pattern mass need not stay polynomially large in that relaxation at $t=\Theta(\sqrt N)$. Also a legal equality on $K$ uniform labels has binary rank $K$ at one gate. Hence neither the pattern count nor the conversion of rank to gates can simply be omitted. The fourth-root upper bound of 49I §5 remains consistent with all these conclusions.

## Reproduction and checks

Run from the checkout root.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -W error -B rhofloor/sketches/blueprints/seam_50i_unconditional_all64_and_depth4_ac0_6_killshot/probe_seam50i.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -O -W error -B rhofloor/sketches/blueprints/seam_50i_unconditional_all64_and_depth4_ac0_6_killshot/probe_seam50i.py)
~~~

Both runs exited zero on Core 4. Both stderr streams were empty. Byte comparison of stdout including the final newline gave identical **441 bytes**, SHA-256 `79ffd46492885e13006b378157406df748eff3789dcef3f3d391c0131ae83881`. The probe source SHA-256 is `5a26724f84f09719b99dca3f38eb32148aa633186ef4573666b884fcf7b1441d`.

* Direct span counts check elimination on 4,267 small matrices over four primes. The probe enumerates 5,796 nested table and marginal cases at denominator five and 125 translated grid decoders. The odd denominator rounds the minimum nested error up to $3/25$.
* All 729 signed projective-line weights are checked by direct noisy summation and a separate Fourier pairing on two five-symbol slots. Only the constant case is tight.
* The three-bit prefix test enumerates 65,025 nonempty rectangle pairs of sides and all 64 single-entry edits. The product split uses 756 cases with 1,728 removed middle indices in total. Nontrivial auxiliary scalars are tested over five and seven. Over two the sparse product accounting is tested separately with a unit diagonal. These finite tests do not certify spectral saturation.
* All 64 bottom tests and 4,096 ordered pairs are checked under correlated partial-residue maps. The two-test expansions have 41,616 hits before cancellation. Over all 65,536 Boolean prefixes on four labels the minimum costs in sixteenths with ternary rank at most $2^k$ are $16,16,8$ at $k=1,2,3$. The four-slot calculation tests 3,125 decisions, and omitting increments changes 440 of the 625 decoded words. Signed carry checks cover integers from $-150$ through 150 and orders 1 through 9.
* The two-proposal experiment has 947 first successes, 416 later successes and 3,592 inactive triples with columns counted. These enumeration counts are weighted by class sizes for the expectation. Direct enumeration, the squared conditional formula and a five-cycle Fourier expansion give $70444/1488375$. One proposal gives $6646/212625$ and unlimited resampling gives $10808/151875$. A separate example forces four nonzero marked frequencies.
* Conditional parity is tested on 87,380 support pairs through eight branches, including 77,540 intersecting pairs. At five singletons the old ratio is $5/2$ and the conditional score is $11/15$. Two ternary hashes pass all 729 choices on the zero difference and 81 on every nonzero difference of length three. The two-branch counterexample is checked on 4,096 inputs.

The probe uses integer arithmetic, rational probabilities and prime-field operations. Its checks raise explicit exceptions. In a separate in-memory mutation run in each mode, all 19 changes triggered errors. They altered elimination, the interval and shift calculations, noise, a prefix block, the product permutation and pruning, a carry, an increment, the decoder offset, two residue expansions, earlier-trial exclusion, the class weight, the projected phase, the heavy threshold, parity, hashing and the two-branch example. These checks cover finite inferences. They cannot establish the asymptotic theorems by enumeration.
