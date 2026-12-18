# Seam 39H · A direct sum for matchings on one formula tree

Stage 1 only, base `ada3e3921c45`. [Exact finite checks](probe_seam39h.py). Logs are binary. The statements below are proofs for review. No priority or formal verification claim.

**The cubic barrier remains open.** There is a sharp shared-tree separation. For a polynomial-time constructible list of $d=\Theta(\log n/\log\log n)$ perfect matchings on the **same** two $n$-bit banks, set
\[
 F(a,x,y)=\bigvee_{i=1}^n(x_i\wedge y_{\pi_a(i)}).
\]
Each valid address has a read-once slice of minimum size $2n$. A common tree needs $\Theta(nd)$ leaves, even counting **only data occurrences**, even allowing arbitrary binary gates and free address processing. This is the full sum of the separate sizes up to constants, and the bound holds for every sublist. It persists at any fixed positive advantage over guessing on an explicit distribution. A random list works up through $d=\lfloor(\log n)/6\rfloor$. For all cyclic shifts the argument gives at least $n(\log n-3\log\log n-O(1))$ data occurrences, without a matching upper claim there.

For De Morgan trees the same method charges heterogeneous predicates on the common cut, extending the numerical conclusion of 38H §8. For the explicit list, even a total squared cost $n^{4/5}$ of exceptional predicates across the induced partitions leaves the $\Omega(nd)$ lower bound on ordinary data occurrences under the accuracy conditions in §3. Replacing **all** input bits by parities of $t$ bits gives a sharp ordinary formula bound $\Theta(t^2nd)$, also at constant advantage. With $N=t(2n+\lceil\log d\rceil)$ the ratio to $N^3$ is $\Theta(d/(tn^2))$. Neither an address multiplier nor a second copy of the parity multiplier is implicit here.

The six attacks below progress from the failure of separate charges to an internal cut, approximation, distributional errors, sharp instances and composition. The main invariant is (5). Its left side counts matched pairs whose **entire sets of original occurrences** can be separated by coloring pieces of one tree. The right side pays for the values sent between those pieces.

## 1. Separate charges lose even on read-once slices

A formula is a binary tree with occurrences distinguished even for identical predicates. De Morgan means AND and OR, with signs at the leaves. Constants may be folded. Count an occurrence separately every time a subtree is copied. Address values $a$ index restrictions, with an arbitrary probability law $\lambda$. Duplicate addresses may split a weight.

For a fixed original occurrence set $I$, propagate constants and delete redundant unary paths on each slice. This gives a partial injection back into $I$. The separate lower bounds with squared costs $c_{ia}$, zero on deletion, yield only
\[
 \Omega\left(\sum_a\lambda_a D_a^2\right)
 \le \sum_{i\in I}\sum_a\lambda_a c_{ia}
 \le |I|\max_i\sum_a\lambda_a c_{ia}.
\]
Arbitrary independent minimizers need not supply this map. In particular [semantic one-step shrinkage](../../../RhoFloor/AndreevShrinkageFloor.lean#L382) has a potential defined by a minimum representative with constants and literals charged zero. Its one-step upper factor in expectation is $1-3/(2|S|)$ for a nonempty support allowance $S$. It supplies no common occurrence injection.

For the matching family the vector of one occurrence for every data bit and zero address occurrences is feasible **simultaneously** for every necessary condition on data multiplicities alone valid for the separate slices. This includes testing further restrictions of each solution. All slices have a read-once solution with exactly that vector. Even the separate exact optima give no numerical support for more than $2n$ common data occurrences. Every bit is essential by isolating its edge. This is stronger as a control than averaging identical restrictions. The shared lower bound must use something lost by forgetting the locations of the leaves.

There is a second ceiling. With disjoint sign gadgets on $N$ bits each $\tau=\log(\sqrt{uv}/\|G\|)$ is at most $\tfrac12\log\min(u,v)$ by Frobenius norm and rank. Weighted approximate degree is at most the total weight, $O(N)$. Also in the 38H §7.2 table count on $k$ live bits, the particular counting certificate requires $s\log(32k)\le\min(N,2^k)$ for $s$-leaf hardness. For $s\ge k$ a heaviest atom has mass at least $2^{-k}$. Its indicator is a $k$-literal conjunction. Either the associated sign or a constant, after a possible sign flip, has advantage at least $2^{-k-1}$, by writing the indicator as half the sum of two signs. Thus the hardness exponent $r$ is at most $k+1$. The guarantee from $\min(s^2,sr)$ and a multiplier $O((N/k)^2)$ is at most $O(N^3/(\log N\log\log N))$, splitting at $k=(\log N)/2$ and using $O(N^2)$ if $s<k$. This limits that inference only. The tests below use different data.

## 2. Cut once, then separate whole occurrences

**Attack.** A pair whose names meet only high in the tree might seem to require its own expensive path. A single wire can carry a joint function of many pairs. Repeated names can also occur on both shores of a proposed partition.

**Repair.** Give every ordinary occurrence $i$ a fixed set $U_i$ of data positions it may query, in addition to arbitrary address dependence. Charge
$M=\sum_i |U_i|$. An address-only leaf has empty support and is free in the data cost. Write $L_{\rm data}$ for the minimum $M$ in the stated model and $L$ for ordinary literal size including the address. A data literal costs one. In applications with local predicates the same set must cover all addresses. A second class of exceptional occurrences can see everything and will be charged separately. Choose an integer $b\ge1$ with $|U_i|\le b$ for ordinary occurrences.

Partition the original tree bottom up. Each uncut component passes its total ordinary cost to its parent. At cost at least $b$ close the component, leave a hole in its parent and pass zero cost. Close the remaining root component if necessary, even at cost zero. Exceptions have zero partitioning cost. The $K$ connected pieces satisfy
\[
 K\le1+M/b,\qquad |S_P|\le 2b,\qquad
 S_P=\bigcup_{i\text{ ordinary in }P}U_i,\qquad
 \sum_P |S_P|=\sum_v h_v\le M,                                      \tag{1}
\]
where $h_v$ counts pieces containing position $v$. Indeed at an internal vertex both unclosed children cost less than $b$ each. Every nonroot piece paid at least $b$. Holes form a tree with $K-1$ edges. This construction handles combs and pieces with arbitrarily many holes. No names are moved.

Each address $a$ has a matching $E_a$ of data pairs, oriented from the first bank to the second. It may be partial. Allow discounts $0\le w_{ae}\le1$. For every set $S$ of at most $2b$ data positions assume
\[
 \sum_a\lambda_a\sum_{e\in E_a:\ e\subseteq S}w_{ae}\le \rho |S|.      \tag{2}
\]
Call $(a,e)$ near if one $S_P$ contains both endpoints, far otherwise. The total weighted near mass is at most $\rho M$ by (1), even with multiplicities. Color each **piece** red or blue independently and fairly, once for all the addresses. Keep $e=(u,v)$ if all pieces of $u$ are red and all of $v$ blue. The probability is zero for near pairs and $2^{-h_u-h_v}$ for far pairs. Empty sets impose no condition. Let $J_a$ denote the kept edges. Freeze unused positions. Ordinary leaves in a red piece then see only the left input and public constants, those in a blue piece only the right. An actual address is fixed before evaluating any piece. It is the partition and color law that are independent of this choice.

More generally take scores $0\le z_{ae}\le1$ independent of the colors. Put
\[
 m=\sum_a\lambda_a\sum_e w_{ae}z_{ae},\qquad
 A=(m-\rho M)_+,\qquad \Phi(M,A)=A\,2^{-M/A},\quad \Phi(M,0)=0.
\]
Then
\[
 \mathbb E_{\rm colors}\sum_a\lambda_a\sum_{e\in J_a} w_{ae}z_{ae}
 =\sum_{a,e\ \mathrm{far}}\lambda_a w_{ae} z_{ae}2^{-h_u-h_v}
 \ \ge\ \Phi(M,A).                                                 \tag{3}
\]
Indeed the far score mass $W$ is at least $A$. Its weighted sum of $h_u+h_v$ is at most $M$ since every address gives a matching. Apply Jensen to $2^{-x}$ and use that $W2^{-M/W}$ increases with $W$. This is a fractional cover of incidences with the actual survival probabilities. No claim of independence between different pairs is needed.

For an exact ordinary tree on $F$, fix the unused bits to zero. Sending each piece output in postorder computes set intersection on $|J_a|$ pairs in $K$ bits, even for arbitrary binary gates. A deterministic transcript is a rectangle with constant answer since the root bit is included. The $2^{|J_a|}$ disjoint pairs $(s,\bar s)$ must have different transcripts, since for two distinct strings at least one cross intersects. Thus $|J_a|\le K$. With $z=1$ this proves
\[
                         \Phi(M,A)\le 1+M/b.                         \tag{4}
\]
The cut is essential. If one first builds a new tree for each address, every pair can just be a bottom AND. If the color is assigned independently to *occurrences* of a repeated variable, a retained variable can still transmit between the two sides.

## 3. Mixed leaves and the weighted composition theorem

**Attack.** An exceptional predicate can cross the partition, so its piece need not be a local message. Using the worst leaf cost at every piece would lose the result even for one expensive leaf. Independent errors at many occurrences also cannot just be inserted into the exact polynomial for the tree. For example $1-(255/256)^{256}>1/2$ on 256 perturbed zeros of OR.

### 3.1 A shared-cut version of 38H §8

For a real matrix $H$ let $\gamma_2(H)$ be the infimum over factorizations $H_{xy}=\langle u_x,v_y\rangle$ of $\max_x\|u_x\|\max_y\|v_y\|$. Use $\|\cdot\|$ for spectral norm. A local Boolean predicate has $\gamma_2\le1$. A deterministic $c$-bit protocol has $\gamma_2\le2^c$ for its accepting matrix when transcript leaves specify the answer. Indeed rectangle indicators have norm at most one, direct sums of rescaled factorizations give subadditivity and tensors give submultiplicativity for entrywise products. Averaging fixed tapes preserves the upper bound, also by a limit in finite dimension.

**Theorem 1.** Use any common partition of a De Morgan tree into $K$ connected pieces. On an experiment $\omega$ fix an address and specialize the data, possibly by separate local substitutions on each shore. All ordinary leaves of a piece must now be one-sided on its designated shore. There may be $q$ exceptional occurrences. For each such Boolean predicate $g_i$ on this experiment assume the pointwise bounds
\[
 0\le H_i\le1,\qquad |H_i-g_i|\le2^{-8r_i},\qquad
 \gamma_2(H_i)\le2^{B r_i},\qquad B,r_i\in\mathbb Z_{\ge1}.
\]
Parameters may vary with the experiment. Charge
$R_\omega=B^2(5K+4q+\sum_i r_i^2)$.
Suppose the output sign is $f(G_1,\ldots,G_k)$ on a Cartesian product of disjoint blocks, each $G_j$ a sign matrix of size $u_j$ by $v_j$ with zero row and column sums. Let $\tau_j=\log(\sqrt{u_jv_j}/\|G_j\|)$ and $D_\omega$ be the least weighted degree of a pointwise $1/3$-approximant to $f$ on signs. A monomial costs the sum of its distinct variable weights. Then
\[
                     D_\omega^2\le C R_\omega.
\]
In particular for the matching function with the law of §2, zero unused bits, $z=1$ and the induced two-party problems (before or after the local substitutions below),
\[
 \boxed{\quad \Phi(M,A)\le C'\,\mathbb E_{a,\mathrm{colors}} R_\omega .\quad}  \tag{5}
\]
Here $C,C'$ are absolute. It suffices to certify the exceptional costs on the tests actually used. A predicate becoming constant can be folded. One can even mark additional exceptional occurrences after seeing the cut if the other leaves meet the locality condition and all marked costs are included. The support and near-pair accounting in (1)–(3) must still be valid.

**Proof of the cut step.** In a piece with $p$ ports, count its holes and its exceptional leaves as ports. With none, replace the whole piece by one local leaf. Otherwise retain the binary branch nodes of the tree spanning the ports and root. Along each of at most $2p-1$ chains the actual context $C_x(u)$ is monotone in the value $u$ passed up from below, for each local input $x$. It equals
$C_x(0)\vee (u\wedge C_x(1))$.
Thus each chain takes at most two new local leaves, however much local work it contains. The child is used **once**. Summing $p$ gives $K-1+q$. After plugging holes we have at most $5K+4q$ local leaves and one occurrence of each exceptional predicate, with its original index. This also explains why adding piece costs over nested scales without a fresh argument is invalid. Take $r=1$ for the local leaves. For $K=1$ with every leaf marked this recovers the heterogeneous inequality up to an absolute factor. For a large piece with one mixed leaf it can save arbitrarily many ordinary leaves.

### 3.2 Proof of the weighted estimate

Here are details to specify precisely which approximation result is used. Invoke [Wang, TR26-127, Theorem 1.1](https://eccc.weizmann.ac.il/report/2026/127/download/#page=5) on formal inputs. Majority amplification after rescaling gives a sign approximant with error at most $1/8$, still of degree $O(\sqrt L)$ and coefficient weight $2^{O(\sqrt L)}$ for an $L$-leaf tree. To see this first rescale a $[{-}1/3,4/3]$ approximant by $p\mapsto(3p+1)/5$ to get probabilities at most $2/5$ or at least $3/5$. For 1001 trials the wrong tail is at most $25/1001$ by variance. Constant-degree composition preserves the stated scales.

Following 38H §8, give each compressed leaf of weight $r_i$ a private parity of that many fresh bits, costing at most $4r_i^2$ leaves by balanced XOR expansion with zero padding. Write $E=(\sum r_i^2)^{1/2}$ over all compressed leaves. There is an integer $T\ge2$ of order $O(E)$ giving degree at most $T$ and coefficient weight at most $2^T$ after the preceding approximation and multilinearization. For a constant tree the claim is immediate. Average conditional on the prescribed parity bits $z_i$. Within a block a proper submonomial of size $u$ contributes $2^{-u}$ and the full one contributes $2^{1-r_i}[z_i=r_i\bmod 2]$, of affine weight at most one. Hence the formal sign polynomial $Q$ on the compressed tree has error at most $1/8$, coefficient weight at most $2^T$ and $\sum_{i\in S}r_i\le T$ on every support $S$.

Let $M_j(x)$ be the probability of majority one in $2j+1$ independent trials of bias $x$, $\Delta_0=M_0$, $\Delta_j=M_j-M_{j-1}$ thereafter. At a number in $[0,1]$ within $\delta=2^{-8r_i}$ of $z_i$, these sum to $z_i$ and $|\Delta_j|\le 2^{-6r_i j}$. For $j>0$ sum the two wrong tails $2^{2j-1}\delta^j+2^{2j+1}\delta^{j+1}\le(4\delta)^j$. Degree and coefficient weight are at most $2j+1$ and $6^{2j+1}$ by binomial expansion.

In each monomial substitute these series at the $H_i$, retaining only $\sum_{i\in S}r_i j_i\le T$. The absolute tail per monomial is at most
$2^{-5T}\prod_{i\in S}(1-2^{-r_i})^{-1}\le2^{-4T}$.
After the outer weight the error is at most $2^{-3T}\le1/64$. There are at most $2^{2T}$ index tuples per monomial by stars and bars. Each retained product has weighted degree counting repetitions at most $3T$ and coefficient weight at most $6^{3T}$. Thus a matrix $H$ of sign error at most $1/8+1/64<3/16$ satisfies
\[
 \gamma_2(H)\le 2^T 2^{2T}6^{3T}2^{3BT}\le 2^{14BT}.
\]

For $D_\omega>0$, finite-dimensional separation from the subspace of characters of cost strictly less than $D_\omega$ plus the closed $1/3$ sup-norm ball gives a dual function $\psi$ with uniform $\mathbb E|\psi|=1$, $\mathbb E\psi f>1/3$, vanishing Fourier coefficients on that subspace. The set is closed since the ball is compact. The lifted matrix $Z=\psi(G_1,\ldots,G_k)$ has the same averages with the lifted target by balance and independence. Its character tensors use $G_j$ on the support and the all-ones matrix elsewhere. Any two distinct tensors have mutually orthogonal row spaces and mutually orthogonal column spaces by both balance conditions. Thus their weighted sum has norm at most the largest term norm, and each coefficient has magnitude at most one. Writing $u=\prod u_j$, $v=\prod v_j$ gives $\|Z\|/\sqrt{uv}\le2^{-D_\omega}$. Factoring $H$ and bounding the trace inner product by spectral norm times the two feature Frobenius norms yields
\[
 1/3-3/16 < \mathbb E ZH \le 2^{-D_\omega}\gamma_2(H).
\]
This gives $D_\omega\le14BT+3$, as needed. Zero degree is automatic.

### 3.3 Realizing the matching test

Let $\ell=|J_a|$. In groups of four retained edges realize the bit
$g((x,s),(y,t))=xy\oplus s\oplus t$
by setting the left endpoints to the four indicators of $(x,s)$ and the right endpoints to the four truth-table entries $g((x',s'),(y,t))$ indexed by the respective left patterns. All substitutions are local. Unused edges are zero. The matrix $(-1)^g$ is the tensor of the two by two Hadamard sign matrix and the sign matrix of $s\oplus t$, balanced on both sides, with normalized norm $1/\sqrt2$. Thus $D_\omega$ is half the ordinary $1/3$-approximate degree of sign OR on $k=\lfloor\ell/4\rfloor$ bits.

For completeness, symmetrize an approximant of degree $l$ by Hamming weight. Each size-$j$ Boolean monomial averages to $\binom{x}{j}/\binom{k}{j}$, so there is a univariate polynomial $P$ of degree at most $l$ with integer-grid maximum at most $4/3$ and $|P(1)-P(0)|\ge4/3$ for $k\ge1$. On $[0,k]$ its continuous maximum absolute value $H_*$ obeys $\|P'\|_\infty\le4l^2 H_*/k$. Indeed at each point use it as endpoint of the longer subinterval. On $[-1,1]$ the endpoint bound $l^2$ follows by interpolating at $\cos(j\pi/l)$, $0\le j\le l$. The Lagrange basis derivatives at 1 have signs $(-1)^j$ by their product formulas, so the sum of their absolute values is the derivative at 1 of the interpolant with values $(-1)^j$, namely $T_l(\cos\theta)=\cos(l\theta)$, equal to $l^2$. Reflect for the other endpoint and rescale. If $l^2<k/4$, rounding a maximizer to an integer gives $H_*\le4/3+2l^2 H_*/k$, hence $H_*\le8/3$. The change from 0 to 1 forces $l^2\ge k/8$. The other case already suffices. Consequently $\ell\le128D_\omega^2+3$. Since $R_\omega\ge1$, averaging and (3) prove (5).

Exact protocols of cost $c_i$ take $r_i=\max(1,\lceil c_i/B\rceil)$. Public-coin protocols with worst-case error at most $1/3$ and a **common** cost $c$ can take $r_i=1$, $B=4097(c+1)$ by majority with 4097 trials, since the wrong probability is at most $9/4097<1/256$. More expensive approximate predicates must meet the stated accuracies. The tree uses the true Boolean outputs. In particular there is no union bound over noisy leaves here. The proof works for exceptional leaves depending jointly on both banks and the address. A free programmable leaf that can choose a different data coordinate after every restriction would invalidate (1) unless all possible coordinates are included or the leaf is marked.

## 4. Constant advantage under one law

**Attack.** If a test first discards almost every edge, a formula with constant error might fail on all the retained edges. A separate distribution tailored to each cut gives no average-case theorem.

**Theorem 2.** For each perfect matching let the background on each pair independently choose a fair owner (left or right), place a fair bit there and zero on the other side. Draw the address with law $\lambda$, and choose one edge uniformly. Overwrite it with $11$ for answer one or $01$ for answer zero, with equal prior probabilities. This distribution depends only on the family. For a deterministic formula $T$ with arbitrary binary gates define
\[
 \Delta_{ae}=\Pr[T=1\mid a,e,11]-\Pr[T=1\mid a,e,01],\qquad
 z_{ae}=\Delta_{ae}^2 .
\]
With the $m,A$ of §2,
\[
                 \Phi(M,A)\ \le\ 40\,\mathbb E(K+C_\omega),           \tag{6}
\]
where $C_\omega=0$ without exceptions. More generally allow exact deterministic protocols for exceptions with total worst-case bit budget $C_\omega$ on the retained variables with the rest fixed to a random background. Count any communication needed to make the result public. The expectation includes those fixed background bits. For agreement at least $1/2+\epsilon$, $\sum_a\lambda_a\sum_e z_{ae}\ge4\epsilon^2 n$ by Cauchy–Schwarz. A randomized tree with bounded cost per tape and such agreement has a deterministic tape with at least this agreement.

**Proof.** Fix colors and address. Freeze every unretained pair to independent background values, temporarily fixing those values. The pieces give a deterministic two-party protocol on $J_a$ with at most $K+C_\omega$ bits. Evaluate exceptional leaves and then send the piece outputs in postorder. All nonexceptional computation of a piece is local given the hole outputs. Transcripts include the answer, form a prefix code and induce rectangles.

Fix $e\in J_a$ and the owners on all other retained pairs. Write $P_{ij}$ for the transcript law on replacing $e$ by $ij$, averaging over the fair bits of the remaining retained pairs. Every transcript probability factors as a function of $i$ times a function of $j$ because those background bits are independent between shores. For Hellinger distance $h^2(P,Q)=1-\sum_t\sqrt{P_t Q_t}$ this gives
$h(P_{11},P_{00})=h(P_{10},P_{01})$.
Put $h_x=h(P_{10},P_{00})$, $h_y=h(P_{01},P_{00})$. The squared difference of the two answer probabilities for $11$ and $01$ is bounded by
\[
 \mathrm{TV}(P_{11},P_{01})^2\le2 h(P_{11},P_{01})^2
 \le 2(h_x+2h_y)^2\le10(h_x^2+h_y^2).
\]
The first inequality uses Cauchy–Schwarz on square roots. The second uses the preceding product identity and the triangle inequality for normalized Euclidean distance of square roots.

Under the untouched background let $U$ be the fair bits, $D$ their owners and $\Pi$ the transcript. For a fair bit with conditional laws $P,Q$ its mutual information with the transcript is $I=(D_2(P\|R)+D_2(Q\|R))/2$ where $R=(P+Q)/2$, $D_2$ denoting relative entropy in bits. By $-\ln x\ge1-x$, $2h^2(P,R)\le(\ln 2)D_2(P\|R)$, and likewise for $Q$. The triangle inequality gives $h^2(P,Q)\le2(\ln 2) I\le2I$. Apply this to $h_x$ when the owner at $e$ is left and $h_y$ when it is right. Averaging over all other owners yields
\[
 \sum_{e\in J_a}\mathbb E(h_x^2+h_y^2)
 \le 4\sum_{e\in J_a} I(U_e;\Pi\mid D)
 \le 4H(\Pi\mid D)\le 4(K+C_\omega).
\]
For the middle step the free bits are conditionally independent, so the sum is at most their joint information by the chain rule. Average the squared comparison over owners and frozen backgrounds. Jensen bounds the square of the original difference $\Delta_{ae}$ by that average, since the resulting law off $e$ is exactly the original background for every retained edge. Thus $\sum_{e\in J_a} z_{ae}$ is bounded by the expected right side of (6) at this cut. Apply (3). This proof neither samples a rare good background nor chooses a fresh test law after seeing a formula.

In (6), an alternative with approximate protocols requires a uniform total error budget. If each of the two experiments changes answer probability by at most $\eta$ in simulation, use $z_{ae}=(|\Delta_{ae}|-2\eta)_+^2$ instead. For public coins include the fixed tape among the averaged quantities before Jensen. A sum of worst-case errors at most $\eta$ over all simulated occurrences suffices by the union bound. The resulting undiscounted total score is at least $4(\epsilon-\eta)_+^2 n$. This is distinct from the constant-per-leaf approximation for exact targets in (5).

## 5. Forcing the full price of a list

**Attack.** Having $d$ different permutations alone need not force any asymptotic overhead. For example vary a permutation only on the first $d$ coordinates and keep the rest identical. One common formula has size $O(n+d^2+d\log d)$ by computing the common tail once. For $d\le\sqrt n$ this is linear. Instead control the number of tested edges *inside every possible piece*.

### 5.1 Explicit polynomial-time perfect matchings

**Theorem 3.** Take $d\ge2$ and $(2d)^{4d+4}\le n$. There are $d$ deterministically polynomial-time constructible perfect matchings with
\[
  L_{\rm data}(F)=\Theta(nd),\qquad L(F)=\Theta(nd).
\]
The first conclusion allows arbitrary binary gates, free address processing, and ordinary leaves reading up to $2^d$ data positions when billed by their fixed support sizes. Both conclusions hold also at any fixed agreement $1/2+\epsilon$ under Theorem 2 with uniform address. For exact De Morgan trees the same lower bound on ordinary cost holds with exceptional leaves if
\[
 \mathbb E B^2=O(1),\qquad
 \mathbb E\big[B^2\sum_{\rm exceptional} r_i^2\big]\le n^{4/5}           \tag{7}
\]
in Theorem 1. For the distributional result one may instead allow $\mathbb E C_\omega\le n^{4/5}$ in (6). The $\Theta$ statements are for the minimum costs, so extra leaves are optional.

**Construction.** Maintain a simple graph of the main edges only. For each new color start with all vertices available and greedily add disjoint bipartite edges between available vertices at current graph distance greater than $2d+2$, using lexicographic ties and allowing infinite distance. Remove the endpoints from availability. At all times maximum degree is at most $d$. A ball of radius $2d+2$ has at most $(2d)^{2d+2}\le\sqrt n$ vertices by summing the elementary walk bound. Thus at most $\sqrt n$ pairs per color are missing at termination. Complete to a perfect matching in order, keeping these padding edges **out** of the graph for subsequent colors. All operations use polynomially many graph searches. Give each main edge weight one, padding weight zero. The main edges have girth greater than $2d+3$, since the last edge of a shorter cycle would have been forbidden.

Put $b=2^d$. A subgraph on at most $2b$ vertices has at most twice as many edges as vertices. Otherwise repeatedly deleting vertices of degree at most two leaves a nonempty graph of minimum degree three. A breadth-first tree out to radius $d$ has at least $1+3(2^d-1)>2b$ vertices, because collisions would create a cycle of length at most $2d+1$. Hence (2) holds with $\rho=2/d$. There is no need to recognize the padding in the function. Its only use in the lower bound is a loss of at most $\sqrt n$ in $m$.

**Prices.** To cover both this list and §5.2, allow $\rho\le3/d$. At fixed advantage $\epsilon$ we have $m\ge4\epsilon^2 n-\sqrt n$. If $M\le(\epsilon^2/4)nd$, then for sufficiently large $n$, $A\ge2\epsilon^2 n$ and $M/A\le d/8$. Therefore
\[
 \Phi(M,A)\ge 2\epsilon^2 n\,2^{-d/8},\qquad
 K\le1+(\epsilon^2/4)nd\,2^{-d}.
\]
As $d\to\infty$ the first estimate dominates $O(K+n^{4/5})$, since $d\le\log n$ and $d2^{-7d/8}\to0$. This contradicts (6), or (5) with $\epsilon=1/2$ for exact computation, using $q\le\sum_i r_i^2$. For bounded $d$, (5) or (6) with the same $b$ precludes $M=o(n)$, since $A=\Omega_\epsilon(n)$ then forces $\Phi=\Omega_\epsilon(n)$. Equivalently a uniform $\Omega_\epsilon(nd)$ failure along a sequence has a bounded or a diverging $d$ subsequence, both impossible. For example (7) allows $\lfloor n^{1/4}\rfloor$ additional deterministic predicates of cost $\lceil n^{1/4}\rceil$ as well as $\lfloor n^{3/4}\rfloor$ constant-cost bounded-error predicates for sufficiently large $n$, with constant $B$. The constants need not be small.

Use $h=\lceil\log d\rceil$ address bits. On invalid codes define zero. The OR of the $d$ branches guarded by address equality costs exactly $2nd+dh$ literal occurrences, including all guard bits. The data cost is $2nd$. This also gives a polynomial-time total function, for example by taking the largest admissible $d$ for each $n$ and treating small lengths by a single matching. Taking logs of the condition gives $d=\Theta(\log n/\log\log n)$ at the maximum. For a family indexed by every input length, take the largest fitting $n$ and ignore leftover bits. The lower bound allows the particular list to be hardwired for free. The ordinary depth lower bound is $\log(nd)-O(1)$ by the binary leaf bound.

**Sublists and nonuniform addresses.** Fix the same explicit list. Give its addresses any law with largest atom $1/r$, $1\le r\le d$. In (2) each main incidence weighs at most $1/r$, so $\rho=2/r$ works, with the original $b=2^d$. The loss in $m$ is still at most $\sqrt n$. Repeat the price proof with $M\le(\epsilon^2/4)nr$. Now $M/A\le r/8$ and $K\le1+(\epsilon^2/4)nr\,2^{-d}\le1+(\epsilon^2/4)nr\,2^{-r}$. The result is $\Omega_\epsilon(nr)$, including (7) for exact targets and the communication allowance for approximate ones. In particular for every nonempty sublist of $r$ rows take its uniform law. On the promise of those rows the bound is tight, since just their branches cost $2nr+rh$. The same holds if the other rows are defined to give zero. This also allows arbitrary invalid outputs in the promise version. The partitions may be different for different candidate trees, but the one list works for all sublists. For an arbitrary nonuniform law there is no matching upper claim in terms of $1/\max_a\lambda_a$ alone.

### 5.2 A random list and all cyclic shifts

For $d\le\lfloor(\log n)/6\rfloor$ take $d$ independent uniform permutations, with all weights one. For a fixed $s$-set of vertices there are at most $ds$ color and left-endpoint slots. The probability that a specified $3s$ of them all land inside is at most $(s/n)^{3s}$ by sampling without replacement within each color. Counting multiplicities, the probability of *any* failure up to $2b=2^{d+1}$ is bounded by
\[
 \sum_{1\le s\le2b}\binom{2n}s\binom{ds}{3s}(s/n)^{3s}
 \le\sum_{1\le s\le2b}\big(C d^3 (s/n)^2\big)^s=o(1).
\]
Use $\binom uv\le(\mathrm e u/v)^v$ when $v\le u$ and zero otherwise. Thus $\rho=3/d$ works with high probability, giving the full price by the same calculation. This is a nonuniform list statement. No deterministic construction at this larger $d$ is assumed.

On all cyclic shifts $\pi_a(i)=i+a\bmod n$, take uniform addresses and all weights one. Every bank pair occurs once, so a set of size $s\le2b$ contributes at most $s^2/(4n)\le sb/(2n)$ to (2). Write $l=\log n$, take $b=\lfloor n/l^2\rfloor$, assume $M\le nl$ and use exact computation without exceptions. Then $K=O(l^3)$ and $A\ge n(1-1/(2l))$. By (4),
\[
 M\ge A\log(A/K)\ge n(\log n-3\log\log n-O(1)).
\]
If $M>nl$ the conclusion already holds. At fixed advantage (6) gives $M\ge 4\epsilon^2 n\log n-O_\epsilon(n\log\log n)$ by the same substitution with $m\ge4\epsilon^2 n$. These two estimates only use the fact that the shifts cover each bank pair once. The small list in §5.1 is where the order matches its upper bound.

There is a ceiling to (3)–(6) alone. With $m\le n$, the lower expression is at most $n2^{-M/n}$ even if $\rho=0$. At $M=n\log n$ it is already at most one, and the right side of (4) is at least one. Sharpening local sparsity alone cannot force the full cost of a polynomial number of matchings by this numerical test.

## 6. Composition, ceilings and counterexamples

### 6.1 Lifting all the variables

**Attack.** Substitute parity on the data alone and try to shrink all address specializations simultaneously. On the private gates $(w_i\wedge x_i)\vee v_i$ either setting of $x_i$ can leave a nonconstant private function. In general shrinkage of each specialization bounds a maximum of expectations and does not bound the expectation of a maximum or produce a shared tree. This is the order issue in 18C.

**Theorem 4.** Use the explicit list or any list satisfying the conclusions of §5.1. Give each of the $2n+h$ bits its own $t$-bit parity block, including each address bit. Under the law of Theorem 2 sample the base input and then choose independent uniform words with the prescribed block parities. For any fixed $0<\epsilon\le 1/2$ the ordinary De Morgan leaf cost of agreement at least $1/2+\epsilon$ with the lifted function is
\[
                            \Theta_\epsilon(t^2 n d).                \tag{8}
\]
For any fixed valid address the exact minimum after fixing the address blocks is $\Theta(t^2 n)$, with a separate formula using the **same occurrence counts on all data bits** for every address.

**Proof.** The upper bound is $4t^2(2nd+dh)$ by substitution. For the single-slice lower bound isolate one $x$ block by pinning its partner to parity one and all other edges off. Each block of $x$ must thus have at least $t^2$ original occurrences, and likewise each block of $y$. For parity itself, split the rectangle of zero inputs against one inputs by the formula, choosing a false child on the zero side at AND and a true child on the one side at OR with fixed tie breaking. At a leaf all distance-one pairs in that rectangle form a matching. Summing $\sqrt{|X||Y|}$ over the disjoint leaf rectangles gives $t2^{t-1}\le\sqrt{L}\,2^{t-1}$ by Cauchy–Schwarz. For the common multiplicity vector substitute the same padded XOR template at each data position of each read-once slice.

For the joint lower bound leave one independently uniform position per block and set the other bits independently and fairly. For *each* resulting restriction feed the free bits the base law with the necessary input flips. This gives the indicated lifted distribution, since even conditional on any choice of live positions and desired parities the other bits are uniform. A formula with the claimed advantage has conditional advantage at least $\epsilon/2$ on a fraction at least $\epsilon$ of restrictions, by the upper bound $1/2$ on advantage. On each such restriction **one** minimum representative of its whole residual function, undoing the flips, still has to pass the shared-tree test of Theorem 3 at advantage $\epsilon/2$. It follows that the expected residual minimum is $\Omega_\epsilon(nd)$. We have not carried a charge across different minimum representatives. Within each of them the address is set before evaluating the colored pieces and no further shrinkage is performed.

Here is the shrinkage detail for this distribution, following [Tal, TR14-048 revision 1, §7](https://eccc.weizmann.ac.il/report/2014/048/revision/1/download/#page=13) and 38H §5.3. For $p=1/t$, every fixed set $U$ survives jointly with probability at most $p^{|U|}$. For a sign function $g$ of formula size $s\ge1$, amplification of the pointwise approximant of §3 to error $2^{-j}$ uses degree $O(j\sqrt s)$, $j\ge1$. Indeed its associated success probability is at least $15/16$, so the wrong tail on $2j-1$ trials costs at most $2^{2j-1}16^{-j}$ before sign conversion. By Parseval the Fourier energy above $Cj\sqrt s$ is at most $4^{-j}$, also valid at $j=0$. Thus for $l\ge1$
\[
 \sum_U \binom{|U|}l\widehat g(U)^2
 \le \frac{(C\sqrt s)^l}{l!}\sum_{j\ge0}(j+1)^l4^{-j}
 \le (C_1\sqrt s)^l,
\]
using $(j+1)^l\le l!\binom{j+l}l$ and the binomial series. Given the live set, terms with the same live intersection have distinct fixed-coordinate characters. Orthogonality on the uniform fixed bits shows that expected level-$l$ energy of the restriction is at most $(C_1p\sqrt s)^l$ by a union bound on surviving $l$-sets.

A sign function of exact real degree $l$ has coefficients in $2^{-l}\mathbb Z$ in the character basis, since its Boolean monomial coefficients are integral by inclusion-exclusion. It has at least $4^{-l}$ energy at level $l$. For $l\ge1$ it has a formula of size at most $C_2^l$. Indeed Parseval gives at most $4^l$ terms, and after scaling by $2^l$ there are at most $8^l$ signed characters counted with integral multiplicity. Take their majority, with each character costing $O(l^2)$ leaves. Majority of $m$ bits has a polynomial-size formula by grouping binary summands in triples, replacing each triple by the bitwise XOR and shifted bitwise majority in constant depth. There are $O(\log(m+1))$ rounds and one final ripple addition and comparison on $O(\log(m+1))$ bits. Unfold the binary bounded-fan-in circuit. The scaled sum here has no tie.

Consequently when $s\le c/p^2$ for a sufficiently small absolute $c$, the expected minimum after restriction is $O(1)$ by summing $(4C_1 C_2 p\sqrt s)^l$. To extend to size $L$, use (1) with unit leaf costs and $b=\lfloor c/(2p^2)\rfloor$, or use the trivial bound $L$ if $b<1$. In the port compression of §3.1 with only holes, each local leaf is an actual formula on at most $2b$ occurrences, by plugging constants into the corresponding chain or taking a piece without holes. There are at most $5K$ of them. Use the same restriction everywhere and sum their expected minima. This gives $O(1+p^2 L)$. Comparison with $\Omega_\epsilon(nd)$ proves (8) for growing $n$.

There is a useful asymmetric consequence. For a formula on $t$-bit data blocks but **unlifted** addresses with $P$ data and $Q$ address occurrences, replacing just the address leaves by parity gives
\[
                         P+4t^2 Q=\Omega_\epsilon(t^2nd) .          \tag{9}
\]
Use the same conditional-uniform law on the data. This argument gives no unconditional $t^2$ multiplier on the data-only charge with free addresses. In (8) all bits are paid. For $t$ a power of two, the balanced parity substitution uses exactly $t^2$ occurrences per leaf.

### 6.2 Stress tests on the whole argument

* **Replication and common tails.** Duplicating a row of the matching list and splitting its weight does not change (2), (3), (5) or (6). For one repeated matching with unit discounts an edge alone forces $\rho\ge1/2$. At $M=2n$ the lower expression in (3) vanishes. The common-tail example in §5 gives the same obstruction even with distinct rows. The parity lift simply multiplies the known upper costs.
* **Twisted storage, 16B.** In its controlled swap take two lanes, $a=x,b=z,y=t\wedge a,w=\bar t\wedge b$ coordinatewise and let $S$ swap lanes. With $T=I$ or $S$, set $m=Ta+y,r=y+Tb,p=Ta+w$, $O=m+p,B=m+r,N=T^{-1}B+O$ over $\mathbb F_2$. Then $O=y+w$ and $N=a+b+O$ for both choices, though $m$ can mix lanes. On the schedules in 16B §4 the flat and cyclic delivery counts are 25 and 21. Counting every boundary gives 25 for both on the common flat timing. The probe checks the schedules and identities. The optimality proof is in 16B. Our messages pay once per closed component, independent of how many ancestors they cross. The piece graph is a tree. The mixed $m$ cannot be treated as a one-shore value without checking its input support. Fan-out in that example would require unfolding and billing each occurrence here.
* **Cyclic obstruction.** [Track 68](../../../RhoFloor/Frontier/Track68.lean#L25) gives an invariant function on 101 bits with a fixed witness yet some nontrivial block of rank greater than two for every admissible kernel. The probe verifies the prime, generator and numerical compression contradiction in [its counting argument](../../../RhoFloor/Frontier/Track68Counterexample.lean#L106), and separately the pair-incidence and color test for 101 shifts. We never assume simultaneous rank collapse, or add ranks of unrelated optimal witnesses. The only orthogonal sum in §3 is for **disjoint input blocks** with both balance identities. In §5.2 only the number of incidences of each bank pair is used.
* **Parity shells, 34B.** A fair pad $K$ and $K\oplus x$ can be encoded in separate linear codes. Each system alone is independent of $x$, yet the joint boundary can reveal $x$ at many radii. The finite shell control uses a distance-three systematic code, tests all erasures of at most two symbols per system and counts the joint and marginal laws. Equations (4) and (6) count one complete transcript, never a sum of entropies of overlapping surfaces or an inference from zero marginal signal. The support test also forbids making a piece local just because a shared pad hides a marginal. The incidence weights come from one law, as in 33B §2 and 34C §2.2.

### 6.3 Comparison and stopping point

[Wang, July 24, 2026, Theorem 1.1 and §1.5](https://eccc.weizmann.ac.il/report/2026/127/download/#page=6) obtains the coefficient scale $2^{O(\sqrt L)}$, the amplification $\Omega(\min(s^2,sr))$ and the explicit $\Omega(N^3/(\log N\log\log N))$ benchmark. This report uses that approximation theorem. The weighted substitution, error truncation, balanced tensor test and spectral transfer are included to specify the inputs inherited from 38H. The addition here is a single partition with a common incidence bound, the local compression preserving mixed occurrences, a distributional transcript test, and lists where **every** slice admits identical leaf counts yet essentially the full sum is necessary. The cut tests also work on trees that do not realize the obvious matching decomposition.

The nearly cubic count in 38H does not multiply by the number of matchings. In (8) even the elementary upper bound after dividing by $N^3$ is
\[
 \frac{4t^2 d(2n+h)}{t^3(2n+h)^3}
 =\frac{4d}{t(2n+h)^2}.
\]
For example taking $t=2^n$ and $d$ maximal gives a growing shared-tree separation at size $N^{2-o(1)}$, still below cubic. The argument needs a matching test with many low-incidence positions, and (3) loses exponentially in the average number of pieces per position. A hard table that rereads every position many times has no proved analogue of the required survival bound at its own size scale. Neither a supercubic result nor an improvement on Wang's unrestricted bound follows.

**Repository sources.** [HISTORY Part 5 §4](../../../../HISTORY.md#4-a-shared-charge-for-restrictions--39h) and the following original Git objects identify the companion reports without assuming a machine layout. Under `rhofloor/sketches/blueprints` use 16B `e62e97d4daaf`, `leap_16b_clock_with_a_seam/LEAP_REPORT.md` §§3–6, 18C `7b1a0f3cf8d6` §2, 33B `ef0f587924a7` §2, 34B `f1788645f91e` §2, 34C `f4271de71129` §2 and 38H `ca8b2f32d82f` §§5,7,8 in the corresponding `seam_*/SEAM_REPORT.md` files.

**Reproduce from the repository root**

```sh
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -W error -B rhofloor/sketches/blueprints/seam_39h_multislice_shared_tree_formula_past_n3/probe_seam39h.py)
```

The [probe](probe_seam39h.py) uses integers and fractions and raises on failed checks even under optimization. It checks finite identities and examples. It does not establish the asymptotic bounds by enumeration.
