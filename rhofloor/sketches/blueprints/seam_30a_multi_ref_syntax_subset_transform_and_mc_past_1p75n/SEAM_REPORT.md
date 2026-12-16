# Seam 30A · Paired transforms, several trusted references and dependent gates

Stage 1 mathematics for review. [Standalone exact probe](probe_seam30a.py). Starting points are the separate Seam 29A report on nonanchor MC, trusted syntax and signed means, especially §§2–4, and the dense construction of Seam 27A §3. PDF links use one-based physical pages. All coefficients below charge products in a description. No minimality is assumed.

| Question | Result |
|---|---|
| Can the fast summation survive a failure of conditional independence? | Yes. At a cut after $b$ gates with $r$ independent raw forms bypassing it into subsequent operands, the paired exponent is at most $45b/26+r$, without a depth or fan-out bound. This gives $45s/52$ at a midpoint with zero bypass. A different streaming transform keeps the $2^n$ time and $2^m$ space of 29A even on an example where **every** independence mixture of the bank needs $2^n$ components, with $m<n$. |
| Do several references suffice? | There is a sound local verifier with an explicit cost test. Even all proper subcollections of path differences can miss a complete reversal. On an honest clause, a pooled family of references with a specified limit on jointly visible projections needs an extra $B$ in the product bill to leading order to predict the XOR with error bounded away below $1/4$. This includes the third tag and certain gate hybrids. Algebraic composition can escape this bill. |
| Can the structural MC bound cross $1.8N$? | Yes under hypotheses. A charge on the actual operand differences works for every suffix DAG. A spectral test allows overlapping dependencies and gives $1.805786N-o(N)$ and $1.85595N-o(N)$ on two classes. A more restrictive case crosses $2N$. A dense family defeats this charge at **all** eligible cuts. There is no unrestricted improvement over $3N/2-O(\log N)$ here. |

A program has $N$ raw bits, ordered products $z_i=A_i B_i$ and an affine output. Operands use raw bits and earlier products. Circuit arithmetic is Boolean over $\mathbb F_2$. Signs $\chi(a)=(-1)^a$, multiplicities, costs and correlations use ordinary arithmetic. Ranks are binary except on real matrices of probabilities or coefficients. Logarithms are binary. An exponent $w$ means $O^*(2^w)$ time, suppressing polynomials in the description and seed widths.

## 1. Exact paired counting

Two evaluations have the same homogeneous operand masks and may differ in every affine constant. In particular they can be translations of a common affine seed map with repetitions. We sum the sign of the output XOR under a uniform seed. With $M$ seeds and sign sum $S$, disagreement count is $(M-S)/2$.

### 1.1. First extension of the subset sum

For groups of widths $d_i\ge1$, $1\le i\le m$, $\sum d_i=n$, replicate $x_i$ on group $i$ to give $a(x)$. With independent uniform $x,y$ of widths $m,n$, take $z=a(x)\land y$, $z'=\neg a(x)\land y$. For arbitrary suffix signs $F,G$ on $n$ bits, given support $I$ of $x$, the conditional product mean is $\mu_F(I)\mu_G(\bar I)$, where $\mu_F(I)$ averages over strings vanishing off $I$. The implementation streams the $2^n$ values into $2^m$ exact-support buckets. At bit $i$ add the bucket missing $i$ into each bucket containing it. After each step membership of processed support bits is optional, giving all subset sums. Divide by $2^{\sum_{i\in I}d_i}$. This also computes the one-sided term by taking $G=1$. No table of suffix values is necessary.

More generally let the paired local outputs $(z_i,z_i')$ be independent **between blocks**. Write $M_i$ for their joint count matrices on independent local raw blocks. The sum before normalization is
\[
                   F^T \bigotimes_i M_i\,G .                         \tag{1}
\]
Here the tensor product acts on the single vector $G$. Replace one right index at a time by its left index, contracting just that local matrix. On equal binary widths $d_i$ on the two sides this costs $O^*(2^n\max_i 2^{d_i})$ plus local table formation. A shared linear restriction $H u=c$ of rank $d$ on the concatenated raw blocks costs a factor $2^d$ by
\[
              [Hu=c]=2^{-d}\sum_v\chi(v\cdot(Hu+c)).
\]
The character is a product over blocks, so (1) still applies with signed entries. Use the size of the restricted space for normalization. Enumeration of local tables must be charged. This already permits overlapping linear selectors. The next two steps deal with large joint rank and then with dependencies *between* successive blocks.

### 1.2. A change of the shifted input that defeats independence

Use the same groups as in 29A §4, with $n$ even and $m=\lfloor19n/21\rfloor$ asymptotically. There are $n-m$ doubletons followed by $2m-n$ singletons. Write $j(i)$ for the group containing bit $i$. Use raw $x,y,t,a$ of widths $m,n,1,1$ and flip just $t$. Change the first bank to
\[
                          z_i=x_{j(i)}(y_i+t).                       \tag{2}
\]
Use $b=L^T z$ for invertible $L$, $w_1=b_1,w_2=b_2$, then
\[
 w_i=b_i+w_{i-1}B_i(w_1,\ldots,w_{i-2})\quad(3\le i\le n),
 \quad g=w_n B_{n+1}(w_1,\ldots,w_{n-1}),\qquad C=(1+at)g.
\]
The $B_i$ are odd-weight linear forms. The one DAG uses $s=2n+1$ products on $N=n+m+2$ inputs, $s/N\to21/20$. Its raw operand rank is $N$ by (2) and $at$. Write $f(b)=\chi(g)$ and $F(z)=f(L^Tz)$. The conditional means at $t=0$ suffice by symmetry. For $a=1$ only one copy is selected, for $a=0$ both are. Thus
\[
 H(0)=(A+P)/2,\quad A=\mathbb E F(a(x)\land y),\quad
 P=\mathbb E F(a(x)\land y)F(a(x)\land\neg y).
\]
The letter $a(x)$ here denotes replication, distinct from the flag $a$.

On a width-$d$ block put $D=2^d$. Its joint count matrix is $J+D e_0e_0^T$ where $J$ complements the index. Permuting columns gives $I+D e_0e_{D-1}^T$, invertible. Consequently the bank law has real rank exactly $2^n$, even after arbitrary separate bijective recodings. A mixture that makes the two **banks** conditionally independent has at least that many positive-mass cells by subadditivity of rank. This includes stochastic labels of arbitrary form. Conditioning on the first bank attains the bound, and allowing rank at most $2^h$ per cell still requires at least $2^{n-h}$ cells. This rules out the $m$-bit interface, even without specifying what the bits test. It says nothing comparable about two scalar outputs.

**The signed obstruction survives as well.** Add the same arbitrary error bit at each product in both runs. Let $E$ be the first $n$ errors, $D'$ the $n-2$ update errors, $e_g,e_h$ the next errors at $g,at$. Let $J_0$ delete the first two bits. The last error cancels. Put $u=L^TE+J_0^TD'$. Substitute $f(u+L^Tz)$ in $A,P$ to obtain functions $A(u),P(u)$. The response is exactly
\[
 H(e)=\tfrac12\chi(e_g) A(u)
       +\tfrac12\big([e_h=0]P(u)+[e_h=1]\big).
\]
Indeed on $a=1$ the two selector values are complementary even with the error, and the two marginals coincide. On $a=0$ the values agree. The marginal of (2) is unchanged from 29A on each tag. In the normalized error Walsh transform, on the flag frequencies $(1,0)$ the only possible main frequencies and their coefficients are
\[
                 (Ld,J_0d),\qquad
                 \tfrac12\widehat f(d)2^{-\nu(Ld)},                  \tag{3}
\]
where $\nu$ counts touched groups. Averaging over $y$ forces precisely those selector bits to zero. This proves equality of the **whole slice**, with signs, to 29A (13). The paired flag slices can change.

For clarity, here are the asymptotic inputs to the rank conclusion of 29A §§4.3–4.5 and how they apply. Inverting the triangular map from $b$ to $w$ leaves an affine plus quadratic phase for $\widehat f(d)$. Splitting off polar pairs shows $2^{n/2}\widehat f(d)$ is integral. For at least $2^{n-O(\log n)}$ choices of $d$ one can obtain magnitude $2^{-n/2}$ simultaneously. In detail, activate positions $3,\ldots,n$ according to $d_i$ and always activate $n+1$. Require exactly $n/2$ active positions. If their rows restricted off the active variables $w_{i-1}$ have full rank, summing on the complementary variables forces one active word. For independent uniform odd rows, begin with one available complementary coordinate. Each inactive step adds one, an active step uses one. Before an active step at height $h>0$ the probability of a fresh pivot given past success is at least $1-2^{-h}$. The first row is nonzero by oddness and subsequently an earlier deleted coordinate makes the projection uniform. Start with $k=\lceil\log n\rceil+2$ inactive steps, take a nonnegative balanced walk of length $n-2k-2$, then $k+1$ active steps. The middle failure probability is at most $n2^{-k-1}$ and the final success probability at least $\prod_{i=1}^{k+1}(1-2^{-i})\ge1/4$. Reflection gives $\binom{2j}{j}/(j+1)$ walks at semilength $j$. Average to fix the rows and call the successful set of nonzero words $S$.

For random invertible $L$ the projection rank of the code in (3) onto **each** subset $T$ of main coordinates is at least $\min(|T|,n)-O(\sqrt n)$ with high probability. Before conditioning on invertibility, pivot the right coordinates. The remaining matrix is independent uniform. Deficiency at least $h$ costs at most $4\cdot2^{-h^2}$ by listing $h$-subspaces in the smaller dimension killed by it, using at most $4\cdot2^{h(v-h)}$ such spaces in dimension $v$ by counting ordered bases. Take $h=\lceil2\sqrt n\rceil$, union bound, and use invertibility probability at least $1/4$. At a split with projection ranks $r_1,r_2$ the maximum row and column occupancies are $2^{n-r_1},2^{n-r_2}$. Greedily isolate a nonzero entry, deleting rows meeting its column and columns meeting its row. This removes at most twice the product of the occupancies and gives a diagonal minor of order $2^{r_1+r_2-n-O(\log n)}$. Thus all balanced splits have rank $2^{n-o(n)}$.

For signed aggregation take $q=\lfloor n/4\rfloor$ final singleton bits on the left, with coordinate space $V$. Sum by rows $p$ of the other $n-q$ bits, and by right cosets modulo $J_0L^{-1}V$. Each row has at most one occupied cell, and each column at most four rows by $\dim\ker J_0=2$. There are $2^{n-q-O(\log n)}$ rows containing $(p,\mathbf1)\in LS$ and at least $2^{q-O(\log n)}$ members of $LS$. Indeed membership indicators off zero have nonpositive pairwise covariance by uniformity on distinct nonzero pairs. For density $\alpha=|S|/(2^n-1)$ the number with the first property has mean $\alpha 2^{n-q}$ and variance at most its mean. For any row the probability of fewer than half its expected members is $O(1/(\alpha 2^q))$ by the same estimate. Markov bounds the number of failed rows. In every such cell the all-ones coefficient is nonzero and the others are even integer multiples of it by (3). Every signing survives. The compressed rank is at least $2^{n-q-O(\log n)}$. These are particular quotients and a fixed flag slice.

**Streaming repair.** Permute the right indices by complementation. For each local matrix $I+D e_0e_{D-1}^T$ use the block $\{0,D-1\}$ and the singleton blocks $\{i\}$ for $0<i<D-1$. Iterate over tuples of blocks. A tuple with $h$ nonsingletons needs $2^h$ entries. Load the complemented $G$ on that tuple. Along each nonsingleton axis add $D$ times the last entry to the first, holding other indices fixed. Dot with $F$ on the tuple and release the array. The tuples partition $2^n$ words and $h\le m$. This proves $O^*(2^n)$ time, $O^*(2^m)$ space for arbitrary positive group widths, with no stored suffix truth tables. Mixed-radix counters enumerate block tuples without caching large local alphabets. Normalize by $2^{n+m}$. The same method works for any independent local kernels that become block diagonal after separate permutations, charging the largest product of local block sizes and the local multiplication costs. It succeeds on both rank obstructions above.

### 1.3. A cut through an arbitrary-depth program

The following stronger generalization uses a linear code on raw slots and a sweep of the actual products. It needs no selector gates. Take a cut after $b$ products. Let $r$ be the rank of the raw parts of **all** later operands. Choose $r$ independent such forms as bypass coordinates. Each suffix sign is a polynomial-time function of $K=b+r$ bits, namely the $b$ products and the bypass. In the XOR the common raw readout cancels up to a constant. A remaining raw linear sign can be included by adding a bypass coordinate or, if it is outside the span of all raw rows, by returning zero.

Pack the raw parts of the $2b$ early operands followed by the bypass into a linear image $U$ of rank $R$ and length $2b+r$. Copy-dependent constants are added locally. Under a uniform seed of width $v$ each image word has multiplicity $2^{v-R}$. Let $H$ be a parity check of $U$ with $d=2b+r-R$ rows. Write $E$ for the strictly causal $2b$ by $b$ matrix of earlier-product coefficients. Append $r$ zero rows to it. Process one product slot (two raw coordinates) at a time and then one bypass bit at a time. After $j$ output positions write $i$ for the number of raw coordinates seen, $t=\min(j,b)$, and put
\[
 w_j=\operatorname{rank}H_{\le i}+\operatorname{rank}H_{>i}-d,
 \qquad f_j=\operatorname{rank} E_{>i,\,\le t}.                       \tag{4}
\]
The subscripts on $H$ select columns. A possible partial syndrome belongs to the intersection of the two column spans, of dimension $w_j$.

Start with the right sign table indexed by all $K$ right outputs. At a gap store the following indices on a nonzero partial sum.

* The first $j$ left outputs and last $K-j$ right outputs.
* The partial syndrome, with completion feasibility tested by linear elimination.
* The contribution $E_{>i,\le t}z^1_{\le t}$ of **forgotten right products** to future right operands.

There is no second such contribution to store. The left prefix is explicit. Try the two or four local raw words, update the syndrome, compute both products using constants, left prefix and right contribution, and require the right output to agree with the index being consumed. Replace that index by the left output, discard used contribution rows, add the new right contribution and sum equal states. Bypass steps simply pass the raw bit with its offsets. At the end dot with the left sign table and insert the seed multiplicity. By induction each partial sum is exactly the right-signed sum of compatible processed raw words for its indices. Every complete raw word has one legal path with the true right outputs. This is a sparse matrix application, including when a signed partial sum is zero. Sorting and merging each layer makes it deterministic.

The first bound on state count is $2^{K+w_j+f_j}$. There is another bound. Given both genuine pasts, the next difference of operands is fixed. With zero difference there are at most two product pairs. With a nonzero difference they cannot both be one, so there are at most three. Consequently the paired prefix has at most $3^t$ distinct values. It fixes the left prefix of products and the forgotten contribution. For $j>b$ the extra left bypass bits have at most $2^{j-b}$ choices. Thus the second bound is $2^{K+w_j-t}3^t$. Local generation can maintain just reachable states, starting with $2^K$ entries. The exponent in time and space is at most
\[
 K+\max_j\left(w_j+\min(f_j,\,t\log(3/2))\right).
\]
Since $f_j\le 2(b-t)$ and $3^5<2^8$, the minimum is at most $6b/13$. Also enumerate the $2^R$ raw images directly if cheaper. This proves
\[
 \boxed{\quad \min\{R,\;45b/13+2r-R\}\ \le\ 45b/26+r .\quad}         \tag{5}
\]
For the right-hand side choose the cheaper algorithm, without needing to compute any logarithms. All arithmetic has polynomial bit length. The generic sweep can use more space than the streaming block algorithm of §1.2.

| Sufficient cut condition | Exponent at most | Example $s/N$ with strict hierarchy slack |
|---|---|---|
| $b\le s/2,\ r\le s/12$ | $(45/52+1/12)s<.95s$ | $21/20$ |
| $b\le s/2,\ r\le s/25$ | $(45/52+1/25)s$ | $11/10$ |
| $b\le s/2,\ r=0$ | $45s/52$ | $23/20$ |
| $b\le .52s,\ r=0$ | $.90s$ | $11/10$ |

All cuts can be tried for a given order. Arbitrary prefix peeling is possible as well. Once earlier wires are affine with constant differences, for operand differences $(\alpha,\beta)\ne0$ split on the affine bit $\beta A+\alpha B$. It makes the product affine in both copies with constant difference. For equal pairs split on $A$. Thus peeling $p$ gates costs at most $p$ in the exponent plus the maximum remaining bill, with early termination on inconsistent equations. The sweep can also be applied after restricting seed bits. The hypotheses on $b,r$ survive a common affine substitution since raw rank cannot increase.

**Boundary.** For $s\ge N$ use the $2s$ raw slots cycling through a fixed basis in order, with predecessor dependence to force gate order. The suffix rank at each cut is $\min(N,2(s-b))$, so $K\ge N$ always. The explicit right table alone costs at least $2^N$. This refutes a universal small-cut guarantee for that table convention. It does not rule out re-synthesis, adaptive peeling or contraction of a different representation. Raw enumeration itself beats $2^{.99s}$ for $s/N>100/99$, including $21/20$. The useful test in the table is the strict saving against **both** $s$ and $N$. No unrestricted paired exponent below $.99s$ is deduced.


## 2. Several references in a trusted verifier

### 2.1. The transfer and the path test

Use the hierarchy and machine simulation in [Williams, Theorems 2.1–2.2, PDF p. 8](https://people.csail.mit.edu/rrw/improved-algs-lbs2.pdf#page=8) and [Ben-Sasson and Viola, Theorem 1.1, PDF p. 3](https://eccc.weizmann.ac.il/report/2014/017/download/#page=3). As in [26A §3](../seam_26a_wide_bypass_mc_propagation_paired_and_global_signed_pcp/SEAM_REPORT.md), take a unary language in nondeterministic time $2^m$ outside nondeterministic time $2^{m-\lceil\log m\rceil}$. The smaller clock at $m+1$ is $o(2^m)$. Applied to the deterministic computation with guessed choices as witness, with polynomial overhead, the projection theorem gives seed length and address width $m+O(\log m)$ after padding, polynomially many reads, a 3-CNF decoder, perfect completeness and soundness at most $1/2$ eventually.

Use a tagged word of width $N=m+O(\log m)$. Route each literal address by single-coordinate overwrites from the seed. A permutation of representatives can use swaps with a scratch bit, followed by copies, complements and constants. Each intermediate has its own tag, and its honest value is the terminal proof lookup after the remaining overwrites. Pin at most two seed bits locally to make adjacent addresses translates with the common homogeneous map. Weight the pieces by their seed probabilities. Charge each disagreement. For falsities $u,v,w$ and a guessed auxiliary $z$ per clause and seed, add
\[
                  p=uv-2uz-2vz+3z+zw\ge uvw .
\]
Before $zw$ the values at $u+v=0,1,2$ are $3z,z,1-z$. Equality holds for $z=uv$. A rejected terminal seed pays at least one from a broken route or from clauses. Hence every guess on NO pays at least $1/2$ in expectation and honest YES pays zero. Use $2uv=u+v-(u\oplus v)$. Accept only for certified expected penalty strictly below $1/4$.

Take recognizable strictly increasing padded widths, lexicographically first perfect proofs with honest auxiliary data on YES, zero elsewhere. Expanding all seeds and using NP prefix queries on the expanded constraints puts the word in $\mathsf E^{\mathsf{NP}}$. The fast guessing simulation has no such oracle. Guess the common program and check all required scores. A fixed positive exponent slack on every required count and polynomially many checks would contradict the hierarchy under eventual coverage. In particular **each row of §1.3 gives an exclusion of eventual descriptions with that cut and that size bound** for this word. Use the single-program counter for unary terms, or use a fixed constant right sign in the cut algorithm. This structural transfer does not improve the known unrestricted P lower bound in §3.

For the more general verifier use the single-program exponent $\gamma=23210/28371$ of 26A §3.1. A polynomial number of counts on at most $(61/50)N$ products fits since $\gamma(61/50)<1$. Consider any path of Boolean programs $P_0,\ldots,P_k$ between the required endpoints, with common seed. Then
\[
 D=P_0\oplus P_k=\bigoplus_{i=1}^k D_i,\qquad D_i=P_{i-1}\oplus P_i,
 \quad \Pr[D=1]\le\sum_i\Pr[D_i=1].
\]
This includes changing internal wires or shifts. On the full cube unit-shift steps have the usual influence costs. Even changing one raw bit may affect every later gate. To certify an approximate score, an upper bound on disagreement suffices for a positive coefficient. A negative coefficient requires a lower bound, or a bound on the absolute error multiplied by its absolute coefficient. Unilateral replacement by the path sum is unsound.

**Missing parity.** For $k\ge2$ let $R,X_1,\ldots,X_{k-1}$ be independent raw bits. Set $T_i=X_i$ for $i<k$, $T_k=\kappa+\sum_{i<k}X_i$ and $C=R+\sum_i t_iT_i$. Change each $t_i$ once, from zero to one. Each step changes one occurrence at one gate. Its disagreement is $T_i$. Every proper subset of the steps has the same joint law at $\kappa=0,1$, even if queries of these laws are adaptive. Indeed any $k-1$ columns of the parity check parametrization are independent. The path values from the first through the penultimate form a uniform $k$-bit vector by invertibility. The last equals the first plus $\kappa$. Thus every set of path values omitting at least one endpoint has identical law as well. The sum of distances is $k/2$ even for the perfect equality, while the cheat fails with probability one. The constant is visible in the syntax. This only kills the inference from the local laws.

### 2.2. An algebraic path that does work

Allow different programs for every step, for successive partial XORs, for individual gates and for the final answer. Use a finite acyclic proof of pointwise identities. A node claims the value of an affine combination or product of preceding named bits, each with its own explicit seed program. Fix the root inputs to the actual raw maps or actual trusted wires. For every node form the XOR of the proposed representative with the operation on the **actual named representatives** of its children. Count ones in that residual by a single-program count and require zero. Compile only the union needed at that check, sharing identical subprograms and including the possible new product. Reject on any failure. One can use a binary tree of such nodes for the parity of all adjacent differences. Induction proves the final representative, which is counted once. A syntactic Boolean identity after literal substitution also suffices at a node. There is no obligation to keep all intermediate programs live in a single count.

This is a sufficient coverage test for a multi-reference verifier, with cost $O^*(\sum_i2^{\gamma s_i})$ for the local and final counts on $s_i$ products. Guess descriptions and the proof within the clock, checking syntactic size and acyclicity. For a polynomial list of polynomial-size programs the earlier $(61/50)N$ **local** condition suffices. If it holds for some honest guess on all sufficiently large YES lengths, the same hierarchy argument applies. Merely having small representatives for each node individually does not imply the condition on their unions. In the parity example the $D_i$ simplify literally and their sum is $\kappa$. The verifier is sound there even though the path of probabilities loses everything.

### 2.3. Pricing pooled references, including the auxiliary tag

Here is an honest clause where having the third reference does not immediately solve **binary prediction from a pooled trace**. Use four independent $B$-bit blocks $x,y,s',t'$ and two tag bits $a,b$. Put $D_0=\lfloor B/10\rfloor$, and let $\pi$ perform $D_0$ triangular updates adding the product of current coordinates $i,i+1$ to coordinate $i+2$, for $i=1,\ldots,D_0$. This permutation fixes zero. Write $X=\pi(x), S=\pi(s')$, $U=X\cdot y$, $V=S\cdot t'$, $Z=UV$. Use the following **order of multiplication**, with $\kappa=0$ honestly.
\[
 \begin{split}
  P&=\sum_i X_i(a y_i),\qquad c=b(1+a+P),\\
  T&=t'+e_1(1+a)(1+b+\kappa),\\
  Q&=\sum_i S_i(cT_i),\qquad C=Q+(1+b)P .
 \end{split}                                                        \tag{6}
\]
The size is $s=4B+2D_0+3$ and $N=4B+2$. For tags $(1,0),(0,1),(1,1)$ the honest outputs are $U,V,Z$. Use falsities $U,V,1+Z$ and auxiliary $Z$. The charge is zero and all four patterns occur. In contrast to the example of 29A §3.3, at the third tag the second dot product's data are gated by $U$. On $U=0$ the whole product trace there is independent of $t'$ for fixed $x,s',y$.

Changing just the constant to $\kappa=1$ preserves every tag's output distribution. It changes $V$ at its tag to $V+S_1$ by a translation of $t'$, leaving $U,Z$ intact. The clause charge becomes $US_1$, of mean $(1-2^{-B})/4$. For $B\ge2$ three identical charges have total expectation exceeding $1/2$. An equality edge to a prescribed honest $V$ would fail on half the seeds. This is a test on a local penalty, with no claim of a NO instance of the hierarchy language. The labelled DAG exposes the cheat.

Here is the precise model and bound. A verifier inspecting all syntax may partition the seed space into cells. Each cell predicts $U\oplus V$. Both membership (a conjunction of affine tests) and prediction (an affine bit) can use all raw bits and the following free data, plus $h$ arbitrary extra products on them and previous results. Data, ranks, orientation and programs may vary by cell. Grant all identities without proof for this lower bound.

* **Mixed references.** Grant $Z$ and arbitrary functions of $(x,s',L(y,t'))$ with $\operatorname{rank}L\le B+q$. This includes any number of different references built on these projections, even with unrelated nonlinear processing. For example mix $y$ positions from one tag and $t'$ positions from another, or take linear combinations crossing the two blocks. The raw bits remain separately available in affine tests.
* **Gated references.** On $U=0$ the free data must be functions of $(x,s',y,Lt')$ for $\operatorname{rank}L\le q$. Grant completely arbitrary behavior on $U=1$, and allow the symmetric version with sides exchanged. This covers both the first and third entire specialized product traces of (6) together, plus any number of further references with the stated residual dependence. It also covers keeping the other endpoint alone in reverse orientation.

In either case $0\le q\le B$. Price one pooled evaluation on cell $i$ at $2^{\gamma(s+q_i+h_i)}$. This is the **specified bill**, granting one entire program and arbitrary sharing within the free data, charging one extra unit per excess projection dimension and per added product. Some free functions need not be realizable cheaply. This is a representation test for a verifier paying that bill. It does not say a supplied extra linear form costs an AND. In particular consuming both full ungated endpoints together uses $q=B$ in the mixed test. One may also read the following bound without prices.

For uniform bit error $\epsilon$,
\[
 \boxed{\quad \epsilon\ \ge\ \frac{(1+2^{-B})^2}{4}
            -\sum_i\min(1,2^{q_i+h_i-B}).\quad}                     \tag{7}
\]
Consequently for $\epsilon\le1/4-\eta$ at fixed $\eta>0$,
\[
              \sum_i2^{\gamma(s+q_i+h_i)}
                      \ge\eta\,2^{\gamma(s+B)} .                    \tag{8}
\]
Since $\gamma(21/20+1/4)>1$, this fails the clock. Allowing a large number of differently oriented references inside a cell does not evade (7) while the projection premise holds.

**Proof.** In a cell consider the event $E_i$ of predicting zero there. Write $p_{uv}$ for its full-cube mass on $(U,V)=(u,v)$, local to this cell. Its useful excess is
\[
                              p_{00}-p_{01}-p_{10}.
\]
Globally, false ones on $00$ and false zeros on $01,10$ alone give error at least $\Pr[00]$ minus the sum of these excesses. Each bilinear bit has zero probability $(1+2^{-B})/2$ and they are independent.

For mixed data replace $Z$ by zero in the test for $E_i$, **including inside the extra gates**. This agrees on the first three patterns. Correlate the modified event with $\chi(U+V)$. Its signed mass is at least the desired excess since pattern $11$ adds nonnegative mass. For every extra product, split on one operand, now affine in the enlarged formal data, obtaining at most $2^h$ pieces with only affine equations remaining. Expand each conjunction of affine tests in characters. The sum of absolute coefficients is at most one even with dependencies, by multiplying the two-term expansions. A character, conditional on $x,s'$, is a fixed raw parity on $(y,t')$ times a function of the projections. Its average against $\chi(U+V)$ vanishes unless $(X,S)$ lies in one fixed coset of the row space of $L$, by summing along $\ker L$. That probability is at most $2^{q-B}$. This also explains why arbitrary raw affine restrictions do not invalidate the bound.

For gated data correlate on $U=0$ with $\chi(V)$, giving $p_{00}-p_{01}$, again an upper bound. Substitute the promised forms on that event. Conditional on $x,s',y$, the indicator of $U=0$ is fixed and the same argument on $t'$ requires $S$ in a coset of dimension at most $q$. Drop the indicator in bounding the resulting probability. The other orientation is symmetric. Sum over pieces and cap each cell at one. This proves (7). Use $\min(1,2^v)\le2^{\gamma v}$ to obtain (8).

**Sharpness and a check on the interpretation.** Split on $U$. For $U=1$ use $1+Z$. For $U=0$ use the first $q+h\le B$ terms of $V$, $q$ through the free projection and $h$ by extra products. Error is exactly
\[
                       \frac{1+2^{-B}}4(1-2^{q+h-B}),
\]
by averaging the omitted dot product. This attains the threshold and the exponential dependence up to constants, with exactness at $q+h=B$. Conversely, arbitrary **algebraic verification of the total** escapes (7) on this very example. Distribute $c$ over the sum defining $Q$. On the third tag it factors as $U\sum_i S_i t_i$, and on the second tag the same inner sum appears when $\kappa=0$. Substitution proves $Z=UV$ pointwise and gives zero clause cost without predicting $U\oplus V$. The cheat fails the identity. Thus the lower bound does not exclude the recursive verifier of §2.2, other pricing, or a scalar mean computation. No completeness theorem for arbitrary small honest programs is claimed.


## 3. A charge on the entire suffix DAG

Use the polynomial-time bit of [Braulov et al., Theorem 2.1, PDF p. 5](https://arxiv.org/pdf/2612.22834#page=5), citing Li and Zhong. On every affine flat of dimension at least $k=O(\log N)$ the bit has nonconstant derivative in every nonzero internal direction. The unrestricted lower bound is $3N/2-k$, proved on [PDF pp. 5–7](https://arxiv.org/pdf/2612.22834#page=5). A cut condition below is a condition on the proposed description of that bit.

### 3.1. Complementary rank test and a charge with no matching assumption

Cut after $t$ products, leaving $j=s-t$. For two inputs $x,y$ put $v=x+y$. Record the differences $w_i=(\alpha_i,\beta_i)$ of **actual operand pairs** in the suffix. A vector $w$ here is a word in $(\mathbb F_2^2)^j$. The coefficient of suffix product $z_p$ in the operand pair of gate $i$ is a column $M_{ip}\in\mathbb F_2^2$ for $p<i$. Use the directed graph of nonzero columns. Write $R_p$ for $p$ and all its descendants. Put $J(\alpha,\beta)=(\beta,\alpha)$.

First, if $t=N-k$, the suffix operand word must be injective. For equal words make the prefix affine on a flat through $x,y$ by one common pin per gate. At each step some operand or their sum is equal at both points. A constant sum also makes the product affine by idempotence. Every suffix difference vanishes on the flat by induction, and the readout difference is constant. Thus the rank of the stacked homogeneous suffix operand rows, even just on formal raw and prefix coordinates after removing earlier suffix contributions, must be at least $N$. Indeed those stripped slots determine all actual slots by triangular evaluation. A deficiency $\Delta$ from $2j$ gives $s\ge3N/2-k+\Delta/2$. This complementary test would suffice at $\Delta\ge .01N$ for a $1.505N-o(N)$ result. The deficiency is not forced below.

For general $t$ mark every earlier product $p$ with $Jw_i\cdot M_{ip}=1$ for some $i$. Close these marks under taking ancestors. Then include all changed sites ($w_p\ne0$), **without** taking another ancestor closure. Charge the union size $c(w)$. Equivalently define
\[
 h_p(w)=[w_p=0]\prod_{i>p}\prod_{\ell\in R_p,\,\ell<i}
               [Jw_i\cdot M_{i\ell}=0],
 \qquad c(w)=j-\sum_p h_p(w).                                      \tag{9}
\]
Every $h_p$ is an indicator of a linear subspace. Replacing the closure by just immediate parents can leave a required product nonlinear.

**Pinning proof.** Pin the prefix through $x,y$ as above. The ancestor-closed marks have both operands affine when reached. If changed, pin $\beta_i A_i+\alpha_i B_i$ to its common value. Otherwise pin one operand. This makes the entire marked product affine, including when both operands change and their sum is pinned. At any remaining changed gate the same combination is affine by construction, since every earlier product surviving in it has already been made affine. Pin that combination as well. The individual operands need not be affine. All pins retain both points. On the resulting $v$-invariant flat, induction on suffix order gives the actual operand differences $w_i$ everywhere and constant product differences by
\[
                    D_v(A_iB_i)=\beta_i A_i+\alpha_i B_i+\alpha_i\beta_i .
\]
At an unchanged site this is zero without an extra pin. The output difference is constant. Thus distinct inputs must have $c(w)>b$ whenever $t+b+k\le N$.

More generally label by any linear map on the actual operand words with kernel $W$. Let $L$ bound the log number of attained labels, for instance by the rank on formal raw and product coordinates. In one label, translating by a representative puts the words in $W$, with no repetitions. If $A_W(b)$ is the maximum size of a subset of $W$ with all distinct differences costing more than $b$, then
\[
                              N\le L+\log A_W(b).                    \tag{10}
\]
This is a rank alternative even when the gate pattern fails. It is also possible to use exact label support. The test does not assume linearity of the actual trace map.

### 3.2. Exploiting overlapping descendant sets

For the numerical statements select $e$ gates forming a down-set in the suffix, so their operands can use raw bits, prefix products and earlier selected products. All other gates are unrestricted. Give as label all unselected actual operand pairs, so $L\le2(j-e)$, $W=(\mathbb F_2^2)^e$ in selected coordinates. Since changes are confined to selected sites, (9) is computed on the induced selected DAG. For a single pair with the parent entering only the first child operand, this recovers the saving $[w_{\rm child}=0]+[w_{\rm parent}=0,\beta_{\rm child}=0]$ of 29A. The new rule permits arbitrarily large connected components.

Let $d_{pi}$ be two at $i=p$, zero at $i<p$, and otherwise the rank of the columns $M_{i\ell}$ with $\ell\in R_p,\ell<i$ in the selected graph. The condition in $h_p$ is a direct product of local subspaces of codimensions $d_{pi}$. Choose integers $k_i\ge1$ from a fixed finite list and define
\[
 \begin{split}
 A(k)&=\frac{(k+3)^2}{4(k^2+3)},\qquad
 B(k)=\frac{k^2+2k+5}{2(k^2+3)},\\
 u_0(k)&=1,\quad u_1(k)=B(k),\quad u_2(k)=A(k),\\
 \Lambda&=\sum_p\prod_i u_{d_{pi}}(k_i),\\
 R(k)&=\log(k^2+3)-\frac{k^2}{k^2+3}\log(k^2).
 \end{split}                                                        \tag{11}
\]
If $e=O(N)$, $t=N-k-b\ge0$ and $\Lambda>e-b$ by a fixed linear margin, then
\[
       \boxed{\quad s\ge 3N/2-k+e-b-\tfrac12\sum_i R(k_i)-o(N).\quad} \tag{12}
\]
The $k$ without an index is the disperser threshold. The $k_i$ are only weights in a code bound.

**Proof.** Write $h=e-c$ on the selected space. Convolve with its normalized Walsh transform $K$ on the dual group, using counting measure for convolution. Each summand of $K$ is the uniform probability on the annihilator of the corresponding indicator subspace. In particular $K\ge0$. The convolution operator $T$ has eigenvalues $h(w)$ and norm $e$. Test it on the unit product vector $g$ with local coordinates $(k_i,1,1,1)/\sqrt{k_i^2+3}$. The local correlation with translation by any nonzero letter is $(2k_i+2)/(k_i^2+3)$. Averaging the correlations over one, two or four local translations gives exactly the factors $u_d$. The Rayleigh quotient is $\Lambda$ even for overlapping summands, by linearity.

Under the probability law $g^2$ the self-information $-\log g^2$ has mean $\sum_iR(k_i)$ and variance $O(N)$ by independence and bounded local values. Retain only words with self-information at most the mean plus $N^{2/3}$. Chebyshev shows lost squared norm $o(1)$ and the support has size at most $2^{\sum R(k_i)+o(N)}$. The normalized restriction therefore loses $o(N)$ in Rayleigh quotient by the operator norm. Let $a$ be a nonnegative unit top eigenvector on that support, extended by zero. Such a choice follows by entrywise absolute values. For $\theta=e-b-1$ its induced eigenvalue satisfies $\lambda-\theta=\Omega(N)$, and $(T-\theta I)a\ge0$ everywhere.

With $\widehat a$ the **unnormalized** Walsh sum, take
\[
                       (h(w)-\theta)\widehat a(w)^2 .
\]
Its character coefficients are $((T-\theta I)a)*a$, nonnegative, with constant coefficient $\lambda-\theta$. Summing over ordered differences of codewords gives a lower bound $(\lambda-\theta)|\mathcal C|^2$ by character squares. Distinct differences contribute nonpositively. The diagonal contributes at most $|\mathcal C|(e-\theta)|\operatorname{supp}a|$ by Cauchy–Schwarz. Thus the log size is at most $\sum R(k_i)+o(N)$, proving (12) by (10). No independence of descendant sets or triangle inequality for $c$ was used.

### 3.3. Fixed-cut comparisons and dependent tuples

For $k_i=7,8,16,30$, respectively, strict upper bounds on $R(k_i)$ are $.41,.34,.11,.04$. To test $R(k_i)<u/100$ put $m=k_i^2$ and check $(m+3)^{100(m+3)}<2^{u(m+3)}m^{100m}$.

**The original two cuts.** Set $b=\lfloor.66e\rfloor$, $t=N-k-b$. Use weight 16 everywhere. Suppose $\sum_p\sum_{i>p} d_{pi}\le p_0$. Since $A(16)\ge B(16)^2$ and $z^j\ge1-j(1-z)$ for integer $j\ge0$, (11) gives
\[
               \Lambda\ge A(16)(e-p_0+p_0 B(16)).
\]
At $(e,p_0)/N=(.60,.025),(.90,.040)$, rounded down, this strictly exceeds $.34e$ by a linear margin. The new lower coefficients are $1.671$ and $1.7565$ up to $o(1)$. A matched set of singles and at most $p_0$ pairs as in 29A §2.4 satisfies the condition. One root can now feed many children, or a child can use many roots. For strict inclusion at the prescribed cut put the marked positions first, let one root feed two children, and give every unmarked gate a direct dependence on all $e$ selected gates. The only possible down-set of size $e$ then contains the fork, which cannot be partitioned into independent pairs. This comparison concerns descriptions at that cut.

**Larger sets with overlapping dependencies.** Choose $p$ designated sites and $dp$ sites with no outgoing edges **within the selected set**, for $e=(d+1)p$. Call the two lists parents and leaves. Edges among parents are allowed, and there is no matching requirement. Use weight 30 on parents, 8 on leaves. Write
\[
       a_u'=\sum_{\substack{i>u\\ i\ {\rm leaf}}}d_{ui}
              +2\sum_{\substack{i>u\\ i\ {\rm parent}}}d_{ui}
\]
for each parent $u$. Require the **average** of these quantities over the parent list to be at most $d+1$. This is a bound on descendant ranks, including transitive dependencies. It permits a child shared by many parents and parents with large individual charges.

For these two weights $A(k)\ge B(k)^2$ and $B(30)\ge B(8)^2$. Each parent contributes at least $A(30)B(8)^{a_u'}$. Convexity and the exact leaf contribution give
\[
                \Lambda\ge p\big(dA(8)+A(30)B(8)^{d+1}\big).
\]
Use $p=\lfloor\alpha N\rfloor,\ b=\lfloor cp\rfloor,\ t=N-k-b$.

| $d$ | $\alpha$ | $c$ | $b/N$ limit | coefficient from (12), before $o(1)$ |
|---|---|---|---|---|
| 2 | $.494$ | $2.021$ | $.998374$ | $1.805786$ |
| 4 | $.315$ | $3.170$ | $.99855$ | $1.85595$ |

Indeed
\[
 dA(8)+A(30)B(8)^{d+1}>d+1-c>dA(8),
 \qquad
 1.5+\alpha\big(d+1-c-(.34d+.04)/2\big)
\]
gives the check and the coefficient. The middle inequality shows why recovering savings on the parents matters at these cuts with these weights. There is room for the selected gates at the claimed thresholds since $1-c\alpha+(d+1)\alpha$ is smaller than each respective coefficient. A smaller description without room cannot satisfy that row's premise.

These classes strictly relax disjoint pairs with at most $p$ dependencies **at their own fixed cut and number of sites**. Assign one parent per pair and fill the list from singles. They include disjoint forks of $d$ leaves per parent and even adding one incidence from each parent to a neighbor's leaf in a cycle, keeping all $dp$ leaves. With only parent-to-leaf edges each incidence costs one in the parent sum, regardless of other parents of that leaf. The direct all-selected dependence of unselected gates above makes these strict separations at the stated cuts. The larger rows require more designated sites than 29A's $.90N$ row. They do not give $1.85595$ under just that old numerical assumption.

**Why change the number of sites?** At the old $.90N$ sites and fixed cut, (10) with the full $2(j-e)$ label allowance and just this cost cannot yield $1.8N$. The charge dominates ordinary four-letter Hamming weight. Greedily take a word and remove all words within cost $b$. Every deletion has at most $\sum_{i\le b}\binom ei3^i$ words by translation invariance. At $b=\lfloor.66e\rfloor$ this is at most $2^{e(H_2(.66)+.66\log 3)}$ by weighting with the binomial distribution at $.66$. The exponent per letter is below $1.98$, since $50^{50}3^{33}<2^{99}33^{33}17^{17}$. Thus $\log A_W(b)\ge.02e$ even in the single-site case. Substituting the **true optimum** in the resulting code bound on $s$ could give at most $1.5+.9(.34-.01)=1.797$ to leading order. Smaller distances cannot help at this fixed cut. This limits the inequality by itself, leaving extra constraints on realizable codes open.

**Comparison near two.** With $\lfloor.03N\rfloor$ arbitrary parents first and $\lfloor1.85N\rfloor$ leaves reading them freely, simply pay all the parents into the prefix. For the leaves alone use weight 7 and $b=\lfloor.52e\rfloor$ for their count $e$. Since $A(7)>.48$, (12) gives $1.5+1.85(.48-.41/2)=2.00875$ to leading order. Here the cut *before* the parents must be at $N-k-b-\lfloor.03N\rfloor$, positive eventually. This comparison uses a much larger bank and needs no new parent charge. It illustrates the strength of the extra hypothesis.

### 3.4. Why a complementary case is still needed

There is a deterministic test that disables (9) even when it is used with arbitrary labels and actual pairs. Suppose the first $L$ products have a predecessor edge at every step. Suppose a later bank has injective actual operand words, and every nonzero combination of the two slots at each bank gate has a direct coefficient on some prefix product at index at least $L_0$, with $L_0\le L$. For every pair of distinct inputs there is a changed bank pair. Its simultaneous control reaches an index at least $L_0$ and its ancestor closure marks **all** products from $t+1$ through $L_0$ when $t<L_0$. Thus
\[
                    t+c(w)\ge L_0 .
\]
If $L_0>N-k$ this rules out a successful pair at **every** eligible cut. In particular a better code estimate for the same charge cannot force such a pair. The injectivity also precludes a slot rank below $N$ at $t=N-k$.

For an explicit family at exactly $3N/2$, take even $N$ and let $e_o,e_e$ be the two repeated masks on odd and even coordinates. Use $N$ products with predecessor edges, choosing all raw slopes orthogonal to both masks. All prefix values are invariant under the span of the masks by induction. Form $P_0,P_1$ as two prefix combinations whose columns on the last two products form the identity. At the next $N/2$ gates use the successive raw pairs with $P_0,P_1$ added. The slot map is
\[
                  x\longmapsto x+P_0(x)e_o+P_1(x)e_e .
\]
It is an involution and the full raw operand rank is $N$. We can take $L_0=N-1$ and $k\ge2$. At the old early cuts the only possible prefix-only gate in the suffix is the first. Later chain gates depend on the predecessor, and the last bank has the two independent final pivots. This is a concrete obstruction to this charge, with a highly structured symmetry. It gives no scalar disperser claim.

For the actual **27A §3** dense sampler there is a stronger simultaneous check. At fixed small positive slack the initial triangular bank has $L=\lceil(1+\eta)N\rceil$ products and we first prescribe predecessor edges as allowed there. The later compression has $h=\lfloor\eta N\rfloor$ independent random rows on the enlarged bank. The projection of those rows to the original columns $N+1,\ldots,L$ has rank $\Omega(N)$ with high probability. For instance the first $\lfloor h/2\rfloor$ rows fail independence there with probability at most $2^{\lfloor h/2\rfloor-(L-N)}$. Conditional on this rank, at each coding gate every one of the three nonzero slot combinations misses that tail with probability at most $2^{-\Omega(N)}$. Union bound over the positions and combinations. The coding operands are injective on formal raw and compressed words with high probability, since for $b_c=\lceil(1/2+2\eta)N\rceil$ pairs the kernel failure probability is at most $2^{N+h-2b_c}$. In particular actual words are injective. Thus $L_0=N+1$ works, including for label choices made after seeing the whole program.

For the specific matched-cut failure also inspect growth gates before coding. Their masks include the original triangular bank with fresh random coefficients, so missing the same tail costs $2^{-\Omega(N)}$. Later pattern gates and the first products of terminal triples have the compressed bank available. Independent fresh combinations still have tail rank $\Omega(N)$ on formal columns, and final multiplications directly use a preceding suffix product. Hence at the early cuts there is only the first prefix-only source with high probability. The linear-algebra test uses formal coefficient rows, without assuming semantic independence of computed products. These events can hold together with 27A's fixed-slack properties by intersection, with the constants chosen there. For a sequence of slacks tending to zero take a sufficiently slow diagonal. This does not give a claim at every fixed logarithmic multiplier for vanishing slack.

The change obstruction also holds without prescribing any triangular edges in that sampler. For positions $i<j$ the probability of no two-edge path from $i$ to $j$ is $(7/16)^{j-i-1}$. Each intermediate position uses two disjoint mask columns with edge probability $3/4$ each, independently across the intermediates. By union bound all gaps of at least $4\lceil\log N\rceil+2$ have such paths with high probability. Use the last half of the excess triangular columns in the compression argument, retaining linear rank. Every changed coding control then forces all unpinned triangular positions through $N$ by two-edge paths. At a given early cut only $O(\log N)$ initial suffix positions could now be prefix-only, still insufficient for the matched hypotheses.

The dividing condition is the cost of making the **simultaneous controls** affine. Formula (9) is exact for the stated closure rule. Small descendant ranks permit many saved gates in (11), while a single nonzero control reaching a long mandatory chain can exhaust the whole budget. Intermediate graphs need the quantitative test. There is no assertion that this closure is the cheapest way to make the final derivative constant. In particular the high-density examples show why failure of a matching need not cause the complementary rank drop. No such description is shown to compute the specified P family.


## 4. Reproduction and finite scope

Run from the worktree root.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -W error -B rhofloor/sketches/blueprints/seam_30a_multi_ref_syntax_subset_transform_and_mc_past_1p75n/probe_seam30a.py)
~~~

The script uses fixed local generator seeds, integers and exact fractions. Explicit runtime checks guard optimization, warnings, bytecode, affinity, niceness and address space. The final run returned zero with empty standard error. Tables for the independent exhaustive oracles are audit costs. The two streaming routines take value callbacks and do not use those tables in the 21-gate summations.

* **Transforms.** The cut sweep agrees with direct evaluation on 126 programs. The paired product varies on 107, is constant on 19, and 84 have a gap with both widths positive. There are 62 cases of deficient raw rank. A 21-gate program on 20 inputs with a 10-gate prefix has mean $2115/262144$ by the sweep and a separate bit-sliced evaluation of all inputs. The maximum propagation rank is six. Another basis-cycling example has minimum table width 20. The signed block test covers 30 restricted and 10 free cases, all varying. Peeling on all pairs of affine forms on three bits and both offsets gives 1,792 proper, 128 empty and 128 whole branches. The two streaming transforms agree with direct summation on 64 varying and six constant cases.
* **Coupled example.** For $n=4,m=3$ all 512 error responses are evaluated on all 512 inputs and transformed, giving 28 nonzero groups and clean mean $41/64$. At $n=10,m=8$ the odd masks in order are $(1,2,1,8,2,13,88,127,241)$ and the rows of $L$ are $(304,922,310,888,11,205,680,960,795,218)$, using low bit first. The script checks 1,000 faulty runs against the displaced core, and the clean means by direct summation. They give $A=2577/4096$, $P=6477/16384$, $H(0)=16785/32768$. Applying the old selector calculation would give $33217/65536$. The main-code projection rank sum minus $n$ is at least four on all 24,310 unordered balanced splits. At $q=3$ there are 32 certified full-rank frequencies and four certified quotient rows, one with multiple such terms and two exhibiting cancellation. All 256 sign choices per certified row survive. The local joint matrices have full rational rank at widths one through five.
* **Trusted verification.** All path subset masks through length seven and all Boolean clause patterns are checked. Fifty hybrid DAG tests have 49 nonzero XOR roots and one zero root. All 250 single-point mutations of proposed local differences are caught. For (6) take $B=3,D_0=1$ to exercise a nonlinear permutation even at small width. On the 4,096 seeds the four pattern counts in binary order are $1296,1008,1008,784$. All tag output marginals agree under the cheat, whose mean charge is $7/32$. The script checks the gated trace restriction, the explicit error construction at every $q+h\le B$, and the character bound by maximizing independently on every projection fiber for all 67 subspaces on four bits and all 16 offsets. Of these 1,072 tests, 1,040 have proper nonzero projection. The two cell models each have 180 nontrivial events, with positive excess in 41 and 37 respectively.
* **Charging.** The 64 ordered three-gate dependency masks give seven cost histograms. In increasing cost order the fork has counts $(1,5,23,35)$ and one full triangle has $(1,4,15,44)$. The probe checks (9) by separate ancestor traversal, (11) by direct matrix sums, and finite convolution certificates on the triple masks, the pair cases and a shared-child instance. For the finite certificates a positive test on a radius-one ball uses the minimum ratio $Tg/g$ on its support as eigenvalue lower bound. Both the coefficient signs and strict constant term are checked by exact transforms. Direct pinning tests include 3,172 collisions with changed selected data and four with identical data, 1,470 extra pins and 1,657 skipped selected positions. Pin counts are upper budgets, independent of linear redundancies. Greedy codes on up to five sites and the asymptotic entropy and clock comparisons are checked separately.
* **All cuts.** The exact-density example has 15 products on ten inputs. A second selected example on eight bits has ten triangular gates, one growth gate, two compression rows, six coding gates, one pattern gate and a terminal triple costing two products. It was trial 951 of the stated deterministic generator. Both tests require all four patterns at every gate and injectivity of the coding slots. For $k=2$ they find just one prefix-only source at every eligible cut. All three changes per coding slot at each cut give 135 and 126 individual closure certificates respectively. A union of changes cannot remove a forced mark in (9). The small examples certify these wiring statements only.

The three unresolved extensions are a scalar algorithm for dense raw bypasses, coverage for algebraic reference checks under an unrestricted size hypothesis, and a scalar lower-bound argument surviving the mandatory ancestor chains. None of the results separates P from NP.
