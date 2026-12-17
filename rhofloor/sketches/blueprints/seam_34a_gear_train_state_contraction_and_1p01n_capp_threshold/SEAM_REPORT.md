# Seam 34A · Hidden states and the cost of a translated pair

Stage 1 mathematics for review. [Exact arithmetic probe](probe_seam34a.py). Base commit `8e930a5776e0155a9e57bab58bb0bee205bf45de`. Separate inputs are Seam 30B §2 (cubic layout), Seam 32A §3 (escape and moments) and Seam 33A §§1, 2.4, 3 (block certification, triangle sums and the modular example). Local predecessors are [24A §1](../seam_24a_paired_mc_past_1p5n_and_low_corr_pcp/SEAM_REPORT.md) and [26A §3](../seam_26a_wide_bypass_mc_propagation_paired_and_global_signed_pcp/SEAM_REPORT.md). No priority claim.

## What changes

All times below are deterministic. An exponent $w$ means $O^*(2^w)$ bit operations with polynomial overhead in the explicit dimensions and description. Space can be exponential.

| Output or test | Result |
|---|---|
| Single sign, arbitrary $s$ free-XOR products | Exact exponent $23242s/28433$. Beats raw enumeration through $s=1.223N$, including constant or logarithmic padding. |
| Cyclic system of $s$ product equations with affine constraints and affine sign | Exact exponent $18193s/20000$. |
| Translated pair with arbitrary constant changes, $s$ products per original circuit | Exact exponent **$399797s/400000$**. The reciprocal is strictly between $1.0005077$ and $1.0005078$, up from the Track 119 value just above $1.00030074$. |
| Translated pair of multiplicative depth at most two with common readout masks | At most $2s/3$. |
| Single or pair with bounded path-width of the local linear spaces | Automatic polynomial-time recognition and exact count, even with the order hidden. |
| Single or pair on the new example at exactly $1.01N$ | Both exact below the raw exponent. For the pair an automatic sharing pass followed by the new single bound suffices. |
| Pair with $s$ **total** binary gates | At most $(.357+o(1))(s+1)$, using the separate cubic layout lemma with an order-finding step. |
| Unrestricted pair at $1.01N$, or unrestricted single at $1.5N$ | Open here. There is no inference of pseudorandomness or a hardness threshold from the examples. |

The single bound of 24A already sufficed at $1.01N$. The material change in the paired proof is to **remove many columns at once** when they affect the rest through few linear combinations. The complementary case certifies two disjoint independent column sets covering almost all the live positions. They improve a negative moment. One can use this alternative inside each test history without prepaying for any of the choices in other histories.

Write $x$ for uniform independent bits. A product site has two affine operands on $x$ and earlier product values, over the squarefree Boolean ring. There is one affine output. Expand free XORs through the graph, keeping one name per physical multiplication. A linear rebasing of the input and arbitrary networks of affine encodings and decodings of existing wires require no truth tables. Product counts throughout are description costs. Put $\chi(y)=(-1)^y$. A sign sum $S$ on $n$ free bits gives bit probability $(1-2^{-n}S)/2$. For a nonzero translation use a basis with the translation as a first column, so the two evaluations are $t=0,1$ on a common $n=N-1$ bit section. The zero translation has disagreement zero. The paired algorithms also allow common linear maps of a uniform seed with separate offsets in every operand and separate affine readouts.

## 1. Find the state before trying to explain the output

### 1.1. A basis-invariant detector with a search algorithm

Introduce formal independent coordinates for the raw bits and every product output. Attach to each multiplication the table $[Z=UV]$ on its three affine rows. In a pair, give each copy its own product coordinates and group the two tables of a site. Add one table for the output sign or the sign of the XOR. Each site has a homogeneous row space $V_i$ of dimension at most six. Take any order of sites, including orders violating causality. At a gap put
\[
 P=\sum_{\rm left} V_i,\quad S=\sum_{\rm right}V_i,\qquad I=P\cap S .
\]
The exponent for a full table sweep is the maximum $\dim I$. This is invariant under simultaneous invertible changes of the ambient coordinates, including dense linear recodings of trace variables. Constants are kept in the tables. Invertible local changes of table arguments preserve the spaces too. A syntactic XOR circuit can just be flattened as above. Genuine alterations to which quantities enter the multipliers may change the answer and the width.

For each functional on $I$ store the sum of the processed weights over all extending functionals on $P$. Start with one. On adding $V$, extend the label to $I+V$ in at most $2^6$ ways, evaluate the site and restrict to the new intersection. This works since $P\cap V\subseteq I$ and $(P+V)\cap S'\subseteq I+V$ where $S=V+S'$. Each old functional and compatible extension glue uniquely on $P+V$. Multiply at the end by $2^{D-\dim\sum V_i}$ for ambient dimension $D$. Triangularity gives one valid assignment of trace coordinates per seed. Nonlinear table evaluations and addition of all prefixes with the same interface are essential here. Independent components have zero interface when concatenated. Their scalar sums multiply with the single global unused-dimension correction.

An order is checkable in polynomial time. For **discovery**, apply [Jeong, Kim and Oum, Theorem 6.3, PDF p. 5](https://arxiv.org/pdf/1507.02184#page=5) to precisely these subspaces over the fixed field of two elements. It finds a width-$k$ order or certifies failure in $O(f(k)q^3+D m^2)$ time for $q$ sites and $m$ spanning vectors. Thus for every fixed $k$ this is a polynomial algorithm even on shuffled sites. The finite reference instead minimizes by subsets, setting the cost of $A$ to the maximum of its intersection dimension and the minimum cost after deleting one element, with empty cost zero. This exponential search is only for small tests. For a growing parameter, charge the actual search, or use any supplied orders. For example a given order of width $N-\omega(\log N)$ already suffices. There is no general claim that an arbitrary semantic small automaton must have such a layout in every implementation.

### 1.2. Two previous stress cases

In 33A (10) use the path order, then the two corrections if not done locally, the selector, the modular computation in digit order and the final operations. Write $A=X+Y$ and use coordinates $(A,X,R,t,h,u,v,w)$. Put $t$ among the global bits or fix it on each side. Across a path boundary it suffices to expose the shared first five $A$ bits, the current path endpoint, $t,h,u,v,w$, and the running prefix contributions to each of the two edge sums, the correction parities and the path parities on both copies. These are a constant number of linear forms. More formally, the prefix uses only processed coordinates and global bits. Project the suffix rows onto those coordinates. The projections are generated by the listed forms, since the other path vertices are private to the future. In the modular phase add the current digit, the two running indicators $p,q$ on each side, and the earlier selector and readout contributions. Inside a simultaneous update include the old and new indicators. Future rows use processed digits and products only through those forms, by substitution of the recurrence. This gives bounded width independently of the number of digits. It recovers the scalar without identifying the meaning of the three reachable residues. The 600-input sweep on the two copies **without** fixing $t$ has width 11 and disagreement $33/128$.

32A version B is a different case. Its two raw banks can each span the section at the compulsory gap. Instead test the actual internal difference coefficients of consecutive blocks, after flattening all XORs. A complete reference for this second test is as follows. On a formal prefix of output differences $d$, compute operand changes $\alpha,\beta$ from previous $d$ and constant changes. Append zero when both vanish, otherwise an independent fair bit. Call the former step inactive. At fixed $d$, if $U,V$ are side-zero operands then on active rows impose
\[
 d_i=\beta U+\alpha V+\alpha\beta,\qquad
 Z_i=d_i U\ (\alpha=1),\quad Z_i=d_i V\ (\alpha=0).                 \tag{1}
\]
Use only the indicated equation for $Z_i$. Expansion and multiplication by the selected operand prove equivalence to both products. Inactive rows keep one product. The resulting equations may have cycles. With $u$ inactives the word has probability $2^{u-s}$ and costs at most $2^{.90965u}$ by §2. Thus the total is bounded by $2^s\mathbb E z^u$ for $z=.941$.

For each candidate block of $b$ products compute the largest local moment over all $2^{2b}$ incoming offsets by this formal process. The test costs $O^*(8^b)$ and accepts when the maximum is at most $\rho^b$ for $\rho=.9855$. Disjoint passing blocks covering $q$ rows give exponent $s-.021q$ by conditional expectation and $\rho^{1000}2^{21}<1$. Choose intervals by prefix maximization, charging the tests too. This is basis independent on raw coordinates, including the choice of transversal. It uses the normalized product graph and a trial order, so the interval test has a different invariance guarantee from the subspace search.

To recall why the test applies, in a random strictly triangular two-mask block let $K=10000$, $H=100\cdot2^K$, $r=(3+z)/4$. Run $K$ independent paths for one offset on the same wiring. Multiply the accumulated discounts by $H^{K-\operatorname{rank}(\text{past words})}$. For a basis of $D$ past words the new row pairs are independent uniform, giving expected multiplier $r^D$. Given these evaluations and the basis bits, if $j$ of the other $m=K-D$ paths are active the probability of no rank increase is at most $2^{-j}$. For $m>0$ their conditional multiplier is bounded by $z^{m-j}(2^{-j}+H^{-1})\le z^m+H^{-1}\le r^m$. The last step uses $(r-z)r^{m-1}>H^{-1}$. For $m=0$ it is one. Markov and a union bound give failure at most
\[
                     H^K\big[4(r/\rho)^K\big]^b .
\]
The bracket is less than one. In 32A B the dense run has $q/N\to .50868$. Three almost equal blocks have negligible failure probability and tests below exponent $.6N+O(1)$. Searching all intervals up to $N/5$ finds at least that coverage on success. This yields the inherited $1.01-.021(.50868)=.99931772$ limiting bound on that subclass, with no blueprint passed to the solver. It does not certify every member of B. The exact pair method in §3 works on failed tests with a weaker clock.

### 1.3. What can actually be pruned

A pure product of affine controls is one on an inconsistent system's empty set or on a flat of mass $2^{-r}$ where $r$ is their homogeneous rank. The same upper bound applies with any extra conjuncts. Replacing several such products by zero changes any downstream bit on mass at most the sum of their bounds, evaluated on the original graph by the first changed gate. For a pair include both endpoints. Accept this certificate only when the sum is at most $1/6$. For instance two rank-four chains pass and three need more information. The repeated update $z\gets z x_1$ from $x_1$ stays balanced. Even with fresh bits, $z\gets y_i+x_i z$ is balanced after every step by the fresh $y_i$. A depth criterion alone is false.

There is a separate uniform depth-two result. If $m$ sites use only raw forms and the other $s-m$ use only raw forms and that bank, the first differences are affine. Pin a basis of the operand changes at the second layer, of rank at most $\min(m,2(s-m))$. On each branch the output XOR is quadratic by the first identity in (1), including the case of different final masks on the first bank. Here the final masks on **second** products must coincide, as they do on a translation. Sum quadratically. The worst exponent is $2s/3$. This proof does not extrapolate to all constant depths.


## 2. Improve the scalar and cyclic counters

### 2.1. Create three groups by linear algebra

Suppose a sum on $k$ bits has an arbitrary quadratic sign and a product of tables, each on $h=1$ or each on $h=2$ affine arguments. Let $M$ count the arguments, so there are $M/h$ tables. We have an enumeration alternative costing
\[
              k-c(k-M/3)_+ + O(1), \qquad c=12/125,               \tag{2}
\]
when $k\le M$. In applications needing $k>M$, first integrate along the common kernel of all the arguments, as described below.

For $k>M/3$ choose $j=\lfloor(k-M/3)/2\rfloor$, decreasing it by at most two if needed. Split tables into three lists with argument capacities $k-j,k-2j,k-3j$, rounded down to multiples of $h$. The unrounded capacities sum to $3k-6j\ge M$ and $3j\le k$. Decreasing $j$ by one recovers the losses from rounding, or use direct enumeration at $j=0$. In order, choose $j$ directions killed by each list independent modulo all previously chosen directions. Its kernel dimension is at least $ij$ for list $i=1,2,3$. No independence hypothesis on the input rows is needed. Complete to a basis. For fixed remaining $k-3j$ bits, every table omits one group. Distribute the quadratic phase monomials among group pairs too. The sum is $\operatorname{tr}(ABC)$ for three matrices of side $2^j$. The seven-product recursion implemented in the probe takes $O^*(7^j)$ including the last inner product, and $7^{125}<2^{351}$. This proves (2). A crucial point is the deliberately unequal list sizes. Independent large kernels need not be handed to the algorithm.

The polynomial operation behind this and later steps is Gaussian summation. Solve affine tests, retaining all multiplicities. For internal bits $a,b$, sum a cross term by
$\sum_{a,b}\chi(ab+aU+bV+W)=2\chi(UV+W)$
with $U,V$ affine and the rest $W$ quadratic, all independent of $a,b$. Isolated bits give twice a zero test. With external parameters this produces zero or a scalar times affine tests and a quadratic sign. Equivalently, put the polar form on the internal space into symplectic pairs and a radical first. This also eliminates the common kernel when the number of arguments is small.

### 2.2. Use (2) at both endgames

Here are the full budgets so the improvement over 24A can be checked independently. Use
\[
 (a,b,x,v)=(11528,3281,8433,4508)/20000,\quad
 p=2777/4000,\quad d=317/800 .
\]
For $j=2,3$ let $w_j(0)=j,w_j(1)=1$. On $m$ unary weights and $k$ variables with arbitrary quadratic sign use (2) or the following recursion. For five weights of the same type put $y_6=\sum_{i=1}^5 y_i$ and $Q=\sum_{i<l\le6}y_i y_l$. Then
\[
 \prod_{i=1}^5w_j(y_i)=
 w_j(1+y_6)\left((j^3+j)/2+(j-j^3)\chi(Q)/2\right)
 +(j^4-1)[y_1=\cdots=y_5]\chi(y_1)w_j(y_1).
\]
The six possible weights of the first five bits verify it. Each of three calls consumes four factors net. Pin at most eight at the end. This costs at most $dm+O(1)$ since $3^{200}<2^{317}$. The cheaper bound fits $ak+bm$ up to constant overhead. Indeed with $k/m=t$ the intersection is $t=(d-c/3)/(1-c)>1/3$, where $d\le at+b$, and $a<1-c$. For $k>m$ just use the recursion.

Add binary factors $f(l,z)$ with rows $(2,0),(1,1)$. The same $ak+bm$ works with $m$ counting all remaining factors. Split independent arguments at $l=z=0$ or $l=1$, losing $2a+b$ or $a+b$. Constant $l$ simplifies directly. A dependent second argument at variable $l$ forces $l=1$ or gives $w_2(l)$. The normalized child sum is below one by the checks below.

Next take $m$ triples $(Z_i,A_i,B_i)$ of affine forms on $k_0$ free bits with an affine sign $\chi(L)$. Expand each $[Z=AB]$ in characters at $(l,u,w)$ with coefficients $F(l,u,w)/4$ where
\[
 F(0,u,w)=2[u=w=0],\qquad F(1,u,w)=\chi(uw).
\]
This follows by summing four graph points. The original sum is $2^{k_0-2m}$ times the sum of products of $F$ with the sign from constants, over the solutions of
\[
             \bar L+\sum_i (l_i\bar Z_i+u_i\bar A_i+w_i\bar B_i)=0 .
\]
Bars drop constants. If consistent, dimension is $3m-D$ for joint homogeneous triple rank $D$.

At a recursion node with $m'$ undecided triples, $h$ transferred quadratic terms and $k$ variable bits, budget
\[
                     xk+(a-x)(m'+h)+bm' .
\]
Constant $l=0$ requires both other bits zero with factor two. A fixed one transfers $uw$ to the phase. If the zero triple is impossible force one. On rank three branch to the zero triple or $l=1$, with losses $2x+a+b$ or $x+b$. On rank one or two with zero attainable and $l$ variable, the absolute factor is respectively $w_2(l)$ or $f(l,z)$ for an independent second coordinate. The sign on the support is linear since $lz=z$ there.

At this endgame let $t$ be the joint rank of the $e\le2m'$ remaining arguments. The unsigned factors can be handled on at most $\min(k,m'+h)$ variables. Indeed keep the variables, expose the arguments and sum out the old variables, or Fourier-expand the factors and sum out the old variables. The latter two dimensions are at most $t$ and $e-t+2h$. For the last, the normalized transforms of $w_2,f$ are $w_3/2,f^{\mathsf T}/2$ respectively. The polar rank of the phase is at most $2h$. Matching on its radical imposes at least $t-2h$ independent tests on frequencies since restriction loses at most the radical's codimension in rank. Gaussian summation finishes the reduction. The binary budget fits since $a\min(k,m'+h)\le xk+(a-x)(m'+h)$. This proves the initial dual bound
\[
                  (a+b+2x)m-xD.                                    \tag{3}
\]

For a single program $D=m+r$ by eliminating the trace columns, where $r$ is the raw operand rank. If the raw output term is outside that span the sign cancels by translation. Otherwise enumerate the raw image with fiber multiplicity or use (3), obtaining
\[
        \min\{r,(a+b+x)m-xr\}\le\frac{23242}{28433}m.                \tag{4}
\]
In particular the saving at $1.223N$ is positive even though the earlier coefficient $23210/28371$ times $1.223$ exceeds one.

For the general cyclic problem first solve all affine side conditions and split the affine sign into its levels. At $D\ge1.599m$ use (3). Below that use primal budget $vD+(1-2v)m$. A full-rank triple splits into $A=Z=0$ or $A=1,Z=B$. Rank drops by at least two before deleting this equation, paying a bit. At smaller ranks inspect the image. Zero, one, two or all accepted points give failure, affine tests or deletion. Three out of four forbids one pair and can be complemented to $AB=0$. Iterate until only such pairs remain. For $j$ pairs of joint rank $r$ one bound is $pr$ by splitting $A=0$ or $A=1,B=0$ with drops one and two. A second expands local Fourier coefficients $(3,1,1,-1)/4$, leaving $2j-r$ frequencies after orthogonality. Apply (2) with $M=2j$ to these binary weights, with all constants charged to a linear phase. The two bounds meet at $r/j=(2-4c/3)/(1-c+p)<4/3$. There $pr\le vr+(1-2v)j$ and the slopes suffice elsewhere. Both root budgets at the dispatch ratio are below $18193m/20000$ for $m>0$. The zero case is direct.

Integer certificates for $2^{-a},2^{-x},2^{-p}$ from above are $A,X,P=(670635148,746570289,618030525)/10^9$. Check by clearing powers, then
\[
 (A+A^2)^{20000}<2^{3281},\quad (X+X^2 A)^{20000}<2^{3281},\quad
 P+P^2<1 .
\]
All recursive arithmetic has polynomial bit length. There are polynomially many layers of dyadic normalizations along a branch, polynomial-degree products of small integer factors, and at most exponentially many terms with polynomial-length exponents. The matrix products introduce polynomially many bits of growth under the same accounting. They are the reason for the changed space guarantee.

### 2.3. Total binary gates, including order discovery

Here alone $s$ counts every binary gate. Trim to the cone and use $u$ independent input nodes. A literal or constant is immediate. For $s'$ remaining gates represent every wire by the ordered pair of its two bits. Input tables of degree one allow the two pairs consistent with the shift. Use one graph table per gate, with the last binary table weighted by the output XOR sign. A value used $j$ times needs $j-1$ trivalent copy tensors. Thus the number of copies is $s'+1-u$ by the $2s'$ incidences. The connected network has $u$ leaves and $2s'-u$ trivalent vertices, with the output of degree two. Twice its number of edges minus twice its number of vertices is $2(s'-u)$. Stripping leaves and suppressing degree two preserve this count while the core survives, so a cubic core has $b=2(s'-u)$ vertices. Trees and simple cycles with trees need only logarithmic width. Expand core edges as paths after their earlier endpoint, loops locally, and insert attached trees by recursive centroids. At most three extra pending edges per level suffice.

The separate 30B §2 lemma gives edge cutwidth $.13880b+o(b)$ on cubic multigraphs. Since it is stated existentially, here are details making its use uniform. We use its proof's stronger intermediate facts. At every fixed tolerance it uses a fixed walk radius, a finite threshold grid including zero, and bounded sums of local charges at grid points, including the two switching charges and counts of vertices between successive thresholds. More precisely each **summand** is bounded and local. Expected charges and interval masses meet the desired bounds with arbitrarily small linear slack. Deviations $o(b)$ suffice, and the deterministic sweep, cover switch and interpolation of 30B §2.1 are polynomial given the levels.

Fix such parameters. Replace the independent normals by independent uniform finite binary strings per vertex and the threshold labeling by a finite local table. This is possible to any fixed accuracy for each summand. At fixed radius there are only finitely many ordered rooted neighborhoods of the required radius. Couple a dyadic quantile approximation to each normal and let precision grow. Each of the finitely many tested linear forms converges almost surely, with zero probability of a threshold equality since the one-point labels are nondegenerate. Use just the interval of the label, breaking ties by vertex order inside each interval. Counts between thresholds pay for that interpolation. The tables themselves may be specified by finite search as explained next.

For fixed tables the expectation and variance of every charge or interval count are computable under partially fixed vertex strings by enumerating the union of two constant-size neighborhoods for each pair of summands. Initially each variance is $O(b)$ by independence beyond constant distance. Fix strings in turn to minimize the conditional expectation of the sum of squared deviations **from the initial means**. This gives all deviations $O(\sqrt b)$ for fixed parameters by exact rational calculations. To avoid any effectiveness requirement on limiting constants, dovetail all finite choices of radius, string length, grid levels and local tables, trying a growing prefix of encodings, for example bit length at most $\lfloor\log\log\log(b+16)\rfloor$, with each trial capped at $b^6$ elementary steps. Use explicit neighborhood tables and straightforward enumeration with precomputed local dependencies, costing $O_{\rm fixed}(b^3\operatorname{polylog} b)$ for the conditional expectations. Always check the actual returned order and retain the best, with a trivial order available. Every fixed tolerance eventually has a successful trial. This derives the asymptotic width without a uniform Gaussian oracle or an exponential layout search.

At each crossing edge store one of four values. The cost exponent is at most
\[
 \min\{u,.5552(s'-u)+o(s')\}\le
 \frac{.5552}{1+.5552}s'+o(s')<.357s'+o(s').
\]
This handles every fixed ratio below $(1+.5552)/.5552$, including $2.79$. The claim uses a pair on the actual independent inputs. Arbitrary affine bypasses cannot be counted as zero wires here.


## 3. Escalate to all translated pairs

### 3.1. Expose only one successful change

We use the test tree of 26A §3.3 with different leaf algorithms. A row is a linear functional of previous trace differences $d$. Maintain the independent fresh tests $Rd=w$ and the indices $I$ of inactive positions. Known rows lie in the span of $R$ and their unit vectors $e_i$, $i\in I$. Each inactive coordinate has value zero. At quotient rank below two put a known change first by a swap or the identity $UV=(U+V+1)V$ in both copies. Test the first change. On a one leave the second unread. On a zero test the second, swapping it to the front on success. Two zeros record an inactive gate. Answer known tests directly, otherwise branch and append the fresh row to $R$. Make choices deterministic. Write $f$ for the number of fresh tests, $u=|I|$, and $b$ for the number of active positions with both rows known at the end of their local tests.

In the formal process of §1.2 the processed word is uniform conditional on the history on the flat given by these tests and inactive zeros. Conditioning a fresh row halves a flat. A new coordinate is fair or fixed as prescribed, and the inactive unit increases rank since all prior tests are supported earlier. Thus history mass is $2^{-f}$, and final difference dimension $s-f-u$. This describes the enumeration costs and makes no assumption on the physical distribution of differences.

The first option at a leaf enumerates those $d$ and applies (1) and the cyclic counter. Its exponent is
\[
                    H=s-f-\delta u,\qquad \delta=1807/20000.       \tag{5}
\]
For two other options introduce $f$ variables $y=Rz^0$ and replace known slot rows by combinations of $y$ and previous inactive values, adding the known changes on side one. At inactive positions both operands agree and are now raw affine after earlier substitutions. Pin one common operand and substitute its value times the other, imposing the affine pin. At most $2^u$ pin words occur. After moving these removed columns to the raw side we have $m=s-u$ positions of the form
\[
 z_i^\kappa=(A_i+\kappa)(B_i+\kappa\beta_i+E_i z^\kappa),\quad
 Rz^0=Y(x),\quad R(z^0+z^1)=w .                                    \tag{6}
\]
Here $x$ includes $y$ and the affine side constraints, $A_i,B_i,Y$ are raw affine, $\beta_i$ constant, $E$ strictly lower triangular and $R$ denotes the remaining columns. Its rank is still $f$ by joint independence with the inactive units. At least $b$ rows of $E$ are zero. Write $\ell$ for its number of nonzero rows and call their indices live. There is an affine raw phase and separate trace masks $c^0,c^1$. All replacements are justified by the checks in (6) on a solution. Conversely a real pair supplies its unique history, $y$, pins and trace. The coefficient matrices $E,R$ need not depend on the pin values. Use just the substitutions above, without eliminating extra trace terms opportunistically.

### 3.2. Remove a whole set of columns through their image

Let $C$ stack $E$ and $R$. Choose any subset $K$ of the live indices, write $J$ for its complement in all $m$ indices, and put $r=\operatorname{rank} C_K$. Factor $C_K=GH$ with $H$ onto $r$ bits and $G$ injective. Here $H$ denotes a matrix locally. Use $G_E,G_R$ for its partner's two row blocks. The key bound per pin word is
\[
                        m-f-(|K|-2r).                               \tag{7}
\]
In particular there is no separate charge of $f$ for checking the common trace image.

Enumerate $(d_J,h)$ with $R_Jd_J+G_R h=w$. These pairs form an affine space of dimension $|J|+r-f$ since $H$ is onto and $R$ has rank $f$. Think of $h=Hd_K$. In the following sum treat $y'=Hz_K^0$ as **free variables**. Then the second-slot changes
\[
                    \beta+E_J d_J+G_E h
\]
are constants. On $J$ use (1) with first change one, so $z_i^0=d_i A_i$ is affine and its consistency test is affine. In every side-zero second operand substitute $E_J z_J^0+G_Ey'$ for propagation. On $K$ this gives affine $V_i$ and
\[
                 z_i^0=A_iV_i,\qquad d_i=V_i+(1+A_i)\Delta V_i .
\]
Thus $d_K$ is affine. Impose $Hd_K=h$ and $R_Jz_J^0+G_R y'=Y$ affinely. The remaining $r$ equations $Hz_K^0=y'$ are quadratic. Insert their $2^r$ characters. Each term, including the readout, is a quadratic sign with affine tests and is summed in polynomial time. On a solution all projected contributions are exact on both sides, so the original recurrences hold. Conversely there is just one extension of any trace to the image variables. This proves (7). The two payments for $r$ are the difference image and the character for the common image. Enumerating the common image separately as well would lose the bound.

### 3.3. A certificate covering the other columns

Use two disjoint independent sets of live columns of $C$, maximizing their total size. In polynomial time one can obtain such sets $I_1,I_2$ **and** a set $K$ satisfying
\[
          D=\ell-|I_1|-|I_2|=|K|-2\operatorname{rank}C_K\ge0 .        \tag{8}
\]
For completeness start with empty sets. From each unassigned index search by breadth first paths. For a color $j$ not containing the current index, stop successfully if its vector can be added independently to $I_j$. Otherwise point to each member of the unique support expressing it in $I_j$. Use a shortest successful path to insert each index in the chosen color, displacing the next, and add the last at the end. Within any color the coefficient matrix of the incoming dependent vectors on the displaced old members is triangular with unit diagonal in path order. An edge to a later displaced member would shorten the path. The terminal independent vector, if in this color, stays outside the old span. Thus the update preserves independence and increases coverage by one. If no path succeeds, let $K$ be the reachable vertices. For each color every reachable vector lies in the span of $K\cap I_j$, by the failed stopping test and closure under edges. Both intersections therefore have size $\operatorname{rank} C_K$. Every unassigned index belongs to $K$, proving (8). No two independent sets can cover more by that same rank bound. Empty colors and zero columns are allowed.

Apply (7) on this $K$ and include pins for a second whole-leaf exponent
\[
                               J_*=s-f-D .                          \tag{9}
\]
The next option gains when $D$ is small.

### 3.4. Two moments of a reverse scan

Insert character bits $a,h$ on the first and second checks in (6), with normalization $2^{-2f}$ and phase $aY+h w$ using dot products. For fixed raw bits and characters, reverse substitution gives unique masks
\[
 \begin{aligned}
 \lambda^0 &=c^0+R^\mathsf T(a+h)+E^\mathsf T u',&
 \lambda^1 &=c^1+R^\mathsf T h+E^\mathsf T v',\\
 u'_i&=\lambda_i^0 A_i,&v'_i&=\lambda_i^1(A_i+1),\\
 p'&=u'+v',&
 t&=\lambda^0+\lambda^1=c^0+c^1+R^\mathsf T a+E^\mathsf T p'.
 \end{aligned}
\]
The additional phase is $p'B+v'\beta$. Scan backward, fixing $a$ and testing only the live $p'_i$. There $t_i$ is known and the affine test is $p'_i=t_i A_i+\lambda_i^1$. Propagate $v'_i=p'_i(A_i+1)$ by idempotence. At other positions $p'_i$ is affine and $v'_i$ quadratic but neither propagates. At leaves sum quadratically with $h$ still free. Check affine feasibility as the scan proceeds. Every feasible prefix extends by continuing on any witness, so a leaf bound covers traversal, including failed children charged to their parents.

Let $z$ count live zeros of $t$, $p=2777/4000$, $\sigma=1-p$. For the positive moment use the 26A argument. Replace the live $A_i$ by independent formal bits and drop raw constraints. This can only enlarge the set of feasible prefixes. Only $g\le f$ effective bits of $h$ enter the live tests, by projection to the live columns of $R$. On a processed live suffix of length $j$, let $F_0$ count forced tests among the zero positions and $U_0$ count zero positions with $p'_i=0$. Tests at ones always branch on the fresh formal bit. The formal fiber dimension is $g+F_0$ since nonforced tests each use one dimension. All $U_0$ corresponding bits were ignored and transmit zero, hence $F_0-U_0\ge-g$. With $\phi=1.61804$,
\[
          \sum_{\rm prefixes}(2/\phi)^z\phi^{F_0-U_0}\le 2^j .
\]
The multiplier sum is two at ones, at most $(2/\phi)\phi$ on forced zeros, and $(2/\phi)(1+1/\phi)\le2$ on branching zeros. Since $\phi^{4000}<2^{2777}$, summing also over $a$ gives
\[
             \sum_{\rm leaves}2^{\sigma z}\le2^{\ell+f+pg}.
\]

For the negative moment enlarge the set to **all** $(a,p'_{\rm live})$. On each $I_i$ the $t$ bits are independent and fair under this enlarged uniform law, by (8) and the formula for $t$. Let $z_i$ count their zeros. For $A=21/10$ apply Cauchy–Schwarz to $2^{-A\sigma z_1}$ and $2^{-A\sigma z_2}$ using $z\ge z_1+z_2$. Thus
\[
 \sum_{\rm leaves} 2^{-A\sigma z}\le
 2^{\ell+f}\left(\frac{1+2^{-2A\sigma}}{2}\right)^{(\ell-D)/2}.
\]
There is no assumption of independence across colors. Hölder with weights $A/(1+A),1/(1+A)$ cancels $z$. Use
\[
 \theta=.0812,\quad \nu=1.4703,\quad
 \log_2(1+2^{-2A\sigma})<.4964,\quad
 2\theta(1+A)\le1-.4964,\quad 1+Ap/(1+A)\le\nu .
\]
The first numerical upper bound follows from $2^{-2A\sigma}<4106127/10^7$. The exponent including pins is bounded by
\[
       L=u+(1-\theta)\ell+\theta D+\nu f
       \le (1-\theta)s+\theta u-(1-\theta)b+\theta D+\nu f .         \tag{10}
\]

### 3.5. Dispatch and unconditional rate

Use the cheapest certified method among (5), (9), (10) at every history. Take $\mu=1/160$. For $D\le\delta u$ interpolate (5) and (10) with weights $1-\mu,\mu$, replacing $D$ by $\delta u$ on the right. For $D>\delta u$ interpolate (9) and (10) with the same weights. The coefficient of $D$ is then nonpositive, so the same upper bound at $D=\delta u$ applies. Summing costs by formal mass $2^{-f}$ gives
\[
 2^{(1-\theta\mu)s}\mathbb E B^f Z^u T^b,\quad
 B=2^{(1+\nu)\mu},\quad
 Z=2^{-\delta+(\delta+\theta+\theta\delta)\mu},\quad
 T=2^{-(1-\theta)\mu}.
\]
At quotient rank zero each multiplier is at most one. At rank one a known success needs no test and a known failure costs at most $B(1+Z)/2$ in expectation. At rank two the first success costs one fresh test. After a failure a second success necessarily contributes to $b$ and a second failure contributes to $u$. This gives $B/2+B^2(T+Z)/4$. Both bounds are below one even with the respective replacements
\[
 (B,Z,T)<(2^{309/20000},2^{-1784/20000},2^{-114/20000})
       <(10107667,9400439,9960569)/10^7 .
\]
Conditional expectation proves the bound. All prices used for enumeration are nonnegative, and every history prefix has a descendant. Thus the unrestricted exponent is
\[
                  (1-\theta\mu)s=\boxed{399797s/400000}.            \tag{11}
\]
In the special case of (6) without any checks the same erasure and scan give $\min(m-D,(1-\theta)m+\theta D)\le m/(1+\theta)$. This already handles arbitrary dense second slots, depth and reuse in that class past $1.08N$. It also illustrates the loss from accommodating fresh row tests in (11).


## 4. Hostile example at equality

We next ask whether the old failure of signed filters can coexist with a large width **in every layout** and with genuine approximation failure on large flats. The answer is yes. This example concerns the *paired scalar*. The separate endpoints are nearly balanced. The family is specified deterministically by finite search with a high-probability sampler, without claiming efficient uniform construction of the successful descriptions.

### 4.1. Wiring

For sufficiently large $N$ divisible by 60000 put
\[
 n=N-1,\quad M=N/3000,\quad L=1.008N-2,\quad P=L/2,\quad
 b=\lfloor P/2\rfloor,\quad l=.211N.
\]
On $(t,x)$ make $P$ successive **pairs of products in one circuit** $Z_i,W_i$, denoting $S_i=Z_i+W_i$. These pairs of gates are distinct from the two translated evaluations. Number the pairs from one. The only uses of the old products in the core and in the final decoder are through the $S_i$, apart from an additive readout specified below. Every slot gets a fresh independent uniform affine form on $x$. Add the following masks to the slots.

* In the first $b$ pairs use independent uniform linear combinations of all earlier sums in every slot. At pair $b+1$ put the sum of the first $b$ sums in the first slot of $Z$ and the second slot of $W$. Give the other two slots independent uniform earlier masks.
* Subsequently, call sums with index $\le P-l$ early. In each $Z$ use only earlier **early** sums. The first slot includes $S_{b+1}$ and a uniform combination of the remaining available sums, the second a uniform combination of all available sums.
* The second slot of $W$ includes $S_{b+1}$ and a uniform combination of all earlier sums except this one. The first slot uses a uniform earlier mask if $i\le P-l$. At the last $l$ positions use just $t$ in addition to the raw affine form in this first slot.

Masks are independent subject to the indicated entries. In particular **all** $Z_i$ and the first $P-l$ values $W_i$ are invariant under the translation. Let $H=(1,S_1,\ldots,S_P)$. For $j=1,2,3$ take $F_j(H)$ to be one random linear mask of $H$ plus the sum of $M$ products of three such masks, all masks independent and uniform. Put
\[
         B=F_1 F_2 F_3,\qquad
 C_\eta(t,x)=m(x)+\sum_i Z_i+B+\eta t,\quad \eta\in\{0,1\},            \tag{12}
\]
where $m$ is a fresh uniform affine function. The exact product count is $L+6M+2=1.01N$. Both endpoints have absolute sign bias at most $2^{-n/4}$ with high probability, since for any fixed other data the expected square over $m$ is $2^{-n}$ by orthogonality. The target is
\[
                  D_\eta(x)=B(0,x)+B(1,x)+\eta .
\]
We will get probabilities $7/32+o(1)$ and $25/32+o(1)$, differing by $9/16+o(1)$. The additive common readout is deliberately exposed to the algorithm. Ignoring it after proving cancellation is legitimate.

There are paths of linear length in the last $l$ pairs with high probability. Starting with the first late $W$, extend the current path whenever the next second slot includes the current last $S$. These are fresh fair decisions. Yet every individual core product on each side has mass between $1/5$ and $3/10$ with high probability. Conditional on its earlier masks and trace, its fresh raw slots give a pair of fair bits at each seed and independent pairs at any two distinct seeds. Variance of its mass is at most $2^{-n}$, so Chebyshev and a union bound suffice. The two endpoint terminal conjunctions each have mass $1/8+o(1)$ by §4.4. Their union-bound price for deleting both exceeds $1/6$, and actual deletion costs $7/32+o(1)$ disagreement prediction error. This defeats pruning by deep core rarity or deleting the entire final signal. It allows other approximations, including discarding one endpoint contribution after proving its mass.

### 4.2. High signed degree and large width simultaneously

Give every product in each evaluation a separate additive fault bit. At fixed $x$ all fault assignments correspond bijectively to arbitrary trace assignments by triangularity. Let $G(x,e)$ be the paired sign when faults are present. Toggle the two faults at $Z_i,W_i$ together on just one copy. Their sum is unchanged, as are all later inputs including faulty decoder inputs. The additive $Z_i$ term changes. Thus the sign reverses under each of $2P$ disjoint two-coordinate translations of the fault cube. A nonzero Walsh coefficient must select **exactly one** of each such pair. In particular
\[
               \mathbb E_{x,e} G(x,e)Q_x(e)=0
                  \quad \text{for }\deg_{\mathbb R} Q_x<L.         \tag{13}
\]
This follows also by pairing monomials missing an entire pair. Arbitrary raw-dependent coefficients and any linear combination of these statistics are allowed. At zero faults the absolute sign mean tends to $9/16>1/3$. The zero statistic misses the bit tolerance, and an arbitrary decoder of these transcripts alone cannot handle both values of $\eta$. The obstruction is in the original fault coordinates, before any joint simplification. It applies to the linear signed statistic, even with negative weights. It allows an algorithm to read the wiring and change the graph.

For the width test, with high probability **every** choice of $L/2$ core products has raw row rank at least $n-200$ even on the section. Indeed there are $L$ fresh random raw slopes in such a choice. A fixed independent list of 200 directions is annihilated with probability $2^{-200L}$. Union over lists and choices costs at most $2^{200n+L}$. In any single layout take the gap where half the core has been seen. Each side contains its own formal output rows and has raw projection rank at least $n-200$. Both subspaces using just core tables lie in dimension $n+L$, so their intersection has dimension at least $n-400$. Including decoder sites cannot lower that intersection. With two copies take the gap after $L$ individual core triples, or $L/2$ grouped sites. Each shore sees at least $L/2$ distinct core indices. There are now $2L$ output rows in total in dimension $n+2L$, giving the same lower bound, even allowing the copies to be interleaved freely. Keeping $t$ instead of fixing it loses at most one. The barrier concerns the **full intersection tables**, including those optimized over all orders. It does not bound the number of reachable states in an arbitrary nonlinear encoding.

There is a sharp leading threshold for a related, fully specified single-circuit price. Use the cheaper of raw rank $r$ and the minimum full intersection width of §1.1 with single triples. If the affine readout is outside the operand span in the raw projection, direct cancellation is allowed. Otherwise the whole row space has rank $s+r$. At any split the two ranks sum to at most $3s+1$, hence
\[
                    \min(r,\text{width})\le\min(r,2s+1-r)\le s
\]
by integrality. Conversely take $s=N$ even and all raw slopes independent uniform in the sampling process. Apply the same half-set proof with deficiency $h=\lceil2\sqrt N\rceil$, this time counting $h$-spaces by at most $4\cdot 2^{h(N-h)}$ (divide the ordered basis count by $\prod_{i<h}(2^h-2^i)$). Failure probability is at most $4\cdot 2^{N-h^2}$. Thus some instance costs $N-O(\sqrt N)$ even with the order given for free, with readout a parity of products. Odd sizes follow by using $N-1$ coordinates and products and appending one product, retaining the old rows. The threshold for losing a fixed exponent saving **by these two prices** is one. Equations (4) and (11) show why this is not a complexity threshold.

### 4.3. Escape on dense subsets of every small flat

Here are details proving that the pair-sum restriction used for (13) is compatible with the all-flat obstruction. They adapt 32A §§3.2–3.3. Write $r=\lfloor c_0\sqrt n\rfloor$ for a sufficiently small fixed $c_0>0$. On every $r$-flat we want the distributions of $H_0,H_1,H_0+H_1$ to give mass at most $2^{-a}$ to every linear space of dimension $\le B_0$, for $a=\Omega(r)$ and $B_0=\Omega(n)$. Subscripts denote the toggle. The proof works with constants chosen in order, and all asymptotic estimates below are for those fixed choices.

On $r$ variables let $W$ be any function subspace of dimension at most $D$ containing affine functions. For independent uniform linear forms $u,v$,
\[
                \Pr[uv\in W]\le 2^{-r+O(\sqrt D+1)}.                \tag{14}
\]
For proof project onto the squarefree quadratic coefficients $u\wedge v$. If $j$ independent first slopes each admit a $j$-space of second slopes mapping into the projection, use the first slopes as coordinate directions. The images span at least $j(j-1)-\binom j2$ dimensions, since each new row can overlap only on edges to earlier rows. Choosing $j=O(\sqrt D+1)$ making this impossible, the exceptional slopes lie in a space of dimension below $j$. All other slopes have fewer than $2^j$ choices. This proves the estimate. On a selected list of points add the nullity of degree-at-most-two evaluation to $D$ by taking the preimage under evaluation.

For a sum of **two** independent products the bound improves to
\[
                    2^{-2r+O(\sqrt{D+r}+1)} .                      \tag{15}
\]
Fix the first slope $u$. The second product must land in $W+u\cdot\{\text{linear forms}\}$, costing (14) with $D+r$ uniformly. Conditional on this, the remaining uniform $v$ has success probability at most $\Pr_v[uv\in W]$ by the affine fiber size. Average over $u$ and use (14) again. The bound survives fixed offsets by arbitrary old functions in all slots. Indeed character-expand the subspace indicator. In each scalar character the fresh masks on the two left and two right slots give a bilinear phase plus an affine perturbation. Its absolute expectation is at most the unperturbed $2^{-\operatorname{rank}}$ by summing the right variables first. The unperturbed means are nonnegative. This also deals with fresh constant terms.

If a subset of a flat has mass $>2^{-\delta_0 r}$, its quadratic evaluation nullity is $O(\delta_0 r^2+r)$. Order squarefree monomials by degree then lexicographically. Leading sets of vanishing polynomials are an up-set, by multiplication by any missing variable, as collisions can only lower degree. Complementary sets are a down-set of size the number of points by elimination and surjectivity of full evaluation. A matching of $j$ forbidden pairs permits at most $2^r(3/4)^j$ sets. Hence $j\le\delta_0 r/\log_2(4/3)$. Endpoints of a maximal matching cover all forbidden pairs. Add at most $r+1$ smaller pivots. Some list of at most $1+r+\binom r2$ points preserves the evaluation rank.

Reserve the last $\lfloor .001N\rfloor$ pairs. On either side and a fixed list as above, grow the column rank of the pre-reserve $H$ with the affine rows adjoined. Until it exceeds $B_*=\lfloor\kappa r^2\rfloor$, a missed increment at one pair costs at most $2^{-2(1-\epsilon)r}$ by (15) for sufficiently small $\delta_0,\kappa$. Choose $\epsilon$ with $(1-\epsilon)1.005>1$. There are at least $.5025n$ pairs before the reserve eventually. Union over both sides, affine flats, lists and missed positions has log bound
\[
           (r+1)n+O(r^3)+O(n)-2(1-\epsilon)r(.5025n-B_*).
\]
It is $-\Omega(nr)$ by taking $c_0$ small last. Removing the affine rows loses at most $r+1$, so every dense subset has pre-reserve column rank at least $B_*/2$ on each side.

For the difference suppose a dense subset ends with rank at most $q=\lfloor B_*/32\rfloor$. Select $\lfloor B_*/3\rfloor=T$ points with independent pre-reserve side-zero columns. Their earlier differences must already have rank at most $q$. Each reserve $Z$ is invariant. In $W$ the first slot changes by one. Its second slot has fresh uniform coefficients on pre-reserve sums except the bridge index $b+1$. On these points its side-zero vector has rank at least $T-2$ as a function of the coefficients, losing the constant and the bridge. Conditioning on the second-slot differences loses at most $q$ more while difference rank stays $\le q$. By (1) the varying side-zero vector enters the new difference additively. A missed dimension increment then costs at most $2^{2+2q-T}$. At most $q$ increments are possible, and $q$ can be made less than half the reserve length. Union over increment positions, flats and selected lists still costs only $2^{O(nr)}$ against $2^{-\Omega(n^2)}$. This proves simultaneous escape with $B_0=q$, $a=\lfloor\delta_0r\rfloor$.

### 4.4. Turn escape into the paired approximation obstruction

For clarity we give the moment argument, since high matrix rank by itself would not imply the needed correlations. An escaping distribution has all but $2^{-\Omega(B_0)}$ of its masks of absolute bias below any fixed $\tau>0$ when escape mass is below $\tau/8$. Draw $B_0$ columns successively outside the preceding span. For a biased mask orient the sign to have positive bias. The conditional means remain at least $\tau/2$. Subtract these means and use variance at most $B_0$ of the martingale sum to see that the empirical bias exceeds $\tau/4$ with probability at least half for large dimensions. For a uniform mask on any resulting independent columns the signs are independent fair signs, so either tail is exponentially small by the exponential moment bound $(\cosh t)^{B_0}\le\exp(B_0t^2/2)$. Compare probabilities.

For $b_0=\lfloor B_0/4\rfloor$ independent samples $Y_i$ of an escaping column and fixed symmetric $P_0$,
\[
       \Pr[\operatorname{rank}(P_0+\textstyle\sum Y_iY_i^\mathsf T)
                                      <b_0/2]\le 2^{b_0-a b_0/4}.  \tag{16}
\]
Initial rank above $2b_0$ makes the event impossible. Otherwise the initial column space and previous draws span at most $3b_0$ dimensions. A draw outside it increases rank by one by symmetry and a basis change. Others can lower it by at most one. At least $b_0/4$ exceptions are necessary. Union over locations proves (16).

Take a nonempty character of the six $F_j(H_\nu)$ values at the two endpoints. Fix one involved $j$ and condition on all other readouts and its extra linear mask. Write $Y_1,\ldots,Y_p$ for the involved sides at this $j$, $p=1$ or 2. Include any quadratic sign on the flat and the already fixed signs in $g(x)$. For the remaining XOR $f$ of $M$ cubic terms, bound the even moment of $Z=\mathbb E_x g(x)\chi(\sum_j f(Y_j(x)))$ where here $j$ indexes those $p$ sides. For $T$ independent draws with columns $Y_{ij}$ one has
\[
 \mathbb E Z^T\le\mathbb E_{\rm draws}\beta^M,\quad
 W(u)=\sum_{i,j}(u\cdot Y_{ij})Y_{ij}Y_{ij}^\mathsf T,\quad
 \beta=\mathbb E_u 2^{-\operatorname{rank} W(u)}.
\]
Fixing the first mask of a triple, averaging the other two is a bilinear character sum. Its nonnegative value allows dropping the fixed signs.

Choose fixed $K$ with $KM>12n$. If $\beta>2^{-Kr}$ at least a fraction $2^{-Kr-1}$ of masks have rank at most $Kr+1$. Choose a fixed integer $h$ so large that $h a b_0/4>14nr$ eventually. Put $\zeta=2^{-(p+1)h}$, $\xi=\zeta 2^{-2p-8}$ and take $T$ even just above $K_1 n$ for a sufficiently large fixed $K_1$.

Except with probability $\le 2^{-10nr}$, no space of dimension at most $B_0$ captures at least $\xi T$ sample sums for any nonempty pattern of sides. Such a collection is generated by at most $B_0$ of the sample sums. Union over generators, patterns and captured indices gives $2^{p+2T-a(\xi T-B_0)}$. Thus any cell of at least $\zeta T$ indices escapes empirically with mass bound $\xi/\zeta$ for each pattern. Starting with the whole list, choose $h$ low-rank masks successively. At each step on every cell cut out by earlier mask values on all sides, the biased fractions for $\tau=2^{-p-1}$ are $2^{-\Omega(n)}$, negligible compared with $2^{-Kr-1}$. Fourier inversion ensures each new $p$-bit pattern has proportion at least $2^{-p-1}$. There are only constantly many cells and all have at least $\zeta T$ samples after splitting.

For each mask choose a disjoint group of $b_0$ sample indices whose entire mask-by-side pattern has just one one, at that mask and the first side. Take $K_1$ large enough for this. Union over masks and group choices costs $2^{O(n)}$. For fixed choices condition only on the samples outside the groups. On the specified event each $W$ equals a fixed exterior matrix plus its own group's first-side outer products. Drop the pattern conditions after this implication. The necessary rank events now use independent unconditioned groups, so (16) costs $2^{h(b_0-a b_0/4)}$ since $Kr+1<b_0/2$. Thus the large-$\beta$ contribution is at most $2^{-9nr}$ eventually, and the other is bounded by $2^{-KrM}$. Markov at $|Z|=2^{-nr/T}$ pays for all $2^{(r+1)n+O(r^2)}$ flat, character and quadratic choices.

Consequently on every such flat all nonconstant characters have correlations $2^{-\Omega(r)}$ with every quadratic sign. Expanding the XOR of the two conjunctions has constant sign coefficient $(1-2/8)^2=9/16$. Thus for all quadratic $Q$,
\[
 \mathbb E\chi(D_\eta+Q)=(-1)^\eta(9/16)\mathbb E\chi(Q)+2^{-\Omega(r)}O(1).
\]
Average over subflats for larger dimensions. This proves the endpoint conjunction masses, the stated full gap, and error at least $7/32-o(1)$ against **any** quadratic predictor on every flat of dimension at least $r$. A partition with error at most $1/6$ must put fraction at least $5/21-o(1)$ in smaller cells. It needs $2^{n-O(\sqrt n)}$ pieces even with adaptive choices. In the full cube use sections of the projection forgetting $t$, losing at most one dimension. The conclusion is about pointwise prediction averaged over inputs. A scalar estimate on a known promise can be much easier.

To specify one deterministic family, try the finite mask lists lexicographically and test the core masses, a late path of length $\ge l/3$, the half-set ranks, endpoint balance, and the six-bit character inequalities on every $\lceil\sqrt n\rceil$-flat and every quadratic there with tolerance $1/\lfloor\log_2 N\rfloor$. Use the first success and a fixed default on finite failures. The smaller-flat estimates imply these tests eventually pass with high probability. This search is for specifying the examples alone. None of the solvers must perform it.


## 5. Attack the example with a different representation

### 5.1. Share first, then use the improved scalar clock

Compile the two evaluations in order, keeping affine expressions in the section and the new product names. When the two ordered pairs of operands at a site agree coefficient by coefficient, append just one product. Otherwise append both. Take the XOR of the resulting readouts. This costs polynomial time to compile and needs no annotation about which sites will agree. More aggressive interning is optional. The single program computes the required bit pointwise. This also works on singular common seed maps.

In (12) every $Z_i$ and every early $W_i$ passes the test by induction. The number of products required is at most
\[
            g=L+l+2(6M+2)=1.223N+2.
\]
Thus (4) gives exponent at most
\[
                \frac{14212483}{14216500}N+O(1)<N-\Omega(N)
\]
eventually. This bound is uniform in the actual masks, including atypical samples and changes to the decoder that keep its product cost and sharing. Even if the promise about the output gap is removed, the answer is exact. At this upper gate bill the old **uniform coefficient** from 24A gives $2838583N/2837100+O(1)$, above $N$. This comparison does not require older algorithms to take their worst-case time on this example. In particular the block test or a further algebraic simplification can also succeed on particular inputs.

There are two separate escapes. The unrestricted single-bit calculation itself extends to $s=1.223N$. The use of that result for the **pair** here depends on a proof of enough sharing. In general if $k$ sites do not agree in this compiler, the bill is $s+k$. At $1.01N$ it suffices that $k\le .213N+O(\log N)$. A dense chain of genuinely different operands can have $k$ close to $s$. Neither (13) nor the all-order bound gives a lower bound on another representation. One can also estimate the promised mean by knowing the promise and $\eta$. A pseudorandom generator conclusion would require different quantifiers and a hardness reduction. None is inferred.

### 5.2. Which bound reaches a Williams verification?

[Ben-Sasson and Viola, Theorem 1.4, PDF p. 4](https://eccc.weizmann.ac.il/report/2014/017/download/#page=4) tests acceptance one versus at most $n^{-10}$ for a polynomial conjunction of three-way disjunctions of projected calls, with the stated logarithmic padding and efficient closure under projections. A deterministic $1/6$ estimate for that **whole** bit suffices. The number of products of a circuit for one addressed word is not a bound on the cost of this composition. There is no deduction here of the single reciprocal $28433/23242$ for that transfer.

For the signed route use the same tagged canonical word and simulation as [26A §3.3](../seam_26a_wide_bypass_mc_propagation_paired_and_global_signed_pcp/SEAM_REPORT.md). The external inputs are the projected proof and decoder of [Ben-Sasson and Viola, Theorem 1.1](https://eccc.weizmann.ac.il/report/2014/017/download/#page=3) and the unary hierarchy and machine simulation of [Williams, Theorems 2.1–2.2](https://people.csail.mit.edu/rrw/improved-algs-lbs2.pdf#page=8). Here is the accounting to specify the implication of (11).

Take a unary nondeterministic $2^m$-time language outside time $2^{m-\lceil\log_2 m\rceil}$. Apply the projected proof to the computation with its nondeterministic choices. It uses $m+O(\log m)$ bits for seeds and proof indices, polynomially many projected reads, and a polynomial-size 3-CNF decoder with perfect completeness and soundness at most half eventually. Route each literal read from the seed to its proof address via tagged copies and one-coordinate overwrites. Permute one representative per used source coordinate by swaps through a zero scratch bit, fill repetitions, complements and constants, and restore scratch. Include the tag changes in the calls. Pin at most two source bits to make each transition on each piece a translation on a common affine image, with true multiplicity. For each transition charge disagreement. At a clause with literal falsities $u,v,w$ and auxiliary bit $z$ charge
\[
                      uv-2uz-2vz+3z+zw\ge uvw .
\]
Indeed for $u+v=0,1,2$ the part before $zw$ is $3z,z,1-z$. Equality is attainable with $z=uv$. Convert products to singles and pairs using $2ab=a+b-(a\oplus b)$. A rejected seed pays at least one due to a routing failure or a violated clause. On a perfect proof define honest copies by the remaining overwrites and use honest auxiliaries. The score is then zero.

At recognizable padded widths $N=m+O(\log m)$ take the lexicographically first perfect proof on YES and zeros on NO, with honest tagged additions on YES. Exponential expansion and NP prefix feasibility on the expanded instance put that word in $\mathsf E^{\mathsf{NP}}$. An eventual size bound $\lfloor cN\rfloor$ on the word would allow guessing a program and checking the exact score below $1/4$ in nondeterministic time $2^{(1-\Omega_c(1))m}$ up to polynomial factors for every fixed
\[
                        0\le c<400000/399797 .
\]
Use rational enlargement if necessary. Polynomially many signed calls and the simulation overhead fit that clock. This contradicts the hierarchy after finite exceptions. Thus (11) improves the **counting route** to the exclusion in 26A, with no claim to improve the strongest structural lower bound. Individual $1/6$ errors multiplied by a polynomial total absolute coefficient weight would not justify the score check. The exact result avoids this issue. At $1.01N$ the exponent in (11) still exceeds $N$, and we have no coverage theorem guaranteeing that honest guesses pass a faster structural test.

## 6. Reproduction and finite scope

From the worktree root run

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -W error -B rhofloor/sketches/blueprints/seam_34a_gear_train_state_contraction_and_1p01n_capp_threshold/probe_seam34a.py)
~~~

The command exited zero with zero bytes on standard error. The probe uses integer and exact fractional arithmetic. Original program sizes count every multiplication at insertion. Compiled single programs have a separate bill. Cyclic systems and arithmetic kernel tests use equations or factors as indicated.

* For 49 small programs it checks both single and paired sweeps against raw enumeration and repeats after a dense invertible change of **all** formal coordinates. There are 58 nonzero nonextreme sign means. The order search is cross-checked by subset minimization, site shuffling and actual contraction. The modular example uses all 606 products. It also tests pure and dependent chains, the union threshold, and quadraticity on every occupied depth-two branch in 50 programs.
* The matrix reductions check 16 signed sums on unary and binary weights, including arbitrary changes of basis produced by the kernel construction. Direct graph sums agree with dual enumeration on 60 affine triple systems. The probe checks local identities, rank budget crossings and exponential inequalities by integer powers. The total-gate sweep on 70 cones includes positive, zero and negative sums. It uses small greedy orders. The uniform layout argument relies on the imported 30B estimates.
* The column search uses shortest augmenting paths and checks optimum deficiency by exhaustive subsets on 180 systems. Including further column tests it makes 42 displacements. Of the 180 systems, 50 have full two-color coverage and 130 have positive deficiency, including 70 with checks present. Direct trace values agree with the image sum and reverse characters on 150 consistent and 30 inconsistent checks. The positive moment on reverse leaves is tested via all formal controls on the live indices. The forward experiment has 556 histories, 1820 fresh tests and 662 inactive positions summed over leaves. It checks every formal word, true trace containment and the exact charged moment. An additional 48 programs check the entire fixed-difference sum with affine elimination and the signed cyclic kernel against raw enumeration. There are 353 inconsistent linear systems and 444 nonempty words, 292 of which retain products. Independent Gaussian tests include both signs and zero. The separate block test finds maximum $7823/8000$ versus one on a degenerate block. A 19-product B analogue checks both types of (1) on sampled seeds. The large B parameters are arithmetic tests.
* In the 16-input example with $M=0$, the compiler agrees on every representative and 8256 of 32768 differ. All half-core subsets have raw ranks between 11 and 14. A tiny two-pair noisy circuit has all 1024 error frequencies checked at one seed, with 16 nonzero and the required odd intersections. The 1200-input test uses 1212 products, $M=1,l=251$, two full raw section banks and a long late path. It compiles automatically to 1471 products. On 384 draws the conjunction pairs have counts $(310,36,32,6)$ and endpoint one counts $(198,212)$. These are scaled tests. The exact asymptotic gate formulas are checked at 60000, 120000 and 600000 inputs without constructing their full matrices. Further checks cover the two-product collision calculation, bilinear rank averaging and the paired decoder's Walsh coefficients.

The code is a finite reference for the kernels, including direct summation where the proofs use faster recursion. It does not implement the external fixed-parameter layout theorem or reproduce an asymptotic probability estimate by sampling. The all-flat bound, the clocks for all descriptions and the hierarchy implication depend on the proofs above.
