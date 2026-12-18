# Seam 38H · The cubic barrier and composition with unequal leaf costs

Stage 1, base `8e930a5776e0155a9e57bab58bb0bee205bf45de`. The [probe](probe_seam38h.py) checks finite instances. The arguments below are mathematical proofs submitted for review. No priority claim or formal verification. Logs are binary. The relevant existing Lean files are [AndreevShrinkageFloor](../../../RhoFloor/AndreevShrinkageFloor.lean) and [CommunicationFloor](../../../RhoFloor/CommunicationFloor.lean). Neither is needed as an assumption.

## Result

**The unrestricted cubic barrier survives.** The main extension here is the weighted composition theorem in §8. For example, inner product on two $n$-bit strings requires $\Omega(n^2)$ constant-communication leaves even if another $\lfloor n^{1/3}\rfloor$ leaves may each communicate $\lceil n^{2/3}\rceil$ bits. The cheap predicates can have constant-error randomized protocols. Section 6 also gives a tight quadratic lower bound for bipartite formulas. Theorems 6 and 8 concern actual compositions and allow leaf predicates to mix blocks.

For an explicit total Boolean function on $N$ bits in P, this report derives

\[
 L(F_N)=\Omega\left(\frac{N^3}{\log N\,\log\log N}\right),\qquad
 D(F_N)\ge 3\log N-\log\log N-\log\log\log N-O(1).
\]

**This unrestricted result matches Wang, ECCC TR26-127, July 2026.** His §1.5 already states the improvement over Tal's STOC 2017 bound by a factor of $\log\log N$, including the amplification used here. The exponent is still three from below. The proof uses a coded table, so it gives no improvement for the original Andreev function itself. We obtain no improvement for the unrestricted full binary basis.

The common ingredient is **Theorem 4**, a self-contained derivation of Wang's degree and weight scale. A De Morgan formula of $s$ leaves has a pointwise constant-error polynomial of degree $O(\sqrt s)$ **and sum of absolute coefficients $2^{O(\sqrt s)}$** in the Boolean values at its leaves. Counting all monomials of that degree would cost an extra $\log s$ in the exponent. The proof keeps intermediate variables at selected subtree boundaries and bounds the norm after taking entrywise absolute values. The choice of boundaries matters even on simple trees.

| Loop | Mechanism and outcome |
|---|---|
| 1 | Adaptive restrictions, signed projections, fractional subfunction counts. Sharp limits in specified models. |
| 2 | Direct counting and strong KW. Optimal ordinary protocols can violate the row requirement. |
| 3 | A single global flow projection gives excess absolute mass. Retaining every gate instead can exhaust the witness budget. |
| 4 | Group gates by subtree size. Each group is a path with a weighted triangular matrix bound. This gives the coefficient theorem. |
| 5 | Formula cutting and correlation give $\Omega(\min\{a^2,ar\})$ size amplification. A Fourier calculation gives parity composition. |
| 6 | Composition with inner product even with communicating leaves. In particular the bipartite formula size of inner product is $\Theta(n^2)$. |
| 7 | Coded tables recover Wang's near-cubic scale. A matching ceiling identifies the losses in this route. |
| 8 | Weighted parity substitution and error control give a sum of squared costs for mixed leaf predicates and unequal inner gadgets. |

**Conventions.** $L$ counts literal occurrences in binary AND/OR trees with negations pushed to leaves. Constants can be folded and cost zero. $D$ counts binary levels. $L_2$ allows all binary Boolean gates. A square-root or logarithm in an asymptotic bound is real. The probe uses integer inequalities and rational changes of coordinates. We reserve the superscript $\top$ for transpose, use $\|\cdot\|$ for Euclidean operator or vector norm and $|A|$ for entrywise absolute value of a matrix. Signs for Boolean outputs are specified in each argument.

## 1. How much can a restriction buy?

**Parity test.** For parity on $n$ bits we have $n^2\le L\le 4n^2$ and $L_2=n$. The lower bound follows by splitting the even-by-odd input rectangle according to the formula. At AND split the even side by a child outputting zero, at OR split the odd side by a child outputting one. At a leaf the Hamming-distance-one pairs form a matching, so there are at most $\sqrt{|X||Y|}$ such pairs in its rectangle. Summing by Cauchy–Schwarz over the disjoint partition gives $n2^{n-1}\le\sqrt{L\,2^{2n-2}}$. For the upper bound a balanced XOR tree, expanded by $(a\wedge\neg b)\vee(\neg a\wedge b)$, costs exactly $n^2$ for powers of two. Pad to the next power with zeros. Essentiality and binary XOR prove the full-basis equality.

Suppose an arbitrary procedure chooses ordinary restrictions, even after seeing a formula and previous fixed bits. Write $K$ for the final number of live variables. On parity the residual sizes are at least $K^2$ and exactly $K$ respectively. In a proposed uniform estimate $\mathbb E L_{\rm res}\le A L_{\rm in}+B$ on $n$ a power of two this forces
\[
 A n^2+B\ge\mathbb E K^2,\qquad A_2 n+B_2\ge\mathbb E K.
\]
There is equality on fixed power-of-two survival counts for the ratios with zero overhead. The test applies to the survival guarantee on parity. A procedure allowed to kill parity and spare a different target escapes this inference.

**Identifications.** A signed projection replaces each old variable by a constant or a signed new variable. Now $K$ counts distinct new names used. Pairwise identification can kill full parity. For any law on these maps common to all functions, test parity on a uniform random subset of old coordinates. Conditional on the map, each nonempty fiber contributes an odd number of selected coordinates with probability $1/2$, independently across fibers. The residual arity $J$ satisfies
\[
 \mathbb E[J\mid K]=K/2,\qquad \mathbb E[J^2\mid K]=(K^2+K)/4.
\]
Thus even averaging the proposed estimate over this family forces
$4n^2 A+B\ge\mathbb E(K^2+K)/4$ and $n A_2+B_2\ge\mathbb E K/2$ for nonnegative coefficients. Conditioning on the subset when choosing the map would invalidate this argument. The probe tests 1,296 maps including collisions and signs against 16 subsets each.

**Full-basis alternative.** Let $r_U$ be the number of distinct functions of the variables of $U$ obtained by fixing its complement. For any nonnegative weights with $\sum_{U\ni i}w_U\le1$ consider
\[
 T=\sum_{U\ne\varnothing}w_U\log r_U .
\]
If $b$ leaves mention $U$ in a fixed binary formula, pruning leaves outside it leaves at most $2b-1$ unary chains including the one above the root of the retained tree, for $b>0$. The induced branch gates and retained literals are fixed. Each chain has four unary maps. For $b=0$ there can be two constants, so in the lower-bound argument **use only sets with an essential variable**, hence $b>0$. Then $L_2\ge T/4$. Equivalently one may delete terms supported entirely on inessential variables before charging.

For all sets the information bound is
\[
 T\le n\max_{1\le b\le n}\frac{\min(2^b,n-b)}b
     \le (1+o(1))\,n^2/\log n.
\]
Indeed each $b$-set has at most $2^{2^b}$ tables and $2^{n-b}$ settings. Below $b=\log n-2\log\log n$ use the first bound and above it use the second. This leading constant for **$T$** is sharp. Take $b=\lceil\log n\rceil$ selector bits and split the remaining bits into $\lfloor(n-b)/b\rfloor$ full $b$-bit blocks and a remainder. The selector names one full block. Interpret that block as an address into all the remaining nonselector bits outside it in order. Invalid selections or addresses give zero. For each block $U$, fixing the selector to choose it permits all $2^{n-2b}$ settings of this shorter table to give distinct functions. Unit weights on these blocks suffice. Fractional overlap cannot improve the leading constant for this statistic. The ceiling applies only to this charge.

## 2. Table entropy and the row constraint

**Direct budget.** Consider an argument with exactly the following resources. A family of $k$-bit tables has at most $2^H$ members. Certify a hard member solely by comparing its cardinality to an upper count $(32k)^a$ of formulas with at most $a$ leaves. Then transfer the certified size by a factor $O((n/k)^2)$, as for equal parity blocks. The count follows by encoding the ordered full binary tree by a preorder shape, the gates by bits and each literal by one of $2k$ symbols, and summing the geometric series (including constants). One must have
\[
 a\log(32k)<\min(H,2^k).
\]
This implication is for a successful use of this specific sufficient test. When $H\le n$, its maximal certified scale is $O(n^3/(\log^2 n\log\log n))$. Split at $k=\frac12\log n$. Below that use $2^k\le\sqrt n$ and above it use $H\le n$. Taking $k=\lfloor\log n\rfloor$ and all tables attains that order with parity transfer. The full-basis analogue with multiplier $n/k$ loses a power of $n/k$. These budgets concern the direct counting test. Loop 7 increases the size certified per table.

For any fixed $h$ the slice $h\circ\oplus_m$ has a formula of size at most $4m^2 L(h)$ by substitution, irrespective of adaptive simplification. Thus a proof working only on such a slice must justify extra hardness of $h$ itself to improve this product. For the original function with a $2^k$-bit table and parity block length $m$, a binary selector tree directly costs $2^k+O(2^k m^2)$. In its usual proportions even the whole function is subcubic.

**Why strong composition cannot simply be read off a protocol.** In ordinary $\mathrm{KW}_{f\circ g}$ the two parties have opposite outputs and need a differing coordinate. The strong game also requires its row to have opposite $g$ outputs. Take two rows $(x_1,x_2),(x_3,x_4)$ and both gates XOR. Expand each XOR as in §1. The formula
\[
 (x_1\oplus x_3)\oplus(x_2\oplus x_4)
\]
gives an optimal ordinary protocol with 16 leaves and depth four. Use the §1 rule, going left on ties. For even input $0000$ and odd input $1110$ (coordinates in order), the first cross-row XOR is zero on both inputs and the second goes from zero to one. The outer OR at the odd input selects the second term and the AND at the even input selects the second XOR. The answer is coordinate 2, in a row with equal parity. Enumeration finds 32 violations in 64 pairs. The row-aligned formula has zero. This refutes a protocol-by-protocol inference even at optimal size and depth. It leaves open whether the optimal costs separate.

## 3. Two failed choices of intermediate variables

View a formula as a tree of real flow constraints. At AND both child flows equal the parent flow. At OR they sum to it. A flow of one into a true root can be routed using only true leaves. Dually, at a false root pick a false child of each AND and both children of each OR. The sum of the flows at the selected false leaves equals the root flow for every feasible flow. These are the series and parallel rules for a formula span program.

A first attempt keeps only the root and leaves and projects orthogonally onto feasible flows. To bound absolute coefficients of powers of a matrix by summing walks, we would like a constant norm after entrywise absolute values. **This fails** already on a complete alternating tree of height $h$ starting with AND, with unit terminal and leaf scales.

Put $s=2^h$. Write $b_d$ for the OR indicator at depth $d<h$. In leaf space each OR vertex gives a unit vector constant with opposite signs on the two child subtrees and zero elsewhere. These vectors, extended with terminal zero, are feasible by uniform splitting below the vertex. They are orthogonal by nesting, and together with the uniform unit-input flow they span. Indeed one free split at each OR and the input determine all flows. The latter flow has leaf entries $\beta=2^{-\lfloor h/2\rfloor}$ and terminal one. Thus the leaf block of the projector is the sum of the indicated rank-one projections and $\alpha{\bf1}{\bf1}^\top/s$, where $\alpha=s\beta^2/(1+s\beta^2)$.

In one leaf row the columns with last common ancestor at depth $d$ contribute off-diagonal absolute mass
\[
 \frac12\left|2^{-d}\left(\alpha+\sum_{i<d}2^i b_i\right)-b_d\right|.
\]
There are $s/2^{d+1}$ such columns. For $d\ge1$ the previous bit is opposite to $b_d$, giving at least $1/4$. The constant-vector Rayleigh quotient on the leaf block is at least $(h-1)/4$, also for the complementary projector after taking absolute values. The probe obtains $32313/8192$ off the diagonal at height 12. This disproves a **uniform constant**, irrespective of whether cancellations might help a different analysis.

At the other extreme, keeping every node with the weights in §4 can fail on an all-AND chain of $s$ leaves. For an all-true input the flow through every node is one. Each nonroot subtree of size $j$ on the chain costs at least $\sqrt j/(64s)$, so their total is unbounded. The probe gives $143803941/16777216$ on the chain nodes alone at $s=2^{18}$. We need to remove the long chains without projecting across many branching levels at once.

## 4. A simultaneous degree and coefficient bound

**Theorem 4.** For any binary De Morgan tree with $s\ge1$ leaf occurrences, let $z_i$ be the Boolean value of leaf $i$, considered independent before substitution. Put $t=64\lceil\sqrt s\rceil$. There is a real multilinear polynomial $P(z)$ taking values in $[0,1]$ on the cube, with
\[
 \deg P\le 2t,\qquad \sum_S |[z^S]P|\le 42^{2t},\qquad
 P\ge16/17\text{ on ones},\qquad P\le1/16\text{ on zeros}.                 \tag{1}
\]
The variables may subsequently be identified, complemented, or replaced by predicates. The coefficient bound is in the occurrence values. Expanding complemented variables costs at most $2^{2t}$ further in weight. Wang's Theorem 1.1 gives these simultaneous asymptotics. Here we use path projections and an explicit polynomial for both bounds.

### 4.1 A path with arbitrary port weights

A path of $m-1\ge1$ gates has input port 0. Each gate has a side port $j$ for $1\le j<m$ and continues to the next gate or the last port $m$. In raw flows, if the current incoming amount is $u$, an AND requires side flow $u$ and continues with $u$. An OR sends an arbitrary $v$ to the side and continues with $u-v$. The last port gets the remainder. Give port $j$ any fixed positive scale $\lambda_j$. In Euclidean coordinates the entry is $\lambda_j$ times the raw flow. Let $R$ project orthogonally onto the **orthogonal complement** of the feasible subspace.

**Path lemma.** $\||R|\|\le5$, uniformly in the length, scales and gate types.

For a suffix starting with side port $j$ and raw input one let $v^{(j)}$ be its minimum Euclidean norm feasible vector of scaled coordinates, excluding the incoming port. At $m$ this is just $(\lambda_m)$. At AND prepend $\lambda_j$ to $v^{(j+1)}$. At OR minimize
$\lambda_j^2 u^2+(1-u)^2\|v^{(j+1)}\|^2$ in the side flow $u$. The minimizer is strictly between zero and one. Prepend $\lambda_j u$ to $(1-u)v^{(j+1)}$. Thus $b=v^{(1)}$ is positive and every tail is proportional to the corresponding minimum vector.

Project $e_i$ onto the feasible subspace. Once the prefix through $i$ is fixed, the incoming flow to the rest is fixed, and the suffix must minimize its norm since $e_i$ vanishes there. This includes $i=0$ and a zero incoming flow. Hence $R_{ij}=a_i b_j$ for $i<j$, with a possibly signed $a_i$ depending only on $i$. Set
\[
 A_i=\sum_{k\le i}|a_k|^2,\qquad B_i=\sum_{j>i} b_j^2 .
\]
The rectangle with rows through $i$ and columns after $i$ is rank at most one. Its squared norm $A_iB_i$ is at most one since $R$ is a contraction.

Here is the weighted Hardy estimate needed for the upper triangle $U_{ij}=|a_i|b_j[ i<j ]$. By Cauchy–Schwarz,
\[
 \left(\sum_{j>i} b_j |x_j|\right)^2
 \le \left(\sum_{j>i}\frac{b_j^2}{\sqrt{B_{j-1}}}\right)
      \left(\sum_{j>i}\sqrt{B_{j-1}}x_j^2\right)
 \le 2\sqrt{B_i}\sum_{j>i}\sqrt{B_{j-1}}x_j^2 .
\]
The last bound telescopes using $(u-v)/\sqrt u\le 2(\sqrt u-\sqrt v)$ for $u\ge v\ge0$, $u>0$. Similarly
$\sum_{i<j}|a_i|^2\sqrt{B_i}\le\sum_{i<j}|a_i|^2/\sqrt{A_i}\le2\sqrt{A_{j-1}}$, omitting zeros. Multiplying by $|a_i|^2$ in the first display and exchanging sums gives $\|Ux\|^2\le4\|x\|^2$. Add the transpose and diagonal to get five. In particular the estimate never takes a maximum absolute row sum.

### 4.2 Where to expose a port

A single leaf satisfies (1) directly. Otherwise let $s_v$ be the number of leaf occurrences below vertex $v$ and $h_v=\lfloor\log s_v\rfloor$. Connect parent and child when their $h$ values agree. Each resulting component is a path, since two children of the same rank as their parent would have too many leaves. Keep a coordinate at the top of every component, including each leaf and the root $o$. Each internal component uses its top and the roots immediately below its side edges and last edge as its ports. Each coordinate appears once or twice. A change of orientation along the path just changes which child we call the side.

Start $p_o=q_o=1$. At an AND parent multiply $p$ by $s_{\rm child}/s_{\rm parent}$ on going to either child and leave $q$ unchanged. At OR interchange the two rules. Then $p_v q_v=s_v/s$. Choose squared scales
\[
 w_o=\lambda_o^2=1,\qquad
 w_v=\lambda_v^2=\frac{p_v}{64\cdot 2^{\lfloor h_v/2\rfloor}}\quad(v\ne o).
                                                                    \tag{2}
\]
For a true certificate route a unit raw flow, branching to both children at AND and one true child at OR. On any antichain the sum of $p_v$ over visited vertices is at most one, by conservation at visited gates. For a false certificate branch at OR and choose one false child at AND. The analogous sum of $q_v$ is at most one. The kept vertices of each fixed rank form an antichain.

Consequently a true flow $u$ in scaled coordinates has $u_o=1$ and
\[
 \|u\|^2\le 1+\frac1{64}\sum_{h\ge0}2^{-\lfloor h/2\rfloor}=17/16 .
\]
For a false certificate the sum of $1/w_v$ over visited kept vertices is bounded by
\[
 1+64s\sum_{h\ge0}2^{-\lceil h/2\rceil}=1+192s .
\]
Indeed $1/p_v=sq_v/s_v$. These two geometric series are the reason for the intermediate coordinates.

### 4.3 A contraction and its polynomial

Extend each path projector $R_C$ by zeros to the whole space. Let $D$ be diagonal with entries one at internal ports, $z_i$ at leaf ports. Write
\[
 Z=\tfrac12\sum_C R_C,\qquad M=I-DZD,\qquad
 Bx=(R_C D x/\sqrt2)_C .
\]
Here $B$ takes values in a direct sum. We have $0\preceq Z\preceq I$ by port multiplicity, $I-M=B^\top B$, and $0\preceq M\preceq I$. The nonnegative symmetric matrix $H=\tfrac12\sum_C |R_C|$ has norm at most five by the same multiplicity and the path lemma, using the quadratic form bound on each port set. In particular $|Z|\le H$ entrywise.

On true inputs $Du=u$ and $R_Cu=0$, so $Mu=u$. The squared projection of $e_o$ onto the 1-eigenspace is at least $1/\|u\|^2\ge16/17$.

On false inputs define $y_C$ for each visited internal component with entry $+1/\lambda_v$ at the incoming port and $-1/\lambda_v$ at each visited outgoing port, zero elsewhere. Unvisited components get the zero vector. The false certificate rule telescopes raw incoming flow into the sum of the visited outgoing flows, so $R_Cy_C=y_C$. When summed, all intermediate ports cancel, and $D$ kills the visited false leaves. Therefore
\[
 e_o=B^\top y,\qquad y=(\sqrt2\,y_C)_C,\qquad \|y\|^2\le4(1+192s).
\]
The factor four includes both the normalization and possible double counting of a port.

Take the Chebyshev polynomial of the second kind
\[
 Q_t(x)=\frac{U_{2t}(\sqrt x)}{2t+1},\qquad P(z)=\|Q_t(M)e_o\|^2 .
\]
For $x=\cos^2\theta$, $0\le\theta\le\pi/2$, the numerator is $\sin((2t+1)\theta)/\sin\theta$ by continuity at zero. Thus $Q_t(1)=1$, $|Q_t|\le1$ and $(1-x)Q_t(x)^2\le(2t+1)^{-2}$ on $[0,1]$. The true case follows. In the false case the squared norm of $Q_t(M)B^\top$ is bounded by $(2t+1)^{-2}$ by multiplying it by its transpose. Hence $P\le4(1+192s)/(2t+1)^2\le1/16$.

For the weight estimate, $V_t=(2t+1)Q_t$ has $V_0=1$, $V_1=4x-1$ and $V_{j+1}=(4x-2)V_j-V_{j-1}$. Its degree is $t$ and its coefficient sum in absolute value is at most $7^t$ by induction. For $e_o^\top M^j e_o$, expand walks starting and ending at $o$, choosing either $I$ or $-DZD$ at each step. After reducing $z_i^2=z_i$, any walk uses at most $j$ distinct leaf values, since only visited vertices contribute and the root is internal. The sum of absolute contributions is at most
\[
 e_o^\top (I+H)^j e_o\le 6^j .
\]
Now $P=e_o^\top Q_t(M)^2 e_o$, whose degree and weight are at most $2t$ and $7^{2t}6^{2t}$, respectively. This proves (1).

**Exact implementation.** No square roots are needed to test the construction. Write $W=\operatorname{diag}(w_v)$ and impose raw path equations $A x=0$ by eliminating continuations. In raw coordinates the projector is
$W^{-1}A^\top(AW^{-1}A^\top)^{-1}A$, conjugate to the Euclidean $R_C$ by a positive diagonal. Entrywise absolute values commute with this conjugation. The probe tests both signs of the norm inequality by rational positive semidefinite elimination, verifies certificates and evaluates the Chebyshev recurrence using integer common denominators. It also recovers the multilinear polynomial by Möbius inversion. It tests all ordered gate-labelled trees on two through four independent leaves, two additional formulas with identifications and negations, and 126 additional weighted paths.

## 5. Amplification and parity composition

### 5.1 Cutting a formula

For any $1\le b\le S$ a formula of $S$ leaves can be expressed as a top De Morgan tree on at most $8S/b$ inputs, each computed with at most $2b$ leaves. If $S=b$ take one input. Otherwise mark vertices with more than $b$ leaves below. In the marked tree there are $a\le S/b$ terminals, each with two unmarked children, and $a-1$ binary branch vertices. Use the two children of each terminal as inputs. Keep the original gate at branches and terminals.

The remaining unary marked vertices form at most $2a-1$ runs, including a possible initial run. Along a run group consecutive vertices until their unmarked side subtrees total at least $b$ leaves, then start again. Each group costs at most $2b$ and there are at most $S/b+2a-1$ groups, allowing one short group per run. Each group is a monotone unary context $C(u)$ in the continuing subtree value $u$. Replace it by $C(0)\vee(u\wedge C(1))$. This uses $u$ once and at most two new inputs, with constants folded. The sum of input counts is at most $8S/b$. The original side subtrees are disjoint for the group-count calculation, even though the final expressions can duplicate them.

### 5.2 Correlation to size without a logarithmic divisor

**Theorem 5.** Suppose that under some distribution every formula of at most $a\ge1$ leaves has agreement at most $1/2+2^{-r}$ with a Boolean function $f$, $r\ge2$. Then
\[
 L(f)=\Omega\big(\min\{a^2,ar\}\big).
\]

Let $S=L(f)>a$ and $1\le k\le\sqrt S$ an integer. Cut with $b=\lceil S/k^2\rceil$. The top has at most $8k^2$ inputs. Its (1) polynomial has degree at most $384k$ and weight at most $42^{384k}$. For $\sigma=2f-1$, after substituting the input formulas,
\[
 \mathbb E[\sigma(2P-1)]\ge 7/8.
\]
Thus some monomial $M$ (possibly empty), a conjunction of at most $384k$ of the input formulas, has
$|\mathbb E[\sigma M]|\ge 7/(8(1+2\cdot42^{384k}))$.
Since $M=((2M-1)+1)/2$, either this conjunction or a constant, with possible complementation, gives agreement at least
\[
 \frac12+\frac7{16(1+2\cdot42^{384k})}>\frac12+2^{-2400k}.
\]
The size is at most $768kb\le1536 S/k$. The use of $0,1$ occurrence variables in (1) is important here. No parity of $k$ pieces has to be expanded.

For $r\ge4800$ take $k=\lfloor\min(\sqrt S,r/4800)\rfloor$, at least half the unrounded value. Then $a<1536S/k$. If the minimum is $\sqrt S$ this gives $S>(a/3072)^2$, and otherwise $S>ar/(1536\cdot9600)$. For bounded $r$ use $S>a$. This proves the theorem. In particular, if $s$ is the size available to an approximator, the gain in the unsaturated regime is linear in the number of bits of correlation hardness.

### 5.3 A self-contained version of the shrinkage step used here

**Lemma 5.3.** Let $T$ be a random set of live coordinates satisfying $\Pr[U\subseteq T]\le p^{|U|}$ for all $U$, $0<p\le1$. Conditional on $T$, fix all other bits independently and uniformly. Then
\[
 \mathbb E L(f|_\rho)\le O(1+p^2 L(f)).
\]
This suffices for the transfer. Tal's sharper small-size estimate for independent restrictions is recorded in §9.

Use sign outputs, Fourier characters $\chi_U(x)=(-1)^{\sum_{i\in U}x_i}$ and the uniform measure. A sign function $g$ computed with $\ell\ge1$ leaves can be uniformly approximated within $2^{-j}$ by a polynomial of degree at most $Cj\sqrt\ell$ for every integer $j\ge1$. Indeed apply the binomial majority probability for $2j-1$ independent trials of success probability $P$ to (1), then convert back to signs. The wrong tail is at most $2^{2j-1}16^{-j}$ before conversion. Replace signed literals by affine functions of the underlying characters, and reduce on the cube. Thus by orthogonality
$\sum_{|U|>Cj\sqrt\ell}\widehat g(U)^2\le4^{-j}$, valid also at $j=0$ by Parseval. For every $d\ge1$ it follows that
\[
 \sum_U\binom{|U|}d\widehat g(U)^2
 \le\frac{(C\sqrt\ell)^d}{d!}\sum_{j\ge0}(j+1)^d4^{-j}
 \le(C'\sqrt\ell)^d .
\]
Group the levels between consecutive thresholds. For the last step use $(j+1)^d\le d!\binom{j+d}d$ and the binomial series $(4/3)^{d+1}$.

For fixed $T$, terms of the original Fourier expansion with the same $U\cap T$ acquire mutually orthogonal signs on the fixed coordinates as $U$ varies. Consequently
\[
 \mathbb E \sum_{|V|=d}\widehat{g|_\rho}(V)^2
 =\sum_U\widehat g(U)^2\Pr(|U\cap T|=d)
 \le (C'p\sqrt\ell)^d .                                             \tag{3}
\]
The last inequality uses the union bound over $d$-subsets of $U$. No independence between live indicators is needed. Biasing the fixed values based on the formula could break the identity.

A sign function of exact real degree $d$ has all coefficients in $2^{-d}\mathbb Z$. Its multilinear expansion in $0,1$ variables has integer coefficients by inclusion-exclusion, and the basis conversion divides by at most $2^d$. Thus degree exactly $d$ forces level-$d$ energy at least $4^{-d}$. Also its formula size is at most $C_0^d$ for an absolute $C_0$ when $d\ge1$. Here are details of the latter point. Parseval gives at most $4^d$ nonzero coefficients. Scale by $2^d$ and take the sign of the sum, duplicating signed parity terms according to their integer multiplicities, at most $8^d$ terms in total. Each has size $O(d^2)$ by §1. Majority on $M$ bits has polynomial formula size. In a fan-in-two circuit, group three binary summands at a time and replace each triple by two using bitwise sum modulo two and shifted majority carries, in constant depth per round. There are $O(\log(M+1))$ rounds since the count drops by $\lfloor M'/3\rfloor$ from a current $M'\ge3$. Keep $O(\log(M+1))$ bits since all summands are nonnegative with total at most $M$. Ripple-add the final two and compare with a constant in another $O(\log(M+1))$ depth. Unfold the bounded fan-in circuit, pushing negations down. The resulting polynomial size suffices, and the signed sum never ties.

By (3) the probability of exact degree $d$ is at most $(4C'p\sqrt\ell)^d$. Hence if $\ell\le c/p^2$ with sufficiently small absolute $c$, the expected restricted formula size is bounded by a convergent geometric series. For $S=L(f)>0$ with $c/(2p^2)\ge1$, use the cut in §5.1 with $b=\min(S,\lfloor c/(2p^2)\rfloor)$. Sum the expected costs of the input occurrences. This works with the same restriction on all of them, and yields $O(1+p^2 S)$. For larger $p$ use $L(f|_\rho)\le S$. Constants cause no difficulty.

**Parity transfer.** With one independent uniform surviving position per disjoint block of length $m$ the hypothesis holds for $p=1/m$. If $f=h\circ\oplus_m$ the residual is always $h$ up to renaming and input flips. Therefore
\[
 L(h\circ\oplus_m)=\Theta(m^2 L(h)) .                              \tag{4}
\]
For bounded nonzero $L(h)$, restrict all but one essential block to make its parity or complement the output, handling the additive constant in Lemma 5.3. For larger $L(h)$ absorb that constant. The upper bound is by substitution. This recovers Tal's parity lemma. Composition of several disjoint parity layers merely multiplies block lengths.

The probe tests 44 cuts, the exact orthogonality identity and the survival bound on all three-bit functions and six four-bit tables. Constants in the correlation and filter estimates are checked by integer inequalities.

## 6. A composition theorem with communicating leaves

Here the gate tree is De Morgan, and leaves may be arbitrary **two-party** predicates of the entire input whose accepting sets partition into at most $2^c$ combinatorial rectangles, for $c\ge0$. Negations are included in this requirement on the actual leaf predicates. This permits any deterministic $c$-bit leaf protocol and all arbitrary one-sided leaves at $c=0$. The cost counts leaves. This model contains ordinary formulas and bipartite formulas. It does not allow arbitrary binary gates at internal vertices.

**Theorem 6.** Write $d$ for the uniform $1/3$-approximate degree of a nonconstant sign function $f$ on $k$ signs (uniform here means the error bound holds at every point). For $t\ge1$ use the sign gadget
\[
 g((x,a),(y,b))=(-1)^{x\cdot y+a+b},\qquad x,y\in\{0,1\}^t,\quad a,b\in\{0,1\}.
\]
Any such formula computing $f(g_1,\ldots,g_k)$ on disjoint blocks requires
\[
 s=\Omega\left(\frac{t^2d^2}{(c+1)^2}\right).                        \tag{5}
\]
The conclusion also holds with the usual inner product on $t+2$ bits per side. Fix one bit of Bob's and one different bit of Alice's to one to realize the two masks.

**Proof.** Use the strongly balanced matrix argument of Lee and Zhang. Finite-dimensional duality gives $\psi$ on the $k$ signs with $\mathbb E|\psi|=1$, $\mathbb E[\psi f]>1/3$, and Fourier coefficients zero below level $d$. Indeed separate $f$ from the sum of the degree-below-$d$ subspace and the closed sup-norm ball of radius $1/3$, normalizing the separator in the dual norm. Expectations are under the uniform law. Each remaining coefficient is at most one in absolute value.

Let $q=2^{t+1}$ and $G$ be the $q$-square sign matrix of $g$. Its row and column sums vanish. It is a tensor product of a $2^t$-square Hadamard matrix and the two-by-two sign matrix of $(-1)^{a+b}$, so $\|G\|/q=2^{-t/2}$. Let $J$ be all ones. In the Fourier expansion of the matrix $\Psi=\psi(g_1,\ldots,g_k)$ every term is a tensor with factors $G$ on a set $S$ and $J$ outside it. Distinct tensors have product zero when either one is transposed and multiplied by the other, in either order. Their row spaces and column spaces are pairwise orthogonal. Hence the operator norm of the sum is the maximum term norm including its coefficient. Thus $\|\Psi\|\le q^k2^{-td/2}$. Every rectangle indicator $R$ satisfies
\[
 |\mathbb E[\Psi R]|\le 2^{-td/2}
\]
by applying this bound to its two indicator vectors and dividing by $q^{2k}$. The lifted signs are independent uniform, so the mean absolute value and correlation with the target are unchanged.

Apply (1) to the tree and convert its output to signs. The resulting polynomial has pointwise error at most $1/8$, weight at most $1+2\cdot42^{2u}$ and degree at most $2u$, $u=64\lceil\sqrt s\rceil$. Each monomial is an intersection of accepting sets, partitionable by at most $2^{2uc}$ rectangles by intersecting the respective partitions. Its correlation with $\Psi$ is bounded accordingly. Therefore
\[
 1/3-1/8 < (1+2\cdot42^{2u})\,2^{2uc-td/2}.
\]
Taking logs gives (5), including the small cases by $s\ge1$. This is an approximate-degree composition lower bound for actual formulas. It supplies no unrestricted KRW direct-sum principle for two arbitrary functions.

**Tight special case.** For ordinary $\mathrm{IP}_n$ on $n$ bits per side use the Hadamard matrix itself in place of $\Psi$. Orthogonality gives rectangle bias at most $2^{-n/2}$. It follows that
\[
 L_{\rm bip}(\mathrm{IP}_n)=\Theta(n^2),\qquad
 L_{\text{leaf cost }c}(\mathrm{IP}_n)
     =\Theta\big(\max\{1,n^2/(c+1)^2\}\big).
\]
At $c=0$ expand parity of the $n$ two-literal conjunctions. For integer $c\ge2$, take chunks of $c-1$ pairs. A leaf can compute each chunk's inner product by sending the chunk and returning its answer bit. Compute parity over the chunks. For $c=1$ use the first construction. This also shows the square loss in the leaf communication allowance is necessary. In (5) taking $f$ to be parity gives $d=k$ by orthogonality, and the same upper order follows by expanding parity of all products and mask bits or grouping them into chunks.

For agreement $1/2+\epsilon$ with $\mathrm{IP}_n$ under the uniform distribution, first approximate the formula within $\epsilon$ in signs by the majority amplification of §5.3. Degree is $O(\sqrt s\log(2/\epsilon))$. Weight is $2^{O(\sqrt s\log(2/\epsilon))}$ since the majority probability is a sum of at most $2^{O(\log(2/\epsilon))}$ products of $P$ and $1-P$ of length $O(\log(2/\epsilon))$. Correlation is at least $\epsilon$. Thus
\[
 n=O\big((c+1)\sqrt s\log(2/\epsilon)\big).
\]
In particular the quadratic conclusion persists at constant advantage. This proof also permits randomized leaf protocols with error at most $\epsilon/(2s)$ on each input. Fix their coins jointly by averaging after a union bound, retaining advantage $\epsilon/2$. In that variant $c$ is their communication at the stated error.

The probe checks the tensor orthogonality and the dual matrices for parity and OR on two blocks, including both Gram norm inequalities by exact elimination, and all rectangles for the two-bit unmasked gadget.

## 7. Explicit unrestricted lower bound and the remaining obstruction

### 7.1 One total function on every length

**Theorem 7.** There is a deterministic polynomial-time Boolean language with $L(F_N)=\Omega(N^3/(\log N\,\log\log N))$ for every sufficiently large $N$.

Let $m=\lfloor N/2\rfloor$, $h=\lceil\log m\rceil$, $b=4h$, $k=2b$, $\mu=\lfloor m/k\rfloor$. Use the first $m$ bits as the coefficient string $w$, then $k$ blocks of $\mu$ bits, ignoring any padding. Read their parities as $(u,v)$ with $b$ bits each. Interpret $u$ in a polynomial basis of $\mathbb F_{2^b}$. Define
\[
 P_w(X)=\sum_{i=0}^{m-1}w_i X^i,\qquad
 H_w(u,v)=\langle\operatorname{bits}(P_w(u)),v\rangle\bmod 2,
 \qquad F_N(w,\text{blocks})=H_w(u,v).
\]
At small lengths where these parameters are undefined or $\mu=0$, output zero. Choose the lexicographically first monic irreducible polynomial of degree $b$ over the binary field. Trial division through degree $\lfloor b/2\rfloor$ and enumeration of all candidates take $2^{O(b)}$ time, polynomial in $N$. Existence in each positive degree is the elementary finite-field theorem (equivalently use the factorization of $X^{2^b}-X$ into all monic irreducibles of degrees dividing $b$, whose proper-divisor contributions have total degree at most $\sum_{i\le b/2}2^i<2^b$). Evaluation uses ordinary field arithmetic. The choice of a hard word below never enters the algorithm.

Put $\eta=2^{-h}$. Under uniform $(u,v)$ any two distinct sign tables $(-1)^{H_w}$ have inner product at most
\[
 \delta=(m-1)2^{-4h}\le \eta^2/2 .
\]
Indeed average over $v$ first. A nonzero difference polynomial has at most $m-1$ roots. For any unit vector $z$ in normalized table space and $M>0$ tables with inner product at least $\eta$ with $z$, Cauchy–Schwarz on their sum gives
\[
 M^2\eta^2\le M+M(M-1)\delta,\qquad M\le2/\eta^2.
\]
This directly supplies the near-half agreement list bound with the squared correlation margin.

Take $a=\lfloor m/(4\lceil\log(32k)\rceil)\rfloor$. By the formula count in §2 at most
\[
 (32k)^a\,2^{1+2h}\le 2^{m/4+1+2h}<2^m
\]
words have correlation at least $\eta$ with any size-at-most-$a$ formula, eventually. Thus some $H_w$ admits no such formula with agreement at least $1/2+\eta/2$. Theorem 5 with $r=h+1$ yields
\[
 L(H_w)=\Omega\big(m h/\log h\big),
\]
since $a=\Theta(m/\log h)$ dominates $h+1$. Fix that $w$ in an arbitrary formula for $F_N$ and use (4). As $\mu=\Theta(m/h)$,
\[
 L(F_N)\ge L(H_w\circ\oplus_\mu)
       =\Omega\left(\frac{m^2}{h^2}\frac{m h}{\log h}\right)
       =\Omega\left(\frac{N^3}{\log N\,\log\log N}\right).
\]
A binary tree of depth $D$ has at most $2^D$ leaves. This yields the depth bound in the introduction, also for fan-in-two AND/OR circuits of that depth by unfolding. The same lower bound in bits holds for deterministic ordinary KW by the protocol-to-formula correspondence. For clarity, at a nonempty protocol rectangle a valid coordinate at a leaf has opposite constant values on the two sides, so a literal separates them. Combine child separators by AND at Alice's splits of the zero side and OR at Bob's splits of the one side, pruning empty branches. This is an ordinary-game bound with the stated lower-order losses.

**Small falsification test.** With $m=4,b=8$ the probe takes an explicit irreducible field polynomial, checks all nonzero multiplication permutations, and constructs all 16 truth tables of length 65,536. It tests all 120 pair correlations by root counting and all 994 functions realized by at most two leaves on 16 variables. The maximum list at correlation at least $1/4$ is two and 14 words avoid every list. This is a small independent test of the mechanism. The asymptotic counting inequality is used only for large $m$.

### 7.2 What would have to change to cross cubic?

The following ceiling is exact in order **for this numerical inference scheme**. Suppose a family of distinct tables on $k$ variables has at most $2^N$ members. Use the §2 count times a list bound of at least one to prove hardness up to size $a$ and advantage $2^{-r}$. Use only Theorem 5's guarantee and an equal-block parity multiplier at most $O((N/k)^2)$. The largest resulting numerical guarantee, up to constants, is
\[
 \Theta\left(\frac{N^3}{\log N\,\log\log N}\right).
\]

Indeed $a\log(32k)\le\min(N,2^k)$. If $a<k$, the $a^2$ term gives only $O(N^2)$. Otherwise **any** distribution has an atom of mass at least $2^{-k}$. The conjunction recognizing it uses $k$ literals. Its unsigned indicator has absolute correlation with the target sign at least $2^{-k}$. Either its sign or a constant with optional negation gives advantage at least $2^{-k-1}$ as in §5.2. Hence $r\le k+1$ and the guarantee is at most
\[
 O\left(\frac{N^2\min(N,2^k)}{k\log(32k)}\right).
\]
Split at $k=\frac12\log N$ as in §2. Section 7.1 attains the resulting order. With **all signed projections of one $N$-bit function** as a source of residuals one can allow $(2k+2)^N$ maps. Under the same numerical transfer assumptions replace $N$ in the minimum by $N\log(2k+2)$, giving at most $O(N^3/\log N)$. This last observation does not assert such a transfer is available for arbitrary projections.

Thus the $1/\log\log N$ remaining after choosing $k=\Theta(\log N)$ comes from paying for variable names in the formula count. The other $1/\log N$ remains because amplification recovers only one of the two address-length factors in parity substitution. More generally, to reach $N^{3+\epsilon}$ by (4) with such a $k$, it would suffice to prove correlation hardness $2^{-\Theta(k)}$ to size $\Omega(N^{1+\epsilon}k)$ on one slice of a polynomial-time evaluator. This is far outside the count above. No result here rules out direct analysis of a specific family, a different outer amplification, or an argument using several slices of one formula jointly.

## 8. Weighted composition with both approximate and exact leaf predicates

Wang's 2026 coefficient theorem already gives the unrestricted scale in §7. The escalation here allows **different** communication or factorization costs at different occurrences, even across the same formula cut. Cheap predicates can use constant-error approximations, while exceptional expensive gates are charged individually. This also gives a composition theorem for unequal inner blocks.

For a real matrix $A$, let $\gamma_2(A)$ be the infimum of $(\max_x\|u_x\|)(\max_y\|v_y\|)$ over factorizations $A_{xy}=\langle u_x,v_y\rangle$. It is subadditive by taking direct sums after equalizing the two maxima in each factorization, and submultiplicative for entrywise products by tensoring. A rectangle indicator has $\gamma_2$ at most one. The constant-one matrix also has $\gamma_2$ equal to one. For any $a$-by-$b$ matrix $K$,
\[
 \left|\mathbb E_{x,y} K_{xy} A_{xy}\right|
 \le \frac{\|K\|}{\sqrt{ab}}\gamma_2(A).                            \tag{6}
\]
Indeed sum the bilinear forms over the feature index and apply Cauchy–Schwarz to the Frobenius norms of the two feature matrices. These arguments work with factorizations arbitrarily close to the infimum.

**Theorem 8 (heterogeneous composition).** Use $k$ disjoint sign gadgets $G_j$, each an $a_j$-by-$b_j$ matrix with zero row and column sums. Give variable $j$ cost
$\tau_j=\log(\sqrt{a_j b_j}/\|G_j\|)$. Let $d_\tau(f)$ be the least weighted degree of a pointwise $1/3$-approximant to the outer sign function, with monomial cost $\sum_{j\in S}\tau_j$. Consider a De Morgan tree for $f(G_1,\ldots,G_k)$ with Boolean predicate $g_i$ at occurrence $i$, which may see all the blocks. Suppose there are integers $B,r_i\ge1$ and real matrices $A_i$ with
\[
 0\le A_i\le1,\qquad \|A_i-g_i\|_\infty\le2^{-8r_i},\qquad
 \gamma_2(A_i)\le 2^{B r_i},                                      \tag{7}
\]
where the error is maximum entrywise error. Then
\[
                   \sum_i (B r_i)^2=\Omega(d_\tau(f)^2).             \tag{8}
\]
In particular one can take $B=1$ and $r_i=\max(1,c_i)$ for deterministic leaf protocols of costs $c_i$. One can also take all $r_i=1$ for constant-error public-coin protocols of cost $c$ and $B=O(c+1)$, with **no** accuracy requirement depending on the formula size. For a mix, take this last $B$ for the noisy gates and $r_i=\max(1,\lceil c_i/B\rceil)$ for the remaining exact gates. The communication assertions follow because each fixed random tape gives a sum of at most $2^{c_i}$ disjoint accepting rectangle indicators, and averaging preserves the norm bound. Independent repetitions and majority reduce worst-case error $1/3$ to $1/256$ at constant cost factor (variance at most $1/(4m)$ for the mean of $m$ trials, so $m=4097$ more than suffices). The noisy gates are Boolean functions having such protocols. The gate tree computes their true values.

**Step 1. Make the degree sensitive to individual costs.** Set $E=\lceil\sqrt{\sum_i r_i^2}\rceil$. Replace occurrence $i$ by parity of $r_i$ fresh inputs, independently across occurrences. This auxiliary De Morgan tree has at most $4E^2$ leaves. Apply (1) and take $2P-1$ or $1-2P$ according to the desired output convention. Its error in signs is at most $1/8$ and degree at most $256E$. Expand negated literals in the parity formulas and identify repeated occurrences of fresh bits, reducing powers on the cube. Each occurrence monomial incurs a factor at most $2^{256E}$ in coefficient weight, giving total weight at most $1+2\cdot84^{256E}\le2^{1794E}$.

Average over the fresh bits conditional on the prescribed block parities $z_i$. In a monomial, any proper subset of $u$ bits of such a block contributes $2^{-u}$. A full block contributes
$2^{1-r_i}[z_i=r_i\bmod 2]$. As an affine polynomial in $z_i$ this has coefficient weight at most one, including even $r_i\ge2$. Independence between blocks gives a sign approximant $Q$ to the original formal tree with the same error and weight bounds, **and**
\[
         \sum_{i\in S} r_i\le256 E
         \quad\text{for every monomial support }S\text{ of }Q.
\]
A maximum-cost bound applied after ordinary approximation would miss this constraint.

**Step 2. Control errors at the different costs.** Simply feeding noisy inputs into an exact multilinear representation fails even for OR. On 256 zeros replaced by $1/256$ the output exceeds $1/2$. Instead write $M_j(x)$ for the probability of a majority of ones in $2j+1$ independent trials of bias $x$. Define $\Delta_0=M_0$ and $\Delta_j=M_j-M_{j-1}$ for $j>0$. If $x$ is within $\delta_i=2^{-8r_i}$ of a bit $z_i$ and belongs to $[0,1]$, then
\[
 \sum_{j\ge0}\Delta_j(x)=z_i,\qquad
 |\Delta_j(x)|\le 2^{-6r_i j}.
\]
For $j>0$ the sum of the two wrong-tail bounds is at most
$2^{2j-1}\delta_i^j+2^{2j+1}\delta_i^{j+1}\le (4\delta_i)^j$. For $j=0$ use $|x|\le1$. The polynomial $\Delta_j$ has degree at most $2j+1$ and coefficient weight at most $6^{2j+1}$ by binomial expansion of the majority probability.

For each monomial in $Q$ substitute the product of these series over $i\in S$, at $x=A_i$ entrywise, retaining only indices with $\sum_{i\in S} r_i j_i\le512 E$. The absolute tail for each entry is at most
\[
 2^{-5\cdot512 E}\prod_{i\in S}(1-2^{-r_i})^{-1}
 \le 2^{-2560 E+256 E}.
\]
Even after multiplying by $2^{1794E}$ this is below $1/16$. There are at most $2^{512 E+256 E}$ retained index tuples per monomial by stars and bars. Each product has weighted degree, counting repetitions, at most $256E+2\cdot512E=1280E$. Its coefficient weight is at most $6^{1280E}$ and every term after substitution has factorization norm at most $2^{1280BE}$ by (7). Thus the resulting matrix $A$ approximates the target sign pointwise within $3/16$ and
\[
                 \gamma_2(A)\le 2^{7800BE}.                         \tag{9}
\]
The exponents here include the outer coefficient sum, number of tuples and inner expansions. For highly unequal costs this proof requires the higher accuracy in (7) on expensive approximate gates. It gives no automatic sum-of-squares theorem for arbitrary heterogeneous constant-error protocols.

**Step 3. Test against the outer function.** For $d_\tau>0$ repeat the separation in §6 using all characters of cost strictly below $d_\tau$. Linearly expanding in signs preserves this weighted-degree filtration. The lifted separator $K$ has mean absolute entry one and correlation greater than $1/3$ with the target. Orthogonality of both tensor spaces now gives
$\|K\|/\sqrt{\prod_j a_j b_j}\le 2^{-d_\tau}$, since each surviving term has this normalized bound. Using (6) and (9) yields
$1/3-3/16 < 2^{7800BE-d_\tau}$. Since $E\le2\sqrt{\sum_i r_i^2}$ this proves (8). For $d_\tau=0$ the assertion is automatic.

**Consequences and a sharp example.** For masked inner products of lengths $t_j$, $\tau_j=t_j/2$. With parity outside, $d_\tau=\sum_j t_j/2$ since every lower-cost polynomial has zero correlation with full parity. In particular, taking one block via the restriction of ordinary $\mathrm{IP}_n$ from §6, any formula with $s_0$ leaves admitting error-$1/3$ protocols at cost $c$ and additional deterministic leaves of costs $c_i$ satisfies
\[
 (c+1)^2 s_0+\sum_{\rm additional}(c+1+c_i)^2=\Omega(n^2).
\]
For example even $\lfloor n^{1/3}\rfloor$ arbitrary additional leaves costing $\lceil n^{2/3}\rceil$ bits each still leave an $\Omega(n^2)$ requirement on constant-cost randomized leaves. Charging every leaf at the maximum cost would give only $\Omega(n^{2/3})$ total leaves. The upper construction in §6 needs no additional leaves and matches the quadratic scale. A single leaf sending an entire side and the answer computes inner product in $n+1$ bits. Thus no fixed power below two can replace the square on all costs in (8). This gives a lower bound for a strictly more permissive class than one-sided leaves. It does not turn either inner product or (8) into an unrestricted supercubic result.

**Average-case version for ordinary inner product.** If the formula only agrees with $\mathrm{IP}_n$ with probability $1/2+\epsilon$ under the uniform distribution, steps 1 and 2 still yield a matrix $A$ approximating the formula sign within $3/16$. The matrix $P=(1+(16/19)A)/2$ has entries in $[0,1]$ within $3/19$ of the corresponding Boolean output. Apply the majority probability polynomial on an odd $m=O(\log(2/\epsilon))$ trials and convert back to signs. The pointwise sign error is at most $2(12/19)^{m/2}\le\epsilon$ for a suitable $m$, by a binomial tail bound. By subadditivity and entrywise submultiplicativity this sign approximation has $\gamma_2\le 2^{O(mBE)}$ since $P$ and $1-P$ have $\gamma_2\le 1+2^{7800BE}$. Its correlation with the Hadamard sign matrix is at least $\epsilon$. Equation (6) now gives
\[
              \sum_i (B r_i)^2=\Omega\left(n^2/\log^2(2/\epsilon)\right).
\]
This removes the need for the small leaf error in the last part of §6 for common-cost randomized protocols and retains the mixed-cost inference at constant advantage.

The probe checks the parity-conditioning transform on all 64 monomials across eight parity vectors of widths $(1,2,3)$, including coefficient weights. It tests the three-factor noisy expansion on all corner choices at the allowed errors, and the precise normalized squared norm $1/8$ for a tensor with unequal lengths one and two.

## 9. Literature comparison

These are bibliographic locators, with theorem numbers for the indicated versions. The quantitative improvements asserted here are relative to these particular statements.

- **Yichuan Wang**, *Approximating Polynomials for De Morgan Formulas with Optimal Coefficient L1-Norm Bounds*, ECCC TR26-127, 24 July 2026, Theorem 1.1 and §1.5. The simultaneous degree and weight scales, the amplification $\Omega(\min(a^2,ar))$ and the unrestricted bound in §7 all appear there. His Theorem 6.1 uses inner product to show sharpness of the weight exponent. Both approaches control entrywise-absolute norms and use long paths. Section 4 gives a short proof via orthogonal projections onto local constraint spaces, a triangular Hardy inequality and a squared Chebyshev filter. We claim no priority for their shared conclusions. The bipartite application also follows directly from his polynomial and rectangle bias. Section 8 adds the weighted degree conversion, mixed accuracy and factorization costs.
- **Hatami, Hoza, Tal and Tell**, *Fooling Constant-Depth Threshold Circuits*, ECCC TR21-002 revision 1, discuss using robust polynomials to feed constant-error protocols into polynomial approximations, following Sherstov. Section 8 supplies the needed estimates directly, truncating the products by weighted total order.
- **Håstad**, *The Shrinkage Exponent is 2*, SIAM J. Computing 27 (1998), 48–64, DOI `10.1137/S0097539794261556`. As restated in Tal 2014, Theorem 1.1, the independent-restriction bound has terms $O(p^2(1+\log^{3/2}\min\{1/p,L\})L+p\sqrt L)$. Tal reports the earlier Andreev bound as $\Omega(n^3/((\log n)^7 2^{(\log\log n)^3}))$. Neither the exact exponent nor the parity obstruction is claimed here as new.
- **Tal**, *Shrinkage of de Morgan Formulae by Spectral Techniques*, FOCS 2014, ECCC TR14-048 revision 1, Theorem 1.2, Lemma 7.1 and Theorem 7.2. The independent bound is $O(p^2L+p\sqrt L)$. The one-live-per-row argument gives (4) and the original Andreev bound $\Omega(n^3/(\log^2 n\log\log n))$. The initial ECCC abstract has a different power of $\log\log n$. Lemma 5.3 supplies the part needed here and follows the spectral proof strategy there.
- **Dinur and Meir**, *Toward the KRW Composition Conjecture*, Computational Complexity 27 (2018), 375–462, DOI `10.1007/s00037-017-0159-x`. In ECCC TR16-035 revision 1, Theorems 1.1–1.2, the top-down argument gives $n^{3-o(1)}$ for Andreev and $L(f)L(\oplus_n)/2^{\widetilde O(\sqrt{m+\log n})}$ as a lower bound on the composition for $m$-bit $f$. Its structural conclusions go beyond a numerical size inequality. We use spectral transfer and make no improvement to their structural result.
- **Meir**, *Toward Better Depth Lower Bounds: A KRW-like Theorem for Strong Composition*, FOCS 2023, arXiv `2306.00615v5`, **formal** Theorem 3.1. For every nonconstant $m$-bit $f$ and every $n$ there is an $n$-bit $g$ with strong-game cost at least $\log L(\mathrm{KW}_f)+n-(1-\gamma)m-O(\log(mn))$ for some $\gamma>0.04$. The formal version uses log leaf count. The row constraint is essential to the statement. Chukhin, Kulikov and Mihajlin, STACS 2025, DOI `10.4230/LIPIcs.STACS.2025.26`, obtain $m^{3-o(1)}$ leaves with high probability for strong composition of $m$-bit XOR with a random $\log m$-bit function. Neither transfers automatically to the ordinary game.
- **Tal**, *Formula Lower Bounds via the Quantum Method*, STOC 2017, DOI `10.1145/3055399.3055472`, Theorems 1.2, 4.1–4.2 and 5.5. The amplification there gives $\Omega(\min(a^2,ar/\log r))$, the coded construction $\Omega(N^3/(\log N(\log\log N)^2))$, and the bipartite inner-product bound $\Omega(n^2/\log^2 n)$. These are the comparisons for Theorems 5, 7 and 6 respectively. Our code uses an explicit polynomial evaluation followed by a binary inner product and a direct list estimate. Bogdanov, *Small Bias Requires Large Formulas*, ICALP 2018, Proposition 4, DOI `10.4230/LIPIcs.ICALP.2018.22`, also achieves the earlier coded scale.
- **Reichardt**, *Reflections for Quantum Query Algorithms*, SODA 2011, arXiv `1005.1601`, supplies the classical $O(\sqrt s)$ approximate-degree route via query complexity. The flow constraints and spectral filter above are in the tradition of span programs. The extra ingredient for (1) is the absolute matrix estimate with a bounded total certificate cost on arbitrary trees.
- **Lee and Zhang**, *Composition Theorems in Communication Complexity*, arXiv `1003.1443`, give the strongly balanced tensor method used in §6. **Kabanets, Koroth, Lu, Myrisiotis and Oliveira**, *Algorithms and Lower Bounds for De Morgan Formulas of Low-Communication Leaf Gates*, CCC 2020, Theorem 1(1), DOI `10.4230/LIPIcs.CCC.2020.15`, give in the two-party case a denominator containing $(R+\log n)^2\log^2(1/\epsilon)$ for generalized inner product, where $R$ is the leaf cost at their small error. For constant-error protocols §8 removes the additive logarithm and retains the $\log^2(2/\epsilon)$ advantage dependence. The deterministic specialization of §6 has $(c+1)^2\log^2(2/\epsilon)$ for ordinary inner product. The multiparty result is outside this comparison.
- **Nečiporuk**, *A Boolean Function* (1966), and the survey in **Grosshans**, *The Limits of Nečiporuk's Method and the Power of Programs over Monoids Taken from Small Varieties of Finite Monoids* (2018), Ch. 2, give the $\Theta(n^2/\log n)$ method scale for arbitrary binary bases. Section 1 isolates the leading constant of a particular fractional information statistic. **Filmus, Meir and Tal**, *Shrinkage under Random Projections, and Cubic Formula Lower Bounds for AC0*, Theory of Computing 19(7), 2023, DOI `10.4086/toc.2023.v019a007`, use tailored random projections for an explicit AC0 function. Our elementary test on signed projections is compatible with their quadratic shrinkage and gives no AC0 improvement.

## 10. Reproduction

From the repository root run

```sh
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -W error -B rhofloor/sketches/blueprints/seam_38h_breaking_hastad_n3_formula_barrier/probe_seam38h.py)
```

The [probe](probe_seam38h.py) uses only the standard library and deliberately fails under optimized Python with assertions disabled. A successful run checks the finite identities and reports counts for all eight loops. It cannot certify asymptotics, publication priority or the full proofs.
