# Seam 33A · Scalar counting by projected signed contraction

Stage 1. [Exact arithmetic audit](probe_seam33a.py). All clocks below are deterministic. An exponent $w$ means $O^*(2^w)$ bit operations, hiding polynomial factors in the explicit dimensions and description. Counts of gates refer to the supplied program. No claim of minimality or of priority is intended.

## Results and scope

| Task | Exponent or conclusion |
|---|---|
| Single bit, $s$ ANDs, free affine operations | At most $(23210/28371)s$ by the inherited single counter. In particular **below $.827N$** at $1.01N$. |
| Paired bit, $s$ **total** binary gates | At most $2(s+1)/3$ by cutting repeated wires. This includes arbitrary binary truth tables. |
| Paired bit, Seam 32A version A | Exact below $.96N$ for all sufficiently large descriptions of that form, using the earlier control shortcut. |
| Paired bit, version B | Exact below $.9994N$ for a high-probability subclass, **uniformly in offsets, raw wiring and readout masks** given the internal block test. This intersects the hard family of 32A. |
| Paired bit, arbitrary older wiring with independent dependence on the last two products at all but $O(1)$ rows | Exact below $.998N+O(1)$ at $s\le1.01N$. More generally save $.012$ per qualifying row against the core size. |
| Paired bit, arbitrary wiring outside certified dense blocks | Save $.021$ per row of these blocks against the core size. An entirely covered core at $1.01N$ costs below $.989N$ before any extra readout cost. Uniform certification is possible in polynomial time for logarithmic blocks. |
| Arbitrary depth, three groups of seed coordinates | An alternative exact saving above $.19a-2e$ against the seed width, for smallest group size $a$ and $e$ exceptional multiplications in §2.4. Applies down to $a=\omega(\log N)$. |
| All translated pairs, free XOR, $s=1.01N$ | **Open here**, even at error $1/6$. No new unrestricted Williams lower bound follows. |

The single and paired questions have different answers under the available proofs. With constant error and randomness, direct independent sampling would work even on much larger programs. The issue is a uniform deterministic clock. Also, in the multiplicative model a slot can contain the parity of every earlier gate. A bound on average fan-out in the total-gate model does not carry over.

The new separation uses a signed sum on a common projected value, together with a moment of **formal differences**. The moment is computable on short blocks without the raw masks. A high-moment argument handles all incoming differences at once, even for dense pairs of slots. A deterministic local inequality gives a different way to control the same cost. The method can still enumerate many difference words. Its gain comes from integrating the unfixed products on each word and from collapsing the entire output computation into one projected character table. It never needs the output to be simple on large affine pieces of the input.

**Provenance.** The base is 8e930a5776e0155a9e57bab58bb0bee205bf45de. Seam 32A below means the separately supplied Stage 1 report “Counting a difference on affine pieces”, §§1.3, 3–4. Internal mathematical inputs are [22A §4.1](../seam_22a_dual_fourier_past_1p185_and_paired_3n/SEAM_REPORT.md), [24A §1](../seam_24a_paired_mc_past_1p5n_and_low_corr_pcp/SEAM_REPORT.md) and [26A §§3–4](../seam_26a_wide_bypass_mc_propagation_paired_and_global_signed_pcp/SEAM_REPORT.md). The inherited arithmetic is summarized below. The all-flat lower bound is taken from 32A.

## 1. First attack · Apply a scalar projection to the hard examples

### 1.1. The contraction

Work over the Boolean ring for bit expressions, and over the rationals for sums. Write $\chi(v)=(-1)^v$. Choose coordinates $(t,x)$ with a nonzero shift toggling $t$ by taking the shift as the first basis vector and completing it. For a zero shift the answer is zero. There are $n=N-1$ independent remaining bits. The same analysis allows two affine seed maps with common linear part, arbitrary constants changed in every slot, and different affine output masks.

Compute the normalized sign of $C_0(x)+C_1(x)$ and return half of one minus that sign mean. Cut after $L$ of the products, calling their first trace $z$ and their difference $d$. In this section **formal** $d$ is a summation index. In row $i$ write $U,V$ for the first operands, affine on $(x,z_{<i})$, and $\alpha,\beta$ for the changes, affine on $d_{<i}$. They have no raw $x$ part.

* If $\alpha=\beta=0$, only $d_i=0$ is allowed. Keep the equation $z_i=UV$.
* Otherwise allow both bits $d_i$. For a fixed choice impose
\[
  d_i=\beta U+\alpha V+\alpha\beta,\qquad
  z_i=d_i U\quad(\alpha=1),\qquad
  z_i=d_i V\quad(\alpha=0).
\]
Use just the indicated one of the two $z_i$ equations. Multiplying the first identity by the indicated operand proves equivalence to the two original products, including when both changes are one.

A prefix satisfying just the allowed-bit rule always extends formally. No claim is made that it extends to an input. Let $u$ be the number of inactive rows on a full word. All other constraints are affine. Once they are solved the $u$ products may form cycles. They need a cyclic counter.

Take a basis of the restrictions of all suffix operand and readout forms to $(x,z)$, ignoring constants and later trace columns. Write $B$ for its matrix and $k$ for its rank. On a fixed $d$, both tails are functions of the **same** $y=B(x,z)$ with different known offsets, including the trace columns of $B$ applied to $d$. This statement follows by substituting each slot in order. Delete common cancelling output terms first when possible. A more economical supplied factorization through any such $B$ works as well. Set
\[
  G_d(y)=\chi(C_0(y)+C_1(y;d)),\qquad
  \widehat G_d(a)=2^{-k}\sum_y G_d(y)\chi(a\cdot y).
\]
Here the two $C$ symbols denote evaluation of the tails. A right inverse to $B$ suffices for constructing the table even at values never attained by the true program. The desired sign mean is
\[
  2^{-n}\sum_{d\ \mathrm{allowed}}\sum_a\widehat G_d(a)
       \sum_{(x,z)\ \mathrm{feasible\ at}\ d}\chi(a\cdot B(x,z)).       \tag{1}
\]
Indeed Fourier inversion holds pointwise and every raw input has exactly one joint trace. The table can be transformed in $O^*(2^k)$ time and space by iterated sums and differences. In a streaming variant one pays twice the table exponent to recover coefficients separately. At the full cut the readout is a known single character, so take **zero table cost** even for unequal affine masks.

There is one frequency match on the remaining coordinates. For a cyclic system in free variables $w$ with triples $(Z_i,A_i,B_i)$ and phase $\ell$, the graph indicator has coefficients $F(l,a,b)/4$, where
\[
 F(0,a,b)=2[a=b=0],\qquad F(1,a,b)=\chi(ab).
\]
Summing the four valid graph points proves this formula. On $v$ free bits with $u$ triples, sum products of $F$ with the sign of the combined constants, times $2^{v-2u}$, subject to
\[
 \bar\ell+\sum_i (l_i\bar Z_i+a_i\bar A_i+b_i\bar B_i)=0.             \tag{2}
\]
Bars drop constants. In particular (1) does not force separate raw matches for the two sides. A shared balanced bit has individual sign means zero and paired sign mean one. Its contributions would disappear under two separate matches.

### 1.2. The cost measure

Use the inherited exponent $\gamma_c u$ for (2) with $\gamma_c=18221/20000$. The finite probe uses direct orthogonality and primal splits to check the kernel, and checks the numerical recurrences independently. Details of the fast bound are in §4.

On an allowed path give a fair bit to each active position and zero to every inactive one. Its formal probability is $2^{u-L}$. Set
\[
 z_* =941/1000>2^{\gamma_c-1},\qquad W=\mathbb E_{\rm formal} z_*^u .
\]
Writing $z_*$ as $z$ in moment calculations only, the total charged work satisfies
\[
  2^k\sum_d 2^{\gamma_c u(d)}
   =2^{L+k}\mathbb E_{\rm formal}2^{-(1-\gamma_c)u}
   \le 2^{L+k}W .                                                   \tag{3}
\]
Every internal node can be charged to a descendant at polynomial overhead. Compute the moment neither by sampling real inputs nor by assuming random values for true products. The formal distribution is a device for counting work. This distinction permits **adversarial raw wiring**. The valid-word identity is inherited from 22A. The next bounds on its discounted sum are the main change.

### 1.3. A block uniform over all incoming states

Fix a contiguous block of $b$ rows in the core. Include only coefficients on earlier products **inside** this block. Once the past is fixed, everything else in the two changes is a string $c$ of $2b$ constants. Write $W_c$ for its formal moment using just these rows. Call the block certified if
\[
                 \max_c W_c\le \rho^b,\qquad \rho=1971/2000.
\]
One direct test costs $O^*(8^b)$ by trying every offset and branching on the active bits. It uses polynomial space and rationals of polynomial bit length. If desired, restrict the maximum to a certified superset of the incoming states. With disjoint certified blocks covering $B_*$ positions, successive conditional expectation gives
\[
              W\le \rho^{B_*}\le 2^{-.021 B_*}.                      \tag{4}
\]
To see this, bound the future uniformly given the whole past, then integrate the current block. Uncertified rows contribute at most one. No product assumption about actual inputs or about neighboring blocks is involved. One can precompute good intervals of bounded length and maximize covered length by a prefix dynamic program. The tests cost polynomial time at lengths $O(\log N)$, with a potentially huge constant.

**A short deterministic certificate.** Group successive rows in pairs. Allow any first row. On the second require that the two changes both equal $d_{i-1}+f$, with $f$ any affine expression in earlier differences and a constant. This is checked by row equality, and the two full operands may still have distinct raw parts. If the first row is inactive the pair pays at most $z$. Otherwise its fair bit makes the second row inactive with probability exactly half, so the pair pays at most $(1+z)/2<\rho^2$. This works under every incoming state although the two incoming offsets on the second row are linked. It gives a simple explicit class with arbitrary first rows and arbitrarily dense earlier terms at the strong rate in (4). Invertible slot changes allow the same test whenever the second change pair ranges over a fixed line through zero and its coefficient on the immediate past is nonzero.

**Uniform random-block theorem.** Take all the internal strict triangular coefficients independent and fair in both slots. The failure probability of the displayed certificate is at most $2^{O(1)-\Omega(b)}$. The asymptotic constants in this proof are large. The statement gives simultaneous robustness to arbitrary other rows, raw coefficients and offsets chosen even after seeing these internal matrices.

Here is a proof with an explicit finite bound. Write $r=(3+z)/4$, $K_0=10000$, $H=100\cdot 2^{K_0}$. For one fixed offset run $K_0$ independent formal paths using the **same** random matrix. Before each row let $D$ be the binary rank of their past words, $m=K_0-D$. Multiply the accumulated weight $z^{\text{total inactive}}$ by $H^m$. We claim that the conditional expected multiplier is at most $r^{K_0}$.

Choose $D$ paths whose pasts form a basis. Both new row evaluations on them are uniform and independent, since the two random coefficient rows are fresh. Their expected discount product is $r^D$. Condition on all new row evaluations and all next bits for the basis paths. The extra paths' evaluations are then fixed. Among these $m$ extras let $j$ be active. Rank stays unchanged only if every new extra bit agrees with the linear combination prescribed by its past. The active extra bits are fresh, so this conditional probability is at most $2^{-j}$, even if some pasts are equal or zero. A rank increase divides the potential by $H$. For $m>0$ the conditional factor beyond the basis discount is at most
\[
 z^{m-j}(2^{-j}+H^{-1})\le z^m+H^{-1}\le r^m .
\]
The last inequality follows from $r-z>1/100$ and $r\ge1/2$, using $r^m-z^m\ge (r-z)r^{m-1}$. For $m=0$ there is no extra factor. This proves the claim, with the current basis discount averaged last.

Initially the potential is $H^{K_0}$, and its final rank factor is at least one. Conditional on the wiring the paths are independent. Consequently
\[
 \mathbb E_{\rm wiring} W_c^{K_0}\le H^{K_0}r^{bK_0},\qquad
 \Pr[\max_c W_c>\rho^b]\le H^{K_0}\big(4(r/\rho)^{K_0}\big)^b.          \tag{5}
\]
The base in parentheses is strictly below one by an integer comparison. This explains why a first moment for one fixed shift is insufficient for the uniform assertion. The proof does not claim a small finite threshold at which (5) is useful.

For a growing interval of fully random dense rows one can either use (5) directly for a running-time guarantee, or partition it into blocks of length $\lceil\log_2 N\rceil$ and certify them. Even a vanishing *fraction* of bad blocks suffices. Their expected fraction tends to zero by (5), hence the lost fraction is $o(1)$ with high probability by Markov. To get exponentially small failure probability for a single interval and also certify deterministically below the main clock, use a fixed number of nearly equal blocks of length at most $N/5$ and pay at most $.6N+O(1)$ in the test exponent. This works at the linear sizes considered here. Another entirely deterministic family uses a fixed sufficiently large block size, searching once for a passing matrix by finite enumeration and repeating it with arbitrary cross-block wiring. The unbounded search for the first such size terminates by (5). Verifying given blocks is usually preferable.

### 1.4. What this buys on 32A

Recall the parameters for sufficiently large multiples $N$ of 100,
\[
 \begin{split}
 s&=101N/100,\quad m=N/2,\quad K=4\lceil\log_2 N\rceil,\quad
 J=\lfloor N/(5000K)\rfloor,\quad M=\lfloor N/50000\rfloor,\\
 L&=s-6M-4-JK,\quad \ell=L-m-1,\qquad
 q_A=\lfloor .022N\rfloor,\quad q_B=\ell-\lceil .001N\rceil .
 \end{split}
\]
The first bank consists of $z_i=(U_i+t)V_i$. Then comes $(R+t)(T+\sum z_i)$, denoted by $G$, followed by $\ell$ products. The first $q$ have two dense old-product masks, the remaining ones have first operand $A_i+t$. The second slots contain $G$. All new masks on earlier members of the dense run are fair and independent. The $L$ products form the core. The output has a common part $\sum z_i+t\sum V_i$, three cubic sums of $M$ terms multiplied together, and $t$ times a sparse sum of $J$ products of $K+1$ masks. These masks are affine on the core. The last computations cost
\[
                         1+6M+2+JK+1 .
\]
The common part cancels exactly for the designated toggle. Discard it **before** taking the boundary rank. The remaining suffix on either side factors through the same at most $9M+J(K+1)$ core masks. In particular it costs this many bits in (1), once. The new sign table handles arbitrary dependence among the masks.

For B the $q_B$-run satisfies the hypotheses of (5). The forced coefficient of $G$ belongs to the incoming offsets, outside every tested internal matrix. Use three nearly equal blocks. Their tests cost at most $.6N+O(1)$ and fail with exponentially small probability. On success (1)–(4) give exponent
\[
 L+9M+J(K+1)-.021q_B
 =1.01N+3M+J-4-.021q_B .
\]
Here $q_B/N\to .50868$, giving the limiting ratio $.99937772<.9994$. No assumption about the frequency sparsity of the final sign or the rarity of its sparse correction was needed. Running (3) through the entire readout with its single final character is another option, giving limit at most $1.01-.021(.50868)=.99931772$ and polynomial space. The table version also handles an arbitrarily expensive polynomial-time decoder of the same narrow projection, where the latter count of product gates might be useless.

The 32A raw rank conditioning has probability bounded below. Its other stipulated high-probability properties therefore coexist with (5). In particular the same **single difference bit** can require $2^{N-O(\sqrt N)}$ adaptive affine pieces for quadratic prediction at mass error $1/6$ by 32A §3.7, yet admit the exact scalar count above. One may specify a deterministic infinite sequence by including the three block checks among the finite search tests of 32A. The proof supplies no fast construction of all the other hard properties. It also does not place 32A's original lexicographic minimizer in the new exact-count subclass. If promised just the earlier family with its explicit full disagreement tolerance, returning $7/32$ already has the promised accuracy at large widths. That observation alone would give no useful solver for unfamiliar readouts.

For A a stronger estimate is available from 32A §1.3. Pin the rank-$b$ list of the $\ell-q_A=l$ raw controls in both copies, with $b\le l$. Their products then become affine combinations of inputs and previous gates. One first-bank computation serves both sides since the corrections are the affine $V_i$. Compile the difference with at most $m+2(s-m-l)$ products. The earlier single counter even at the weakened rate $17/20$ gives
\[
 b+(17/20)(m+2(s-m-l))\le(.950624+o(1))N .
\]
This controls the **two evaluations together**. The single acceptance mean on A or B, including on atypical descriptions, is covered by the unrestricted single counter.

## 2. Second attack · How much structure can be removed?

### 2.1. A local deterministic certificate with arbitrary dense older terms

Say a position $i\ge3$ is good when the two-by-two submatrix of its two trace rows on columns $i-2,i-1$ is invertible. All other entries are arbitrary. Let $g$ count good positions among $L$. The same $W$ in (3) satisfies
\[
                            W\le 2^{-.012g}.                          \tag{6}
\]
There is no randomness in this test. Invertibility is unchanged by any invertible rebasing of the two difference rows. Try any given topological orders, charging for the trials.

Let $I_i$ be the formal inactivity indicator, $Z_i=\mathbb E z^{\sum_{j\le i} I_j}$, $Z_0=1$,
\[
 P_i=\mathbb E z^{\sum_{j<i}I_j} I_i,\qquad p_i=P_i/Z_{i-1}.
\]
Thus $Z_i/Z_{i-1}=1-(1-z)p_i$. For good $i$, conditioned up to $i-3$, there is exactly one target pair of next bits that would make $i$ inactive. Retain only outcomes in which both intervening rows are active and hit the target. On unrestricted fair draws their target probability would be $1/4$. Lose at most $1/4$ times the indicator of inactivity at $i-2$. On the retained first step, lose at most $1/2$ times the probability that the first bit hit but $i-1$ was inactive. The weights through $i-3$ are unchanged on the retained steps. This proves
\[
 P_i\ \ge\ Z_{i-3}/4 - P_{i-2}/4 - P_{i-1}/2 .
\]
The final subtracted term may overcount inactive histories. Divide by $Z_{i-3}$ and use monotonicity of $Z_j$ to get
$4p_i+2p_{i-1}+p_{i-2}\ge1$. Summing gives $7\sum p_i\ge g$. Now
$W=\prod_i(1-(1-z)p_i)\le\exp(-(1-z)g/7)$.
The claimed constant follows from $\ln 2<.7$ and $.059/7>.012\cdot.7$. The first inequality already follows from four nonconstant terms of the exponential series.

At the full cut this gives an exact exponent $s-.012g$. Thus $g\ge .84N$ suffices at $1.01N$. With $g=s-O(1)$ the ratio is bounded above by $.99788+o(1)$. In the certified-block method $.48N$ covered positions suffice since $.021\cdot .48>.01$. We can combine the methods on disjoint intervals by counting only last-two tests entirely inside their respective intervals. These are **sufficient** counts. The argument does not turn rank two somewhere in the past into rank two in the specified columns.

A sublinear version follows without changing any cutoff. For example at $N$ divisible by 100, take $s=1.01N$, $g\ge \lceil 5N/6\rceil+\lceil N^{1/3}\rceil$. Then the guaranteed saving is $\Omega(N^{1/3})$. More generally (1) works as soon as
\[
       N-L-k+.021B_*+.012g=\omega(\log N)                            \tag{7}
\]
and certification itself fits that clock. Polynomially many interval trials do. One can use a work limit and fall back to direct counting on failures. A running-time condition is never treated as an estimate of the mean.

### 2.2. Total binary size

For an ordinary $B_2$ circuit let $s$ now count **all** binary gates. Prune to the output cone, absorb constants and unary operations, and let $l$ be the number of used input nodes in a cone with $s'$ gates. When the output is a literal it is immediate. Otherwise the $2s'$ incoming wires pay at least one occurrence of each of $l+s'-1$ nonroot nodes, counting duplicate slots. Thus at most $s'-l+1$ of these nodes are used twice or more.

Guess the ordered pair of values at every such node. Cut its outgoing edges and put these constants into their slots. Count the defining subtree of every cut node once, checking the pair at its root. At the output count disagreements. Each remaining component is a tree. Propagate four-entry tables of pair counts, combining the children by the same gate on each side. Distinct unfixed input leaves now represent disjoint raw bits, with two choices $(x_i,x_i+\delta_i)$ each. Multiply component counts and sum over guesses. Each original assignment supplies exactly one guess. Return the count divided by $2^l$. This costs
\[
                   \min(l,2(s'-l+1))\le 2(s+1)/3 .                  \tag{8}
\]
This version uses the original independent input coordinates. An arbitrary common affine substitution with repeated inputs would require counting the new wires or analyzing the induced correlations. A program of $s$ free-XOR products can have quadratically many uses in its trace matrix. Applying (8) with just those $s$ products would be incorrect.

### 2.3. Symmetric polynomial compression with an actual cost for every call

Suppose the requested bit is the OR of $r$ violations, perhaps many projected comparisons. For $r\ge2$ let $d=\lceil2\sqrt r\rceil$, $h$ the number of violations and $T_d$ the Chebyshev polynomial of the first kind. Use
\[
   P(h)=\frac{T_d((r+1-2h)/(r-1))}{T_d((r+1)/(r-1))}.
\]
Then $P(0)=1$ and $|P(h)|\le1/9$ at the other integer weights. Indeed $T_d(\cos v)=\cos(dv)$ and $T_d(1+x)\ge1+d^2x$ for $x\ge0$, the latter by $\sinh(dv)\ge d\sinh v$ in the half-angle formula. Handle $r=0,1$ directly. The recurrence with coefficients $2X,-1$ constructs rational data of polynomial bit size.

Expand $1-P$ in products of the **violation signs**, using $h=(r-\sum_j\chi(V_j))/2$. Multiplication by a sign toggles a subset, so building the polynomial costs a polynomial times $\sum_{i\le d}\binom ri$, interpreting out-of-range terms as zero. Each term requires only one parity of at most $d$ violations. Exact expectations give additive error at most $1/9$ after the signed sum, without coefficient error accumulation. This is useful even for an arbitrary pattern of simultaneous violations.

For example, if the violations are cubic Boolean products of affine outputs of **one** shared $s$-gate program, any needed parity compiles with at most $s+2d$ products. For $r=o((N/\log N)^2)$ this gives $(23210/28371)s+o(N)$ at polynomial description size. Another case is a list of affine disagreements on the **same two** traces. Each parity then changes only the output masks in the paired counter. The subset overhead can be avoided there by the small-bias test of 32A §2.2. If each violation instead invokes independent projected copies, naive compilation can cost $\Theta(ds)$ already. With smaller errors on individual estimates one must also charge absolute coefficient mass. A polynomial for testing a list of violations is different from a filter for a unique trace among exponentially many candidates, as §3 shows.

### 2.4. Three groups and non-affine elimination

Here is a second independent way to reach the superpolynomial-savings threshold. Partition $n$ independent seed coordinates into three groups of sizes $a\le b\le c$, $a+b+c=n$. One can also enumerate extra seed bits first at their exact cost. A pair can be compiled by keeping both copies with the shared seed and XORing the readouts. Carry each wire as an XOR of three functions supported respectively on group pairs $XY,YZ,ZX$. Raw affine forms have such a representation.

At a product distribute the two sums. If every present cross product depends on at most two groups, keep the representation. It suffices to track syntactic supports and use a shared DAG for the three components per wire. Split individual singleton or constant components out if useful. In particular the product of two raw affine forms always succeeds. At a failing row with operands $U,V$, enumerate a bit $w$ for $U$, propagate $wV$, and enforce the guess by
\[
                           [w=U]=\tfrac12\sum_{m=0}^1\chi(m(w+U)).
\]
The accumulating sign remains a product of three pair signs. $U$ can be nonlinear on all three groups. Its equality test is integrated by the formula, with no requirement of a raw affine restriction. A branch may simplify later supports. Let $e$ bound the number of failures on any branch. The recursion has at most $4^e$ leaves, including all check characters. Each input supplies exactly one correct sequence of guessed bits, and invalid guesses have net weight zero when their characters are summed.

Each scalar is now a rectangular matrix trace $\sum_{x,y,z}A_{xy}B_{yz}C_{zx}$. Partition the long axes into blocks of size $2^a$. For each of $2^{b+c-2a}$ block pairs, multiply two square matrices by the seven-product recursion and take the entrywise inner product against the transpose of the third. The standard identity is implemented in the probe. Its recurrence gives $7^a$ scalar products with additions within the same exponent. The resulting exponent, including table creation on demand, is
\[
                  n-(3-\log_2 7)a+2e < n-.19a+2e                    \tag{9}
\]
for $a>0$. Intermediate integers have polynomial bit length, and one block at a time takes $O^*(2^{2a})$ storage. For instance $a=\lceil n^{1/3}\rceil$, $e\le a/20$ gives $\Omega(n^{1/3})$ savings without a restriction on the depth inside group pairs. This handles arbitrary product budgets on those components. It is enough to have one successful decomposition in a polynomial list of trials. No efficient optimization over all decompositions is assumed.

This argument also works for the parity calls in §2.3 if their subset overhead fits the saving. The [Alman–Williams probabilistic-polynomial approach](https://arxiv.org/abs/1507.05106) motivates trying to reduce the inner dimension by sparse features. Its randomized algorithm for symmetric comparisons does not supply a deterministic polynomial distribution for an arbitrary deep network of parity masks. In (9) many gates can fail the support test. Just one dense mixed product reused as an operand in many positions can spoil an unmodified support analysis. Below we test the alternative of first approximating the final bit by low-degree or low-rank features.

## 3. Third attack · A scalar obstruction that still has a fast count

Here is one explicit family separating several of these procedures from a deeper scalar calculation. The following are barriers for **specified information and costs**. In particular the two descriptions are visibly different. The lower bounds say nothing about an algorithm that inspects how they differ and changes representation.

### 3.1. Wiring at equality, with two active outputs

Let $m\ge6$ be a multiple of six, $N=100m$, $s=101m$. Use $t,h,u,v,w$, two $m$-bit strings $X,Y$ and $98m-5$ further independent raw bits $R$. Write $A=X+Y$, and list
\[
                    A_1,\ldots,A_5,\ X,\ R .
\]
Split this list into consecutive paths $P_0,P_1$ of length $99m/2$ each. Thus the first five entries reappear as linear forms used by the modular test, and the other path coordinates are independent even given $A$. Put $B=99m/2-1$. Form for each path $P$ the $B$ products
\[
       z_i=(P_i+t)P_{i+1},\qquad
       Q(P)=\sum_i z_i + t\sum_i P_{i+1}.
\]
One more product per path pays for the correction. Thus $Q(P)=\sum_iP_iP_{i+1}$ is invariant. Add to $Q(P_0)$ the parity of $P_1$, and to $Q(P_1)$ the parity of $P_0$ excluding its first five entries. Call the resulting bits $H_0,H_1$. Use one product for $H=H_0+h(H_0+H_1)$. Every path product occurs in a later operand.

With $y_i=A_i+t$, compute $T=[|y|\equiv0\bmod 3]$. After two digits the bits $p=y_1+y_2,q=y_1y_2$ indicate residues one and two. For digits 3 through $m-1$ update simultaneously by
\[
        p'=p+y_i(1+q),\qquad q'=q+y_i(p+q).
\]
At the last digit take $T=1+p+q+y_m(1+p)$. This uses $1+2(m-3)+1=2m-4$ products. For $\eta\in\{0,1\}$ take
\[
      C_\eta=H+(u+t)(v\lor w)T+\eta t.                               \tag{10}
\]
The OR and the two further products cost three. The total is
\[
           2B+2+1+(2m-4)+3=101m.
\]
No input is appended to raise the budget. The parity on the opposite path also makes each endpoint exactly balanced. The modular main term fires on either side with probability $3\Pr[T=1]/8$.

### 3.2. Failure of the full boundary charge and of marginal information

Only the $h$-selector, the product in the OR and the last product can lack an operand whose difference is identically one by its raw $t$ coefficient and absence of trace terms. In the specified order every prefix therefore has $W\ge z^3$. Even the undiscounted number of allowed words at length $L$ is at least $2^{L-3}$, since no path probability exceeds $2^{3-L}$. Both the uniform block and local tests must respect this.

Consider (1) with the syntactic basis of **all** suffix restrictions in this order, charging the full transform per formal word. Initially its raw rows span $N-1$ dimensions. Indeed the paths cover $X,R$, the modular computation supplies $A$ and the selectors supply the other four variables. Projecting onto the raw columns only gives a lower bound on the boundary rank $k_L$. Erasing $j$ successive path edges loses at most $j+1$ vertices on that path, including when exhausted. Charge the two possible end effects once. The correction and $h$-selector cost at most one raw direction apiece when erased. After the paths, among modular and selector rows only the first product and $vw$ can lose two raw directions in one step. Thus
\[
                         k_L+L\ \ge\ N-5 .
\]
At the full cut the zero-cost single-character convention also respects the inequality. The direct full-table price is at least $2^{N-O(1)}$ for **every** such cut. This is a statement about building those tables or their estimated cost. It allows fast computation when common terms are cancelled first, or when the final character sum is contracted more economically. It does not cover all gate reorderings, pruning before table creation or recurrence bounds on other methods.

Now retain the full collection of **separate endpoint** real moments against raw polynomials of degree less than $99m/2-5$. These transcripts agree exactly between $\eta=0,1$. Freeze $h$ and change from $(X,Y)$ to $(X,A)$. In a raw Walsh monomial each original coordinate involves at most one of the $X,R$ coordinates in this basis. For either value of $h$, the unselected path supplies at least $99m/2-5$ independent parity coordinates outside the selected path and $A$. One is missing from the monomial. Flipping it negates the endpoint sign and preserves the monomial. Thus all those sign moments vanish. The same holds for linear combinations, including polynomial moments of the bit after using idempotence. Raw moments alone are common. This proof allows an arbitrary nonlinear decoder of the transcript. A joint endpoint moment would already include the desired statistic and is explicitly excluded.

There is a related obstruction for the per-bin endpoint predictability test of [26A §4](../seam_26a_wide_bypass_mc_propagation_paired_and_global_signed_pcp/SEAM_REPORT.md). Freeze $A,h,u,v,w$ in the independent coordinates. The selected path contains a free consecutive subpath of length at least $99m/2-5$. Its quadratic has polar rank twice the floor of half the length. For example the zero-kernel equations on a path set even positions to zero and odd positions equal, with an endpoint forcing zero for even length. Remaining terms are affine. A quadratic of polar rank $2b$ has maximum absolute normalized Walsh coefficient at most $2^{-b}$ by squaring and averaging its derivative. On each fiber a $k'$-product observation circuit, $d'$ affine labels of its raw and trace variables, an affine readout mask of that same circuit and arbitrary label decoding therefore have correlation at most
\[
                  2^{k'+d'/2-\lfloor(99m/2-5)/2\rfloor}
\]
with either endpoint. To justify the observation factor, expand a character of the labels and mask backwards. Each active AND in the sign has four terms of absolute value $1/2$ each. The total absolute Walsh weight increases by at most a factor two per product. The sign of the decoder has absolute coefficient sum at most $2^{d'/2}$ by Parseval. Average over the frozen variables. This is a direct Fourier bound on the scalar observations. When the exponent tends to minus infinity, even the optimal per-bin majority has negligible advantage. The expected maximum of the two conditional sign magnitudes is bounded by their sum in expectation, so the marginal interval radius tends to $1/2$. A mask computable for free from the full target trace is outside this observation budget.

### 3.3. An exact failure of low-degree signed graph filters

Lift both traces by giving each product an independent residual $e_i^\kappa$ added to its prescribed Boolean value. At fixed raw seed this change of variables between arbitrary traces and residuals is a bijection by triangularity. The true graph is the all-zero vector. Write $F(x,e)$ for the resulting paired sign, where $x$ includes the selector bits other than $t$.

For $j=0,1$ let $M_j$ include, on **each** side, the $B$ path-edge residuals for $P_j$, its correction product, the product selecting the common mask with $h$, and the final product of the main readout. Thus $|M_j|=2B+6=99m+4$. With $h$ fixed, flipping any one residual in $M_h$ negates $F$. The unselected path cancels from the multiplexer even in the presence of faults. This gives a sharp statement for linear estimation by signed filters in the residual coordinates.

For any real multilinear filter $P_x(e)$ of degree below $99m+4$, even with arbitrary raw-dependent coefficients,
\[
                 \mathbb E_{x,e} F(x,e)P_x(e)=0 .                    \tag{11}
\]
A missing selected bit cancels every monomial. This also applies to any combination of residual characters each omitting some selected bit on each relevant raw fiber. The sign mean at zero faults has magnitude $1/2-2^{-m}$ by §3.5. No rescaling of (11) meets the bit tolerance. In particular Chebyshev filters of the number of incorrect lifted rows fail in this degree range.

**Attainment at the next degree.** Write $\chi_M(e)$ for the sign of the parity on $M$. Multiply by $\chi_{M_h}$ to remove every specified additive fault. The two inputs to the last AND on each side have independent uniform additive errors from the final residue computation and the selector $(u+t)(v\lor w)$. Conditional on all remaining errors, each resulting AND therefore has sign expectation $1/2$. The unfaulted common terms cancel, leaving $\chi(\eta)/4$ for the filtered mean. One can even use the raw-independent signed polynomial
\[
              P(e)=\chi_{M_0}(e)+\chi_{M_1}(e)-1 .
\]
It equals one at zero, and only the correct character contributes on either raw fiber. The degree is exactly $99m+4$. Its bit estimate has error $1/8-2^{-m-1}<1/6$. This establishes the **minimum degree** to reach this tolerance by the displayed linear statistic on (10), without requiring positivity. It has no implication for arbitrary postprocessing that can inspect the description.

There is also a normalization issue with probabilistic tests for zero. A nonnegative acceptance filter equal to one at zero and with false positive mean $\epsilon$ on the other $2^j-1$ residuals contributes spurious mass $(2^j-1)\epsilon$ when normalized to count one graph point. A test that accepts when $l$ independent uniform binary linear hashes vanish has exactly $\epsilon=2^{-l}$. For uniform mass control by that argument $l$ must be at least $j-O(1)$. High-weight parity tests can escape the degree premise of (11). Neither this mass calculation nor the vanishing argument says that all signed high-weight sketches fail.

### 3.4. Probabilistic polynomials and approximate matrix features

The intended output itself is also resistant to certain pointwise compression schemes. Since $m$ is a multiple of three, the two residue-zero tests agree. Thus the difference is
\[
                   D_\eta=\eta+(v\lor w)[|X+Y|\equiv0\bmod3].       \tag{12}
\]

**Binary polynomials.** Here is a finite approximation argument of the Razborov–Smolensky type, with background in [Goldreich's exposition](https://eccc.weizmann.ac.il/report/2023/034/). For any degree-$d$ binary polynomial on the $m$ bits trying to predict the residue-zero indicator with uniform error $\epsilon$, fix the first bit successively to zero and one. On the remaining $l=m-1$ bits of weight $j$, the true answers $(b_0,b_1)$ are $(1,0),(0,0),(0,1)$ for residues zero, one, two. In $\mathbb F_4$, with $\omega^2=1+\omega$, the combination $\omega+(1+\omega)b_0+b_1$ is $\omega^j$. The two restrictions therefore give a degree-$d$ predictor for $\omega^j$ correct on a set of size at least $(1-2\epsilon)2^l$.

Write $z_i=\omega^{x_i}$. On this set a monomial $\prod_{i\in S}z_i$ of degree greater than $l/2$ agrees with the predictor times $\prod_{i\notin S}z_i^{-1}$, of degree at most $\lfloor l/2\rfloor+d$ because each inverse is affine in its bit. All other monomials already have that degree bound. The $z$ monomials span all functions on the cube by invertible affine changes in each bit separately. Restriction is onto functions on the agreement set. Hence
\[
              1-2\epsilon\le 2^{-l}\sum_{i\le\lfloor l/2\rfloor+d}
                                                              \binom li .
\]
For $d=o(\sqrt m)$ the right side is $1/2+o(1)$ by the central binomial estimate. On each setting of the other variables with $v\lor w=1$, fix $Y$ and use $A=X+Y$. Affine substitution and the possible complement preserve degree. The uniform error on (12) is therefore at least $3/16-o(1)>1/6$. This applies also to mixtures by averaging, including pointwise probabilistic binary polynomials. It concerns predicting the bit. A polynomial evaluated solely for its mean need not agree pointwise.

**Real rectangular features.** Suppose a real approximation bounded in $[0,1]$ has mean absolute error at most $1/6$ and on each fixing of the other bits gives an $X$-by-$Y$ matrix of rank at most $D$. On some setting with $v\lor w=1$ the error is at most $2/9$. Complement if necessary, costing at most one rank. Put $f=[|X+Y|\equiv0\bmod3]$, $g=f-1/3$, and let $M$ be the resulting approximant. We have
\[
 \mathbb E M g\ge(2/3)(\mathbb E f-2/9)\ge 2/27 .
\]
In complex arithmetic with a primitive cube root $\zeta$, $g$ is the sum of two conjugate tensor powers divided by three. One base matrix has rows $(1,\zeta),(\zeta,1)$, with singular values $1,\sqrt3$. Therefore $\|g\|_{\rm op}/2^m\le (2/3)(\sqrt3/2)^m$. The nuclear norm of $M$ is at most $\sqrt{D+1}\|M\|_F\le\sqrt{D+1}\,2^m$. Applying the singular value bound to the inner product yields
\[
                       D+1\ge (4/3)^m/81 .
\]
A bounded sum of subexponentially many separated features across this split cannot give that guarantee. Low total degree $o(m)$ in the ordinary raw real variables also gives rank $2^{o(m)}$ after restriction by grouping monomials. This bound applies to a bounded approximating matrix, including one selected from an ensemble of bounded low-rank predictors by average error. It does not exclude exact fast multiplication on exponential matrices, a different seed basis, unbounded estimators, or contraction without reconstructing entries. In particular (9) is a three-group algorithm, outside a general two-group feature lower bound.

### 3.5. The adversary falls to a different contraction

Track the counts of the three residues of a uniform binary word. Start at $(1,0,0)$ and update by $(a,b,c)\mapsto(a+c,a+b,b+c)$ for each independent bit of $A$. The first coordinate after $m$ steps is $(2^m+2)/3$ for $6\mid m$, either by six steps of the recurrence or the root-of-unity filter. The complete scalar is
\[
 \Pr[D_0=1]=\frac34\frac{2^m+2}{3\cdot2^m},\qquad
 \Pr[D_1=1]=1-\Pr[D_0=1].
\]
They differ by more than $1/3$ for all indicated $m$. Thus the identical endpoint moment transcripts in §3.2 cannot give both estimates, and (11) cannot approximate either sign accurately enough. The exact solution is polynomial time and uses a constant number of growing integer counters. Syntactic recognition of this template suffices. No equivalence testing on arbitrary circuits is assumed.

This example is a barrier to specific scalar estimators even at the exact gate ratio. It supplies **no** LPN or other cryptographic hardness result. A general lower bound from a cryptographic assumption would require a reduction in the right direction, with the seed width, visible description, additive gap and time preserved. Pseudorandomness of a few sampled outputs would not imply it.

## 4. Cost audit and the Williams question

### 4.1. Inherited kernels used in (1)–(3)

For reproducibility here is the rank accounting of [24A §1](../seam_24a_paired_mc_past_1p5n_and_low_corr_pcp/SEAM_REPORT.md) in the notation of (2). It is independent of the random-block and local proofs. All arithmetic is exact. Solving affine equations retains the full free-variable multiplicity. Quadratic signs with affine tests can be summed by eliminating variables, using
$\sum_{x,y}\chi(xy+xA+yB+C)=2\chi(AB+C)$
for $A,B$ affine, $C$ quadratic on the other variables. An isolated variable produces twice a zero test on its affine coefficient. With external parameters the answer is zero or a scalar times an affine-space indicator times a quadratic sign. Tests may also be inserted by the two-term character identity. These operations do not create an output partition.

Let $m$ be the number of triples, $D$ the joint homogeneous rank of their $3m$ rows. A consistent (2) has dimension $3m-D$. Use
\[
 a=11451/20000,\quad b=3388/20000,\quad x=8371/20000 .
\]
For unary weights $w_j(0)=j,w_j(1)=1$ with $j=2,3$, use the cheaper of enumerating $k$ variables or a three-call recursion on five equal-type factors. Put $p=\sum_{i=1}^5 y_i$, $y_6=p$, $Q=\sum_{i<j\le6}y_i y_j$. The identity is
\[
 \prod_{i=1}^5 w_j(y_i)=w_j(1+p)
 \left((j^3+j)/2+(j-j^3)\chi(Q)/2\right)
 +(j^4-1)[y_1=\cdots=y_5]\chi(y_1)w_j(y_1).
\]
Check the six possible weights of the first five bits. Each call removes four factors net. At most eight residual factors are handled by pinning their arguments. The exponent on $m'$ factors is at most $\min(k,m'\log_2(3)/4)+O(1)$.

Add unsigned binary factors $f(l,c)$ with rows $(2,0),(1,1)$. For these and the unaries in a quadratic phase, budget $ak+bm'$. Split independent $l,c$ into $l=c=0$ or $l=1$, dropping two dimensions or one. Constants simplify directly. A dependent second argument when $l$ varies gives either a forced $l=1$ or a unary. Interpolation of the two unary estimates works by $3^{8549}<2^{13552}$.

In (2) budget $xk+(a-x)(m'+h)+bm'$ for $m'$ remaining triples and $h$ quadratic terms already transferred from $F$. If zero is impossible force $l=1$. A fixed $l=0$ imposes $a_i=b_i=0$ with factor two, a fixed one transfers $a_i b_i$ to the sign. At rank three branch to the zero triple or $l=1$, losing at least $2x+a+b$ or $x+b$. At ranks one and two with zero attainable and variable $l$, the absolute factors are $w_2(l)$ and $f(l,c)$ respectively. In the second case choose an independent second coordinate $c$. The phase is linear on the support since $lc=c$ there.

For the resulting unsigned factors let $t$ be the rank of their $d\le2m'$ arguments. Work directly, expose the arguments then sum out the old variables, or Fourier-expand the unsigned factors then eliminate the old variables. These options use at most $k,t,d-t+2h$ dimensions. For the third, the normalized transforms are $w_3/2$ and $f$ with arguments exchanged divided by two. The quadratic polar form has rank at most $2h$. Translating along its radical imposes at least $t-2h$ independent frequency tests, since restriction of the argument map to this radical loses at most its codimension in rank. Thus dimension at most $\min(k,m'+h)$ suffices and the binary budget fits. The initial dual exponent is
\[
                         (31581m-8371D)/20000 .
\]
For one triangular program $D=m+r$ with $r$ the raw operand rank, by eliminating trace columns against the output-coordinate rows of the triples. If the raw part of the final readout is outside this span the sum is zero by orthogonality on fibers. Otherwise raw-image enumeration also costs $r$. Intersecting the two bounds gives $(23210/28371)m$. This is the unrestricted single-bit statement.

For cyclic triples split an affine sign into its two level sets first. For $D\ge399m/250$ use the dual. Below it budget $vD+(1-2v)m$ with $v=1101/5000$. For a rank-three triple impose $A=Z=0$ or $A=1,Z=B$. Each child loses two dimensions before deletion, paying a full bit. At smaller rank inspect the at most four image points. Zero, one, two or all accepted points give failure, affine tests or deletion. Three out of four forbids one pair and can be complemented to $ab=0$. On $j$ forbidden pairs of rank $d$ use $\min(pd,2j-d)$ with $p=2777/4000$. The primal branches $a=0$ or $a=1,b=0$ lose one and two dimensions. The other method enumerates the remaining frequencies of the local coefficients $(3,1,1,-1)/4$. At the intersection $d=2j/(1+p)$ the primal budget covers the minimum by $p(1+2v)\le1$, and the slopes suffice elsewhere. At the dispatch ratio both upper budgets are less than $(18221/20000)m$. Zero triples are direct affine sums.

For the recurrence comparisons the script uses upper bounds $A,X,V$ for $2^{-a},2^{-x},2^{-p}$ with respective numerators $672427206,748176212,618030525$ over $10^9$. It checks them by integer powers, and checks
\[
 (A+A^2)^{20000}<2^{3388},\qquad
 (X(1+XA))^{20000}<2^{3388},\qquad V+V^2<1 .
\]
Only polynomial bit lengths are needed. In particular counts, powers of two, rational Walsh normalization and the denominators of the fixed-degree recurrences have polynomial bit length even across exponentially many additions.

### 4.2. What would transfer

[Ben-Sasson and Viola, Theorem 1.4, PDF p. 4](https://eccc.weizmann.ac.il/report/2014/017/download/#page=4) asks for a deterministic $2^n/n^{\omega(1)}$ distinction of acceptance one from acceptance at most $n^{-10}$ for a polynomial conjunction of three-way disjunctions of projected circuits, allowing the indicated logarithmic padding. The target class must be efficiently closed under projections. Theorem 1.1 supplies the projected queries and decoder. The conclusion at these widths is an $\mathsf E^{\mathsf{NP}}$ lower bound. The polynomial-width variant for $\mathsf{NEXP}$ has different hypotheses. Gross accuracy on the **whole verifier** suffices. Its composition cost matters even if the verifier returns only one bit. In particular neither the unrestricted single clock nor (8) justifies pricing a polynomial list of independently projected calls as one program.

For the alternative signed transfer of [26A §3.3](../seam_26a_wide_bypass_mc_propagation_paired_and_global_signed_pcp/SEAM_REPORT.md), the canonical word contains tagged routing copies and auxiliary bits. Consecutive addresses differing by a coordinate overwrite become translations on pieces fixing at most two source bits, with their true multiplicities. For three literal falsities $u,v,w$ an auxiliary $z$ permits the ordinary penalty
\[
                 uv-2uz-2vz+3z+zw\ \ge\ uvw
\]
with equality at $z=uv$. Use $2ab=a+b-(a\oplus b)$ to obtain single and paired terms. A routing failure or a violated terminal clause incurs total cost at least one on that seed. The honest assignment costs zero. There is a constant NO gap and polynomial total absolute coefficient weight $B'$. Additive error $1/6$ on each signed summand can lose $B'/6$. Exact answers or errors $O(1/B')$ with a sufficiently small constant do suffice.

The unary clock and machine simulation are [Williams, Theorems 2.1–2.2, PDF p. 8](https://people.csail.mit.edu/rrw/improved-algs-lbs2.pdf#page=8). With canonical-word generation by exponential expansion and NP prefix feasibility as in 26A, a successful uniform exact clock on all required guesses, or sound rejection on timeouts with at least one successful honest YES description, would let one guess the program and check its gap. At widths $m+O(\log m)$, $2^m/m^{\omega(1)}$ absorbs polynomially many calls and the simulation overhead, contradicting the unary nondeterministic hierarchy. This is why (7) or (9) could suffice with appropriate uniform coverage. The structural tests give no guarantee of finding a successful YES description. A typical random wiring argument cannot be substituted for that quantifier.

At $1.01N$ the exact translated bound $999699348429s/10^{12}$ from 26A alone exceeds $N$. The hard cases left here can have almost deterministic activity in the formal process, a wide suffix projection, and too many exceptions to (9). The scalar example in §3 has an additional exact representation. We have no theorem forcing a comparably cheap representation for arbitrary free-XOR circuits, and no time lower bound ruling one out.

## 5. Reproduction

Run from the root of this worktree.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -W error -B rhofloor/sketches/blueprints/seam_33a_coarse_area_williams_capp_past_coastline/probe_seam33a.py)
~~~

The script starts with the assertion guard, uses integers and exact fractions, checks the execution settings and bills each multiplication as it is appended. Auxiliary compiled programs and cyclic systems have their own stated costs. The main examples all satisfy the original input budget. The command exited zero with empty standard error.

* On 90 small random programs, 64 paired signs are nonzero and nonextreme. Direct scalar counts agree with the cyclic sum and three different cuts per program agree with full paired enumeration. The tests include negative terms, unattainable frequencies, mixed projected spectra and nonempty cyclic residues. There are also 120 independent affine triple systems. The reference kernel uses the actual signed Fourier sum, low-rank splitting and exhaustive small plane cases. It does not benchmark the optimized exponent.
* The local inequality is checked on 60 more random row systems and ten programs with eight independent last-two positions each. Exhaustive offset maximization on a two-step window of eight rows gives $60505253/64000000$. The linked two-row test attains its upper bound on the offset list and a concatenation gives paired sign sum $-4$ on an eight-input program. The second moment of a three-row block is checked by enumerating all 64 internal wirings and independently evolving two paths. The rank potential is tested on three paths over three past bits, with all offsets, giving 1,376 strict cases and 672 equality cases. Large-parameter comparisons use integer powers.
* For 32A the 19-input, 19-product analogues use seven core products, two first-bank products, $M=J=1,K=2$. They check the entire projected calculation against raw enumeration, with the common term removed from the transform only. These small versions do not assert the two bank injections. In the 1,600-input scaled examples there are exactly 1,616 products, $L=1603$, $M=J=1,K=3$, and 35 or 800 two-mask rows. Both banks have raw rank 1,600 and section rank 1,599. On 2,048 draws per version the two main-term hit counts were $(4,4)$ and $(6,4)$, with eight and ten changes respectively. Both sparse terms and both final differences vary. The A control compilation uses 898 products after pinning. At $N=10^6$ the actual asymptotic formulas give $M=20,J=2,K=80,L=1009716,q_B=508715$. This last check is arithmetic only. The scaled draws do not certify (5) on a long block or test all flats of 32A.
* The total-gate dynamic program agrees with exhaustive counts on 84 circuits. The rectangular trace check uses 13 input bits, 13 products, one nonlinear witness, two long-axis blocks and four nonzero contractions, yielding signed sum 256. For an OR of eleven actual products after one shared product the full OR costs 22 gates on 24 inputs. Every violation pattern occurs. At degree seven the Chebyshev estimate is $23197273/24374832$, against $4017157/4194304$ exactly.
* For (10) at $(N,s)=(600,606),(1200,1212)$ the two probabilities are respectively $(33/128,95/128)$ and $(2049/8192,6143/8192)$. The script exhausts all $A$ and two-bit OR controls using real circuits and additional sampled raw settings. The formula proves independence from the remaining coordinates. At 600 the minimum syntactic prefix charge $L+k_L$ is 599. Three thousand further draws exercise both main terms, selected and unselected faults and private parity changes. For both settings of the path selector and both output constants, the four last-operand faults are exhausted at sampled other faults to check the attained $\chi(\eta)/4$. A small lifted circuit has its full residual spectrum checked, with just one nonzero coefficient of negative sign. Additional exact checks cover the field lift, complementary monomials, the distance-matrix Walsh norm and a finite degree bound.

The probes check identities, counts and finite nondegeneracy. The uniform high-moment estimate, asymptotic degree bound and hierarchy implications rest on the arguments above.
