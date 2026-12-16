# Seam 22A · Counting a circuit and its translate

## Results for independent checking

All time bounds below are deterministic and exact unless marked additive. The exponential algorithms use polynomial space. The constants are conservative rational choices. These are paper arguments with finite tests, without a priority claim.

| Question | Verdict | Result |
|---|---|---|
| Single output | **ESCALATE** | $O^*(2^{2287s/2766})$, exponent $0.82682574\ldots$, hence a saving through every fixed ratio $c<2766/2287=1.20944468\ldots$. A second Fourier transform pays for low local ranks. |
| Cyclic equations | **ESCALATE** | $O^*(2^{23s/24})$ for the number of solutions to $s$ equations $Z_i=A_iB_i$ with arbitrary affine forms in any common variables. No triangularity or uniqueness. |
| Additive | **KILL** sparse positive-mass retention, **MUTATE** general CAPP | Exponentially many equally important support branches can coexist with large bias. There is a low-degree shortcut. No strict general deterministic additive improvement over the new exact times is established. |
| Translated pair | **ESCALATE** | $O^*(2^{524287s/524288})$ for arbitrary depth, even with arbitrary changes of the operand constants. This crosses one product per bit. Depth two and three admit $2s/3$ and $12s/13$ in the exponent. |
| $3N$ | **MUTATE** | The [17B §1](../seam_17b_williams_6n_codesign/SEAM_REPORT.md) transfer now reaches every fixed $c<524288/524287$. The exponent here is $0.99999809\ldots$, far above $1/3$. |
| Adaptive probabilistic degree | **ESCALATE** a direction-count lower bound, **KILL** a blanket near-enumeration prediction for the modular gadget | At residual dimension at least $h\ge\sqrt n$, low-degree pieces covering constant mass for a single linear-MC bit require $2^{h-o(h)}$ different directions. With unrestricted directions and short exceptional leaves the modular bit itself has a $3^{n/2}O(1)$ exact affine tree. |
| Whole containment | **KILL** a universal literal-selector implication, **MUTATE** algebraic coverage | A projected verifier extension has a short honest word under whole containment but requires $2^{N-O(\log N)}$ selector leaves for **every** proposed word. A separate query obstruction applies to black-box proof checking. No oracle separation for the full class implication or general algebraic length lower bound is claimed. |

The starting reports at 01a19ff are [21A §§1,3–5](../seam_21a_highdeg_3n_influence_and_pcp_door/SEAM_REPORT.md), 17B above, and [20A §§1,5](../seam_20a_asymmetric_pcp_and_nonaffine_3n/SEAM_REPORT.md). The [probe](probe_seam22a.py) is described in §8.

A gate costs one product over $\mathbb F_2$. All affine operations are free. In a circuit $z_i=A_iB_i$, the operands are affine forms on $n$ raw bits and $z_{<i}$. A single affine output $L$ has signed sum $T=\sum_x(-1)^{L(x,z(x))}$ and number of ones $(2^n-T)/2$. For pairs take the XOR as phase. Logs are binary. $O^*$ hides polynomial bit cost in the input and variable counts. A basis change, a restriction, or a character expansion always preserves the multiplicities of preimages. All masks are given. Ranks of affine forms mean ranks of their homogeneous parts.

## 1 · Two Fourier passes for a single output

### 1.1 · Start with a more general problem

On $v$ variables sum a sign $(-1)^L$ subject to $s$ affine-product equations $Z_i=A_iB_i$. Write $D$ for the joint rank of the $3s$ rows, bars for homogeneous parts and subscript 0 for constants. The affine space
\[
 \bar L+\sum_i(l_i\bar Z_i+a_i\bar A_i+b_i\bar B_i)=0
 \tag{1}
\]
is empty or has dimension $k=3s-D$. For an empty space return zero. Otherwise the desired sum is
\[
 2^{v-2s}\sum_{(1)}
 (-1)^{L_0+\sum_i(l_i Z_{i,0}+a_i A_{i,0}+b_i B_{i,0})}
 \prod_i F(l_i,a_i,b_i)
\]
where $F(0,0,0)=2$, $F(0,a,b)=0$ elsewhere at $l=0$, and $F(1,a,b)=(-1)^{ab}$. Indeed the normalized Walsh coefficients of $[Z=AB]$ on three independent bits are $F/4$, by summing first over $Z=AB$. Substitute arbitrary affine masks and use orthogonality. In a circuit take $v=n+s$, $Z_i=z_i$. Each input has one trace. If the raw operand rank is $r$, then $D=s+r$. Directly enumerate the $2^r$ raw operand images unless the raw output varies on a fiber, in which case the sum vanishes.

The elementary unweighted operation throughout is summation of a quadratic sign under affine equations. Eliminate the equations. A cross term can be removed by
\[
 \sum_{x,y}(-1)^{xy+xU+yV+W}=2(-1)^{W+UV}
\]
for affine $U,V$ in the other variables. Finish linear signs by orthogonality. One can leave external variables symbolic, eliminating a variable without an internal neighbor by returning twice the indicator that its affine coefficient vanishes. Thus the result on the external variables is a scalar times an affine-space indicator times a quadratic sign. Constraints can also be inserted by $[u=0]=2^{-1}\sum_t(-1)^{tu}$. These operations have polynomial cost.

### 1.2 · Local ranks and the second transform

Use
\[
 a=1056/2000,\quad b=465/2000,\quad x=766/2000 .
\]
Here $a,b,x$ in time estimates are constants, independent of the coordinate names. Maintain the dimension $k$ of the current space, $m$ unresolved triples and $f$ already fixed at $l=1$ whose quadratic signs are retained. The exponent will be
\[
 P=xk+(a-x)(m+f)+bm. \tag{2}
\]
Keep the initial linear sign. With a constant $l=0$, require $a_i=b_i=0$ and multiply by two. With a constant $l=1$, move $a_i b_i$ to the quadratic sign and increment $f$. If a variable $l$ admits no zero triple, force $l=1$. Discard inconsistent spaces. All of these operations weakly decrease (2). At any rank-three triple split into the zero triple and $l=1$. The former loses three dimensions and one unresolved factor, the latter loses one dimension and transfers one factor to $f$. The decreases are $2x+a+b$ and $x+b$.

Once there are no rank-three factors and no forced moves, each variable triple has zero in its image. At rank one its unsigned factor is $w_2(l)$ with $w_j(0)=j,w_j(1)=1$. At rank two choose a coordinate $c$ independent of $l$ from $a_i,b_i$. Both are linear combinations of $l,c$ with no constant because zero is in the image. The unsigned factor is
\[
 f_2(l,c)=\begin{pmatrix}2&0\\1&1\end{pmatrix}_{l,c}.
\]
Its sign can be absorbed into the linear phase, since $lc=c$ on its support. Rank one uses $l^2=l$. Thus the only nonaffine phase left is a sum of at most $f$ products, even if the original circuit was dense.

Here is the key saving. Let $d=2m_2+m_1$, with $m_j$ the number of rank-$j$ factors, and let $t$ be the rank of their $d$ argument rows $Y$. We have three ways to reach a sum of products of $f_2,w_2,w_3$ against an arbitrary quadratic sign on an affine space.

1. Use the current $k$ variables.
2. Introduce the $d$ argument bits $y=Y$ and sum out the old variables symbolically as above. The support is in the affine image of dimension $t$. The phase can change.
3. Fourier-expand just the unsigned factors. The **unnormalized** transforms are $2f_2(v,u)$ at frequencies $(u,v)$ and $w_3$ at a unary frequency. Divide by two per factor for normalized expansion. Sum the old variables symbolically with the extra linear character of $Y$. The new support dimension is at most $d-t+2f$.

For the last bound, let $R$ be the radical of the polar form of the old phase. Its codimension is at most $2f$ by subadditivity of rank. Translation by any member of $R$ changes the phase by a constant. Nonvanishing requires the frequency on the old space to have the prescribed values on $R$, a system of rank at least $t-2f$ on the new frequencies. This also follows from quadratic elimination. The Fourier transform in item 3 is essential. A raw enumeration in the first representation loses its advantage when there are many rank-two tuples.

Use the direct representation when $k\le m+f$. Otherwise choose item 2 if $t\le m+f$ and item 3 if $t>m+f$. The smallest available dimension and the chosen dimension $K$ satisfy, since $d\le2m$,
\[
 \min(k,t,d-t+2f)\le\min(k,m+f),\qquad K\le\min(k,m+f).
\]
The bound $aK+bm$ proved next is at most (2) by taking a convex combination. **Only one** return transform is required. No claim that arbitrary quadratic phases remain of rank $2f$ after that transform is needed.

### 1.3 · Finish the low ranks

For $m$ factors of types $f_2,w_2,w_3$ on $k$ bits use exponent $ak+bm$. A constant first coordinate in $f_2$ either forces the second coordinate to zero or removes the factor. A variable first coordinate of pair rank one either forces it to one or leaves $w_2$. An independent pair splits into $00$ and first bit one with costs $2a+b$ and $a+b$. Scalar factors, including a possible zero, are accounted for exactly. These exhaust all cases.

For the unary endgame use the minimum of enumeration and exponent $.1k+.443m$. To prove the latter take **five independent forms of one type** $w_j$, or stop if neither type has five. In that stop case the union has rank at most eight and at most 256 ordinary quadratic sums suffice. For five independent forms append their parity as a sixth. If the even integer weight of this block is $h$, write
\[
 j^{6-h} = A+B(-1)^{\binom h2}+C[h=0]+E[h=6],
\quad
 (A,B,C,E)=((j^4+j^2)/2,(j^2-j^4)/2,j^6-j^2,1-j^4).
\]
Check $h=0,2,4,6$. Multiply by the weight of the **complement** of the sixth bit and divide by $j$. This restores precisely the five weights. The two unrestricted terms lose four weights and the two exceptional terms additionally lose five dimensions. This choice can be made again after every restriction. The common quadratic sign absorbs the sum of pair products in the second term. Finally
\[
 \min(k,.1k+.443m)\le ak+\frac{.443(1-a)}{.9}m\le ak+bm.
\]
This avoids a uniform charge of half a bit per unary form, including with dependent forms and two different weight ratios.

For explicit integer checks put $q=10^7$, $(A,X,F,R)=(6935155,7668414,6155723,7071068)$. For $U=A,X,F,R$ in order and $p=1056,766,1400,1000$, $(U-1)^{2000}2^p<q^{2000}\le U^{2000}2^p$. The inequalities used are
\[
 [A(q+A)]^{2000}<2^{465}q^{4000},\quad
 [X(q^2+XA)]^{2000}<2^{465}q^{6000},\quad
 [2(q+R)]^{1000}<2^{1772}q^{1000},\quad F(q+F)<q^2.
\]
They cover respectively the binary low-rank split, the rank-three split, the unary split, and the later Fibonacci split. Thus the sum of child potentials $2^P$ is bounded by the parent at every genuine split. Polynomial depth covers internal and failed calls. One can charge one unit to a bounded-size Gaussian endgame.

### 1.4 · Dispatch, crossing and the exact bottleneck of the schedule

The general dual exponent is $(3053s-766D)/2000$. At $D=s+r$ this gives the single-output clock
\[
 \min\left(r,\frac{2287s-766r}{2000}\right)
 \le \frac{2287}{2766}s. \tag{3}
\]
The scheduler enumerates the raw image on ties. This strictly improves $643/762$. The guaranteed crossing falls short of $4/3$. It is permissible to simplify by a primal pin anywhere the tested child bounds pay for it. For instance pin one raw operand, replace every product that becomes affine in the remaining raw bits and earlier gates, then recompute (3). Accept a trial only if the sum of the two child budgets fits the parent, using integer ceilings or a conservative sufficient drop of one bit each. This optional lookahead is unnecessary. A bare drop $(s,r)\mapsto(s-1,r-1)$ at both children saves only $(2287-766)/2000$ on the dual line. The effective interleaving here is the return to the argument space, and the primal splits in §2.

There is a concrete equality case for **this dispatch rule** without optional simplification. Take $s=2766j,r=2287j$, $j\ge1$, input width $r$, $z_0=0$, and
\[
 z_i=(z_{i-1}+X_{1+((i-1)\bmod r)})X_{1+(i\bmod r)},\qquad L=z_s .
\]
The raw rank is $r$, the output passes the fiber test and the scheduler visits exactly $2^r$ images. The same example works after an invertible dense input change. This proves sharpness of the stated worst leading exponent for the implemented choice of **which algorithm to call**. It does not prove that the dual walk itself attains the envelope. In its local accounting the losses occur at rank three until $k$ approaches $m+f$, then at rank two and the transition from enumeration to weighted sums. The rational inequalities have strict slack. There is no assertion of optimality for better scheduling or of a computational lower bound.

All sums here use polynomial-size exact numerators and denominators. In particular the divisions by three can be deferred with a common power of three of polynomial exponent. Equation eliminations, character expansions and restrictions have polynomial depth, bounded polynomial bit cost per local coefficient and at most exponentially many terms with polynomial logarithm. Depth-first iteration suffices.

## 2 · Cyclic products in less than one bit each

We now count the solutions to $u$ equations $Z=AB$ with arbitrary affine masks, no phase. Extra affine equations are always solved first. Let $D$ be the remaining joint rank. When $D\ge 3u/2$ the general bound of §1 is at most $.952u<23u/24$.

Otherwise take a rank-three triple whenever possible and branch on $A$. Require $A=0,Z=0$ or $A=1,Z=B$. Both restrictions lose two independent dimensions of the joint image. After $j$ such steps $j\le D/2<3u/4$. In the remaining system every local image has at most four points. An empty accepted set fails. An accepted set of size one, two or the entire image imposes only affine equations. Restrict and repeat. A three-point accepted subset of a plane excludes one joint value of two independent forms. By complementing forms this is $ab=0$.

With $t\le u-j$ remaining forbidden pairs of joint rank $d$, choose the cheaper of two algorithms.

* Branch $a=0$ or $a=1,b=0$. Reprocess degeneracies as above. The drops one and two give exponent $.7d$ by §1.3.
* Fourier-expand $[ab=0]$, with coefficients $(3,1,1,-1)/4$ at $00,01,10,11$. Orthogonality leaves dimension $2t-d$. Enumerate that space.

Their minimum is at most $14t/17<5t/6$ for $t>0$. Thus the maximum charged exponent is at most $j+5(u-j)/6\le23u/24$, also for variable path lengths by summing the binary path weights $2^{-j}$. If no pairs remain, count the affine space exactly. All unused dimensions contribute their full multiplicities. This proof is why fixing differences below can leave cycles without requiring a feedback-set enumeration.

## 3 · The pair, part I. Two complementary enumerations

The two programs have identical raw and earlier-product coefficients, and possibly different constants in every operand. An arbitrary pair of affine projections with the same linear part has exactly this property. Write $\kappa=0,1$ for the side. We permit **different final affine masks**. That generality will absorb checks on guessed trace parities. All costs are for the signed sum of the XOR, with $s$ gates on each side before sharing.

### 3.1 · The forward invariant and the limit of literal sharing

On a common affine piece make the processed wires affine with constant difference. At a frontier gate write the first operands $A,B$, their differences $\alpha,\beta$. Then
\[
 d=z^0+z^1=\beta A+\alpha B+\alpha\beta .
\]
If $(\alpha,\beta)\ne(0,0)$, call the gate active. Pin $d$. If $\alpha=1$, $z^0=dA$ since $A^2=A$. Otherwise $z^0=dB$. If inactive, $d=0$, pin either operand to make the product affine. This costs at most one bit per gate, independent of fan-out, as in [19A §6.1](../seam_19a_adaptive_period_3n_influence/SEAM_REPORT.md). After a prefix this leaves translated programs of the same kind. No assertion about unconditional affine differences is used.

In straight-line compilation every gate with constant operand differences needs just one shared product. This includes the entire input layer. But on $g_1=tX_1,\ g_i=g_{i-1}X_i$, the $t$-difference is $\prod_{j\le i}X_j$. Its exact degree is $i$ by the unique squarefree representation. Already fan-out one permits nonlinear differences. To see a limitation even with access to the first-copy gate, instead start $g_1=(u+t)v$ and continue $g_i=(g_{i-1}+x_i)y_i$ on fresh inputs. At step $i\ge2$ the difference $v\prod_{2\le j\le i}y_j$ contains $y_i$ nonlinearly. No earlier wire uses $y_i$, and including $g_i^0$ also introduces $x_i y_i$ which cannot cancel. Thus the second output at each remaining gate is outside the affine span of earlier wires, raw inputs and this first output. The greedy two-trace compiler that stores both values really uses $2s-1$ products there. This is a local span lower bound. The final difference itself is easy in this example.

### 3.2 · When one operand is raw

First prove a uniform $79s/80$ exponent in the following special syntax:
\[
 z_i^\kappa=(A_i+\kappa\alpha_i)
    (B_i+\kappa\beta_i+E_i z^\kappa),                   \tag{4}
\]
with $A_i,B_i$ raw affine, $E$ strictly lower triangular, and for every $i$ either $\alpha_i=1$ or **both** $E_i=0$ and $\beta_i=0$. The latter gates are identical raw products. Use a prefix of length $b=s-\lfloor7s/8\rfloor$ and suffix of length $m=s-b$. Call the suffix submatrix $E'$ and its rank $r$. The case $s=0$ is immediate.

If $r\le s/5$, pin the prefix by §3.1. Guess the $r$ basis parities of the suffix trace needed in $E'z$ on each side, then substitute. This makes every suffix product quadratic. Check the $2r$ guessed bits by the full character expansion of their equalities against those substituted products. If all equalities hold the substituted products are the unique true computation, by induction. Each inner sign is quadratic. Cost exponent $b+4r\le .925s+1$.

Assume now $r>s/5$. In a reverse scan let $\lambda_i^0,\lambda_i^1$ be the coefficients of $z_i^0,z_i^1$ after later outputs have been substituted. Define
\[
 t_i=\lambda_i^0+\lambda_i^1,\quad
 v_i=\lambda_i^1(A_i+\alpha_i),\quad
 p_i=\lambda_i^0 A_i+v_i=t_i A_i+\alpha_i\lambda_i^1.
\]
Before fixing inputs these are Boolean functions. At a given input all are uniquely determined in reverse order. Let $c^0,c^1$ be the initial suffix output masks. Then
\[
 t=c^0+c^1+(E')^T p,\qquad
 \lambda^1=c^1+(E')^T v .                                \tag{5}
\]
An index with $t_i=p_i=0$ is called skipped. This is knowable **before** querying $A_i$ in the ordinary reverse scan. At $\alpha_i=1$ it means both coefficients vanish. At $\alpha_i=0$ it means the coefficients coincide, so the identical gate cancels. In that case we may set $v_i=0$ for propagation because the row and $\beta_i$ vanish.

Split the inputs by whether the suffix has at least $\tau=\lceil s/80\rceil$ skips.

**Many skips.** Run the ordinary reverse scan of just the suffix. At a skip remove the term. Otherwise branch on $A_i$ and substitute the resulting affine contributions to earlier wires and raw inputs. The branch condition is raw affine. If skips so far plus remaining positions are below $\tau$, stop immediately without visiting descendants. Every successful reverse path has at most $m-\tau$ binary decisions. A failed attempt uses at most one more, since processed positions minus skips is the number of decisions. In particular the stopped traversal costs $O^*(1+2^{m-\tau})$ even if no input qualifies. Sum the residual prefix under the raw affine conditions by §3.1 with the resulting two output masks. Cost exponent at most $s-\tau$ up to a constant. One may postpone testing affine consistency to the end of the suffix.

**Few skips.** Pin the prefix first, at cost $2^b$. The suffix now has raw $B_i$ and new constants $\beta_i$ after incorporating the two prefix values. Neither $E'$ nor $\alpha_i$ changed, and an identical raw product stays identical. For a fixed candidate $p$, (5) gives $t$. Propagate $\lambda^1$ and impose the following constraints in reverse order.

| Type | Affine test | Value used as $v_i$ |
|---|---|---|
| $\alpha_i=1,\ t_i=1$ | $p_i=A_i+\lambda_i^1$ | $p_i\lambda_i^1$ |
| $\alpha_i=1,\ t_i=0$ | $p_i=\lambda_i^1$ | $p_i(A_i+1)$ |
| $\alpha_i=0$ | $p_i=t_i A_i$ | $0$ for propagation |

For instance $\lambda_i^1(A_i+1)=\lambda_i^1(p_i+\lambda_i^1+1)=p_i\lambda_i^1$ in the first row. The multiplier $p_i$ is fixed. Thus all tests and propagated functions are affine in the raw variables. Add $p_i B_i+\beta_i v_i$ to the raw sign at each step. This yields exactly the original phase on the tested subspace, by the reverse substitution defining the coefficients. Conversely the tests suffice by reverse induction. Every input has one $p$ and the skip set is a function of $p$. Therefore a candidate costs polynomial time including the final affine sum. Merely looping over $2^m$ candidates here would lose the claimed saving.

### 3.3 · Generate just the potentially useful masks

Put $w=\lceil s/16\rceil\le r$. The following two streams are disjoint after filtering.

* If $t$ has fewer than $w$ zeros, choose $r$ independent coordinates of the linear part of (5) for $t$. Enumerate their patterns with fewer than $w$ zeros and solve for all $p$ with each pattern. Reject failures of the full zero count or the skip count. Cost at most $2^{m-r}\sum_{j<w}\binom rj$.
* Otherwise in the reverse scan $t_i$ is known from already generated $p$ bits. In the first $w$ occurrences of $t_i=0$, use $p_i=1$ except for a chosen set of fewer than $\tau$ exceptions among those $w$ ordinals. Use an arbitrary string of $m-w$ bits at the other positions. Reject exhaustion, too few zeros or too many skips. This is a unique encoding for each qualified $p$. Cost at most $2^{m-w}\sum_{j<\tau}\binom wj$.

For $0<q\le1/2$, $\sum_{j\le qd}\binom dj\le2^{dH(q)}$ by bounding the probabilities in a binomial law from below on these terms, with binary entropy $H$. Here $w-1<5r/16$ and $\tau-1<w/5$. We use $H(5/16)<.9,\ H(1/5)<.75$, certified by
\[
 16^{160}<2^{144}(5^5 11^{11})^{10},\qquad 5^{20}<2^{15}4^{16}.
\]
Thus the savings on the two streams are at least $r/10>s/50$ and $w/4\ge s/64$, respectively. Both pay for the target $s/80$ saving even after the prefix cost. This proves the claim for (4). The two traversals charge different exceptional sets. Finishing an entire reverse tree before filtering its leaves would not give this proof.

## 4 · The pair, part II. Reducing arbitrary depth to §2 or (4)

### 4.1 · A mass identity for the forward differences

Write the original operands as raw affine forms plus $P_i z,Q_i z$, respectively, with side-one constant flips $a_i,b_i$. On a proposed full difference $d\in\mathbb F_2^s$ put
\[
 \alpha_i=a_i+P_i d,\qquad \beta_i=b_i+Q_i d,\qquad
 u(d)=\#\{i:(\alpha_i,\beta_i)=(0,0)\}.
\]
Call $d$ valid if it is zero on those inactive positions. This is only a necessary test for realizability. Since activity depends only on earlier bits, generate valid strings by two choices on activity, one forced zero otherwise. Exactly
\[
 \sum_{\rm valid} 2^{u(d)}=2^s .                                   \tag{6}
\]
Indeed $2^{u-s}$ is the probability under independent fair choices at active positions. For the first $i$ validity checks and inactivity count $u_i$, the same identity holds summing over full strings, with the suffix unconstrained.

For a fixed valid string use variables $(x,z^0)$ and substitute $z^1=z^0+d$. At each active gate require the two affine equations of §3.1, namely $\beta_i A+\alpha_i B+\alpha_i\beta_i=d_i$ and $z_i^0=d_i A$ if $\alpha_i=1$, or $z_i^0=d_i B$ otherwise. Here $A,B$ are the original side-zero operands on these variables. These equations are equivalent to both product identities at that gate. Each inactive gate retains exactly one product equation. Solve the affine system, then count the remaining $u$ possibly cyclic products by §2. An affine final phase can be handled by two affine restrictions. Summing over strings counts each input once by triangularity. The work per string is $O^*(2^{23u/24})$.

For any subset $\mathcal D$ of valid strings, Hölder with weights $47/48,1/48$ gives
\[
 \sum_{\mathcal D} 2^{23u/24}
 \le (2^s)^{47/48}\left(\sum_{\mathcal D}2^{-u}\right)^{1/48}.
 \tag{7}
\]
Thus we can use independence under **uniform unconstrained** strings to bound one moment, even though choices under the actual forward generation are dependent. This distinction matters at deep gates.

### 4.2 · Many independent pairs of rows

Greedily add the two rows $P_i,Q_i$ when they raise the rank by two. Let $g$ be the number of pairs and $H$ the matrix of the $h=2g$ basis rows selected. If $g\ge s/2048$, use the forward string algorithm on all valid strings. Under uniform $d$, inactivity in the selected pairs consists of independent probability-$1/4$ events, so the last sum of (7) is at most $2^s(7/8)^g$. Since $2^3 7^{16}<8^{16}$, the exponent is at most
\[
 s-g/256\le (1-1/524288)s .                                        \tag{8}
\]
No prefix search overhead is missing. Each locally valid prefix extends to at least one valid string, and work per full string is at least one unit in the estimate.

### 4.3 · Few independent pairs, and conditional ranks

Suppose $h<s/1024$. Every gate has a nonzero combination of its two trace rows in the span of $H$. This holds also for a rejected pair because the span only grew. Reorient so the first row is in that span. Besides exchanging the two operands we may use $AB=(A+B+1)B$ on each side. This changes the two difference coordinates by an invertible linear map, preserving inactivity and the gate output.

Loop over $b=Hd$. The first difference at every gate is now determined. Among the gates with first difference zero take the rank $j=j(b)$ of the **second** trace rows modulo $H$. Both the index set and the rank can depend on $b$.

**High conditional rank, $j\ge s/512$.** Use §4.1 separately with prefix feasibility for $Hd=b$ checked by linear algebra at each node. Given $Hd=b$ under the uniform string measure, a selected basis of $j$ second differences is independent and uniform. Each zero there gives inactivity. The contribution to $\sum 2^{-u}$ from all high-rank classes combined is at most $2^s(3/4)^{s/512}$. The conditioning probabilities sum to at most one. By (7) and $2\cdot3^4<4^4$ the saving exceeds $s/(512\cdot4\cdot48)$.

Here conditional generation could have dead ends. For depth $i$ with $s-i\ge3s/2048$, all classes together have at most $2^{h+i}\le2^{s-s/2048}$ prefixes. At later depths each visited pair of class and prefix can be charged to a distinct full string obeying validity through $i$ and that class, by affine feasibility. At least $j-(s-i)\ge s/2048$ independent second rows from the chosen basis lie in the prefix. Bound the number of these strings by Cauchy–Schwarz using $2^{u_i}$ and $2^{-u_i}$, (6) for prefix validity and the preceding conditional estimate. The result is at most
\[
 2^s(3/4)^{s/4096}\le 2^{s-s/16384}.
\]
Rejected children add only a constant factor. This covers preprocessing $2^h$ classes as well.

**Low conditional rank, $j<s/512$.** Extend $H$ by the selected $j$ rows to $J$, of rank $q=h+j$. Guess $Jz^0,Jz^1$, requiring the first $h$ differences to equal $b$. Substitute these guesses into the first operand of every gate, and into the second operand whenever the first difference is zero. Each substituted operand uses a trace row originally supported only on earlier gates, so the resulting circuits are triangular. For a zero first difference both operands are now raw. If the second changes, swap. If neither changes leave the identical raw product. This is exactly (4).

Check the $2q$ guesses by the full indicator expansion on the **resulting** traces, paying $2^{2q}$ characters and normalization $2^{-2q}$. Each character changes only the output masks, which §3 allows. If the checks hold, every substitution was correct and the two traces equal the original ones by induction. Conversely the actual traces provide a unique class and guesses. In particular no low class is also counted in the high case. Over all low classes the guess and character count is bounded by
\[
 2^h\max_b 2^{2q-h+2q}\le 2^{12s/1024}.
\]
The cost exponent is at most $79s/80+12s/1024=(1-1/1280)s$. The $2^h$ factor has been included. One must generate consistent guesses directly for this estimate.

Combining the three cases gives (8) for every circuit. All basis computations are polynomial, and strings, masks and character choices can be streamed. The short numerical margin follows from the cutoff in §4.2 and the $1/48$ in (7). Neither constitutes a lower bound on a more efficient pair algorithm. We have **no** irreducible deep fan-out obstruction at this exponent.

### 4.4 · Depth and specializations

For one layer the XOR of the two affine readouts is quadratic, even with distinct readout masks. For identical masks it is affine. With two layers of sizes $p,q$, pin the first by §3.1 at cost $2^p$. Alternatively, for the same readout masks, pin just the at most $2q$ affine operand differences on the last layer. Each final difference is then quadratic in raw inputs because each first-side operand has degree at most two. The first-layer differences themselves are affine. The exponent $\min(p,2q)\le2s/3$ follows. More sharply one may use the joint rank of the differences.

At depth three with first layer size $p$ and $q=s-p$ later gates, pin the first layer, then use the two-layer algorithm for exponent $p+2q/3$. The residual masks on the later gates are the same on both sides, with possibly different raw affine readouts. Alternatively apply the single-gate expansion of §1.1 to each of the $2q$ later gates, leaving the first layer as explicitly known quadratics. Summing over later trace variables forces each $l$ in reverse order from the two operand frequencies per gate and the output. Thus at most $2^{4q}$ terms remain, each a quadratic sum in the raw inputs. The two lines cross at $q=3s/13$, giving $12s/13$. The same recursion for a depth bound $d>3$ gives $\gamma_d=4/(5-\gamma_{d-1})$ from $\gamma_2=2/3$, to be minimized with (8). For bounded fan-out of any depth (8) applies unchanged.

A unit shift is obtained by substituting the two settings of the designated input, and any fixed shift by changing raw constants. The same proof works on an affine image with repetitions, since the original independent seed variables may be used directly. For sign means divide by the true domain size. For disagreement probabilities subtract the mean from one and divide by two.

## 5 · Additive estimation and the verifier consequence

### 5.1 · Why deleting small terms can cost constant bias

Consider the sign on independent raw $x,y\in\mathbb F_2^m$ given by the XOR of $x\cdot y$ and $(Ux)\cdot(U^{-T}y)$ for invertible $U$. This is zero as a bit. It costs $s=2m$. For upper bidiagonal $U$ with ones on the diagonal and superdiagonal, $m\ge2$, no full product pair is repeated. Each side has normalized sign spectrum $2^{-m}(-1)^{a\cdot b}$ at raw frequency $(a,b)$, by summing over $y$. The AND operand masks on each side form a basis, so one joint tuple per matched frequency survives. There are $2^s$ positive terms of equal size $2^{-s}$. Add an independent output product by XOR for bias $1/2$, with all these masses halved. Simply retaining $K$ terms in this last sum incurs error $(1-K2^{-s})/2$. This blocks magnitude pruning at inverse-polynomial error, even for a nonconstant bit.

For an obstruction at the level of **support branches**, take $m$ disjoint blocks with $g=xy,\ h=gx$ and output XOR of all $g+h$. In (1) within one block, $l_h=1$ and with $(a,b)$ the frequencies of $h$ we have $l_g=1+a$, $a_g=b,b_g=0$. The $l_g=0$ branch forces $b=0$ and contributes $1/2$. The $l_g=1$ branch allows both $b$ and also contributes $1/2$. Hence all $2^m$ complete activity choices have mass $2^{-m}$, also after the within-branch sums. In the direct low-rank walk there are $m$ independent rank-two factors and $k=2m=m+f$, so the stated direct-on-equality rule actually sees this branching. A final independent product again makes the bias $1/2$. These examples can be embedded in a difference with one product $tC$.

Both families admit cancellations or simplifications at the level of their descriptions. The result concerns a sum of a retained subset with original coefficients. It gives no lower bound against recombination, sampling with reweighting, or a deterministic description-aware estimator. Sampling the original inputs independently already gives polynomial randomized additive time by the variance bound, followed by repetition if needed. Those coins are not sound as nondeterministic guesses in 17B.

### 5.2 · Where low-degree estimation applies

Take [Chattopadhyay et al., Theorem 4.3](https://arxiv.org/pdf/2609.28839#page=18) as an external preprint input, with seed $\widetilde O(D^2\log^2 n\log(1/\epsilon))$ for Boolean degree-$D$ phases over $\mathbb F_2$. Enumerating seeds and evaluating the original program estimates a bit to error $\epsilon$, or the sign to $2\epsilon$. For a distribution of degree-$D$ approximations with error $\xi$ **at each point**, average the errors under both input laws. The bit tolerance becomes $\epsilon+2\xi$. This uses no sampling of approximants. On affine pieces with their actual masses the errors average, provided every piece has a valid guarantee. Bounded multiplicative depth $d$ gives $D\le 2^d$ by induction, and XOR of two substituted copies preserves the bound. A genuine difference on the full domain lowers positive degree by at least one. Thus constant depth gives quasipolynomial time at inverse-polynomial accuracy, and $D\le n^{1/2-\epsilon_0}$ for fixed $\epsilon_0>0$ gives $2^{o(n)}$. The external result is used only for this additive statement.

An inverse-polynomial error on a **normalized** dual branch need not remain small after scaling by the total absolute coefficient mass. For example XOR $m$ repeated products $xy$ with $m$ even. For $l_i=1$ throughout, two parity equations leave $2^{2m-2}$ frequency tuples, each of magnitude $2^{-m}$. The signed sum is one but the absolute mass is $2^{m-2}$. Charging errors by absolute value would require exponentially small tolerance. This example too is easy by other methods. The new exact bound is the general deterministic additive guarantee obtained here. No equality of the optimal exact and additive exponents follows.

### 5.3 · What crosses the hierarchy threshold

For clarity the only external complexity inputs here are the unary hierarchy and simulation of [Williams, Theorems 2.1–2.2](https://people.csail.mit.edu/rrw/improved-algs-lbs2.pdf#page=7) and the projected PCP of [Ben-Sasson–Viola, Theorem 1.1](https://khoury.northeastern.edu/home/viola/papers/AC0PCP.pdf#page=3) with the 17B parameters. Take a unary language in nondeterministic time $2^m$ outside time $2^{m-\lceil\log m\rceil}$. At length $m$ the perfectly complete PCP has $m+O(\log m)$ address and seed bits after padding, polynomially many signed projections of the seed and a fixed polynomial-size 3-CNF of responses. On NO every single proof fails with probability at least $1/2$ for large $m$.

Here is the shorter version of the transfer sufficient for (8). For each literal occurrence route its address projection from the original seed to a final proof tag by changing one coordinate at a time. Use one scratch bit to permute representatives of the source coordinates, then duplicate, complement and set constants. Give the initial and intermediate values separate tags. At each step charge the indicator of a mismatch of consecutive stored values on the **same seed**. Condition on the source bits of the old and new changed coordinate, at most two bits. On each resulting affine piece the two queried addresses differ by a constant, including their tags. Use exact probabilities. An honest intermediate table looks up the final proof after the remaining operations, so collisions are consistent.

For the three initial false bits $u,v,w$ in a clause guess an extra table bit $z$ on that seed. The integer charge
\[
 uv-2uz-2vz+3z+zw
\]
is at least $uvw$, with equality at $z=uv$ by the three cases of $u+v$. It expands into singles and pair XORs using $2ab=a+b-(a\oplus b)$. All the clause tables here use the same raw seed. If a final clause fails then either a route mismatches or an initial clause fails. The sum of the expected charges is zero for an honest filling and at least $1/2$ on NO for any filling. The 17B §1c refinement also reduces to literal unit edges with bit tolerance $1/(8B)$, where $B$ bounds the total absolute coefficient mass. Exact sums need no rounding reserve.

Store all tags in one word on a strictly increasing padded width $N=m+O(\log m)$. The canonical word is a single language in $\mathrm E^{\mathrm{NP}}$. Explicitly generate the all-seeds constraints and find the lexicographically first satisfying proof by NP prefix-extension queries in $2^{O(m)}$ total time. Fill honest tags, and use zero on NO, unused positions and other lengths. Under eventual MC containment at any fixed rational ratio $c<524288/524287$, guess one circuit of at most $\lfloor cN\rfloor$ products for this word. Use the very same guessed masks in every call. Singles use (3), pairs use (8) after affine substitution. Total checking time is $2^{(1-\Omega_c(1))N}$ including polynomial overhead. The unary hierarchy is contradicted by accepting below $1/4$, with finite exceptions hardwired. The NP oracle is confined to defining the language. This yields, with the named inputs,
\[
 \mathrm E^{\mathrm{NP}}\not\subseteq\mathrm{MC}(\lfloor cN\rfloor)
 \qquad(0\le c<524288/524287)
\]
also for real $c$ by rational enlargement. In particular the same canonical language works throughout. This is a fixed-ratio result. Neither $c=3$ nor exclusion of all linear MC follows.

## 6 · Adaptive directions for the modular bit

Let $M(x)=[|x|\equiv b\pmod3]$ on $n$ bits with any fixed residue $b$. It costs at most $n-1$ products for $n\ge2$. Replace three bits by their parity and the complement of the carry $c+(a+c)(b+c)$, using one product. Modulo three the new integer sum is the old plus one, so shift the target. Finish the last two bits with at most one product. Choosing $b+n\ne0$ modulo three gives the full-degree example used in 21A. The next result needs no target choice.

### 6.1 · A direction can account for very few easy cosets

Fix $c>0,\ 0<\rho\le1$ and a uniform degree cap $D_n(k)=o(\sqrt{k\log n})$ for $n^\rho\le k\le n$. A $k$-flat is easy if the restriction of $M$ has a distribution of binary polynomials of degree at most this cap, with probability of error at most $n^{-c}$ at every point. For every $\epsilon>0$ and all sufficiently large $n$, for **every** direction $V$ of dimension $k$ in that range, the fraction of its easy cosets is at most
\[
 2^{-(1-\epsilon)k}.                                              \tag{9}
\]
The distribution can be chosen independently on each coset. In particular arbitrary adaptive trees or even flat covers using dimensions at least $h\ge n^\rho$ need $2^{h-o(h)}$ distinct directions for constant covered mass. Indeed each direction contributes at most its full easy-coset mass. A partition exclusively into such leaves has at most $2^{n-h}$ leaves, so for $h\ge(1/2+\epsilon)n$ such a partition is impossible. The direction count is also a restriction when $h$ is much smaller.

Choose information coordinates $I$ for $V$, so that its elements are $(y,Ly)$, $|y|=k$. If (9) fails, some fixed outside value $z$ has at least $2^{\epsilon k}$ offsets $a$ for which
\[
 (a+y,z+Ly)
\]
lies in an easy coset as $y$ varies. This follows by averaging the union of easy cosets in the full cube over outside values. The offsets need not represent different cosets. We use the common outside parametrization.

There exist four offsets $a,b',c',d$ from this set with pairwise Hamming distance at least three and at least $\delta_\epsilon k$ coordinates where $a_i=b'_i\ne c'_i=d_i$. To see this, pack a subset at mutual distance at least $\lambda k$, $\lambda>0$ sufficiently small that $H(\lambda)<\epsilon/2$. Greedy radius-$\lfloor\lambda k\rfloor$ deletions leave exponentially many points. Under four independent draws from this packing let $p_i$ be the probability of a one. The expected number of required coordinates is
\[
 \sum_i 2p_i^2(1-p_i)^2
 \ \ge\ \frac{(\sum_i 2p_i(1-p_i))^2}{2k}=\Omega_\epsilon(k),
\]
since two draws differ by at least $\lambda k$ except on coincidence. Repeated draws cost only $o(k)$ in this expectation. Choose an odd-sized subset $J$ of the required positions, $|J|=D=\Omega_\epsilon(k)$.

Fix the information parameters off $J$ so both pairwise weight differences within $(a,b')$ and $(c',d)$ are nonzero modulo three. The difference in each pair is a sum of at least three independent fair signs under a uniform choice off $J$. Its probability of zero is at most $3/8$ since at three signs the largest residue probability is $3/8$ and further averaging cannot increase the maximum. A union bound suffices. The common outside part cancels and the chosen differences are constant as we vary $J$.

Two distinct residue tests for a trit determine all three indicators by an affine combination over $\mathbb F_4$. Thus for each pair the two evaluations recover the character $\omega^{|\cdot|}$ of the first weight, for a primitive cube root $\omega$. Parametrize $J$ so that the first member of the first pair has bits $u$, and the first of the second has their complements. Dividing the two characters cancels the entire common outside part and yields a fixed scalar times $\omega^{2|u|}$. Inversion of a cube root is squaring. With four approximations and a constant number of field operations we therefore have a probabilistic polynomial over $\mathbb F_4$ for $\omega^{|u|}$ of degree $O(D_n(k))$ and pointwise error at most $4n^{-c}$.

Here is the rank contradiction in full. Write $r=(D-1)/2$ and $V_j$ for degree-at-most-$j$ polynomials on the $D$-cube over $\mathbb F_4$. For $g=\omega^{|u|}$, $V_r+gV_r$ spans all functions. Products of $\omega^{u_i}$ over subsets form a basis by tensoring the two independent one-bit vectors. Small subsets are in $V_r$, and large ones are $g$ times products of inverse factors on the complement. If a degree-$e$ polynomial agrees with $g$ on $T$, restricting this spanning assertion gives
\[
 |T|\le\sum_{i\le r+e}\binom Di .
\]
Fix coins with at most the average error. For $e=o(\sqrt{D\log n})$ the omitted binomial tail has fraction $n^{-o(1)}$ or larger. Indeed the central mass is $\Omega(1/\sqrt D)$ by Stirling, and the first $\lfloor\sqrt D\rfloor$ terms after the cutoff have ratio to the center at least $\exp(-O((e+\sqrt D+1)^2/D))$ by multiplying consecutive ratios, as $e+\sqrt D=o(D)$. This contradicts $4n^{-c}$. All constants are uniform for fixed $\epsilon,\rho,c$. This proves (9).

The argument applies directly to the modular component in 21A (8) and to the standalone linear-MC adversary $M$, also as the designated derivative of $tM$. For the mixed word $G+t u M+uP_0$, a common direction for the two $t$ settings at $u=1$ would allow subtraction on their common pieces. Arbitrary independent adaptive trees for these settings need not have large-dimensional intersections. We do not transfer (9) to that mixed word by subtraction.

### 6.2 · What unrestricted adaptivity achieves

For $n=2m$ query the parity of each disjoint pair. On an odd pair stop there, retaining one free bit with constant contribution one to the integer weight. On an even pair query the first bit, fixing both. Thus each pair has three leaves and the result has exactly $3^m$ affine leaves of constant weight. The number of leaves of dimension $j$ is $\binom mj2^{m-j}$ and their total mass is $\binom mj2^{-m}$. For odd $n$ fix the last bit too. In particular all but exponentially small mass has dimension at least $m/4$ by the binomial estimate. Even short exceptional pieces fit a fixed-saving explicit count. For a prescribed translate pair the same trick works simultaneously by making pairs within the two classes of equal shift bit and pinning at most two leftovers. It also handles the parity and tag factors by fixing the tags.

Thus a modular component alone cannot exclude adaptive pinning with exceptional small leaves even at exact degree zero. The tree has exponentially many directions. The worst path can have dimension zero. Whether **every** leaf can be required to have dimension at least $\sqrt n$ and low probabilistic degree with unlimited directions is left open. So is such a statement for the full 21A sampler. A direction lower bound and an exceptional-leaf upper bound have different quantifiers.

## 7 · Whole containment and short proof checking

Use the following two syntaxes from 21A §5.1. A literal selector supplies one explicit affine tree per clause. Each leaf chooses one literal. Charge the actual mass on which the chosen literal is false and require the sum $U<1/4$. An algebraic refutation, separately, uses the gate equations and the equations forcing all three literals false. Derive one from zero equations by XOR and multiplication by individual variables, using explicit squarefree lists. Each derived polynomial vanishes on every common solution by induction, so a derivation of one proves unsatisfiability. Soundness also allows explicit exceptional leaves with their full masses charged. Neither syntax permits a false negative penalty to be guessed as zero.

### 7.1 · A projected extension that defeats existential literal selection

Use [Li, Corollary 7.14](https://arxiv.org/pdf/2303.06802#page=38) as the external explicit affine-extractor theorem. For error $1/16$ there is a polynomial-time bit $f(y)$ on $r$ bits such that on every affine flat of dimension at least $K\log r$ its probability of one is in $[7/16,9/16]$. Take a uniform polynomial-size circuit for it, for instance by unrolling its polynomial-time computation.

Augment **any** projected 3-CNF PCP on $r$ padded seed bits by disjoint tags, with the same seed. Use two pinned proof addresses for zero and one, enforced by unit clauses. The projection choosing between them by $y_i$ supplies a raw input bit. Each gate of the computation at $y$ has a tag, queried on that same $y$. Enforce each binary truth table with the at most four clauses excluding its wrong triples, repeating literals to pad short clauses. Include two separate output copies $u(y),v(y)$, both forced to equal the computed bit. Finally include
\[
                         (u\ \lor\ \neg v\ \lor\ \neg v).
\]
All queries are projections and the address increase is $O(\log r)$. The decoder is fixed at each length. A perfect filling extends honestly, and NO soundness is preserved. For the unary construction the common canonical filling is in $\mathrm E^{\mathrm{NP}}$, including the new tags. Consequently under **either** whole containment assumption in the question it has the asserted small description at padded width $N=r+O(\log r)$ for all large lengths.

Take **any** filling, even one unrelated to this canonical computation. The selector for the last clause defines a predictor, outputting one on a leaf choosing $u$, zero otherwise. On every seed where it predicts $f$ incorrectly, some extension constraint is violated or the selected literal in the last clause is false. A violated constraint has every literal false. Hence $U$ dominates the predictor error, without a factor of two or a completeness assumption. On large leaves the error is at least $7/16$. Thus $U<1/4$ forces more than $3/7$ of the mass on leaves of dimension below $K\log r$. Each such leaf has mass at most $2^{-r+K\log r}$, so the tree alone costs $2^{N-O(\log N)}$ explicit leaves. Even free exact single counts would not rescue this syntax.

This is a structural counterexample to a universal conversion based on the easy honest word, projected queries, perfect completeness, and even easy local gate tables. It survives a change of the proposed witness. An algorithm may recognize and remove the extension or refute its last clause algebraically. The result does not prohibit that stronger verifier. In particular it is not a literal-selector lower bound for an unaugmented specific PCP.

### 7.2 · What algebraic coverage under the whole hypothesis would prove

For a fixed PCP in §5.3 form one more tagged word $W^+$ containing the YES bit at a distinguished address, and the first accepting proof if there is one, zeros otherwise. Its local obligations, valid at **every length**, are the clauses guarded by that bit, i.e. the flag implies each clause. The word is in $\mathrm E^{\mathrm{NP}}$ by explicit prefix queries. So are the polynomially many uniformly indexed gate values of the lex-first short circuit description when it exists. For the latter, first form the full table. Existence of a short description extending a prescribed prefix and computing that table is an NP question in the table size, by checking every input. Use a default value on failure. This is an actual consequence available under whole containment for the auxiliary languages too. It gives no checked equality between a second proposed evaluator and the first program.

Fix a computable total checking cap $2^{N-\omega(\log N)}$ and a uniform sound verifier of the indicated kind. Consider the short-description hypothesis for $W^+$ alone, with any polynomial description length. On infinitely many YES lengths, **every** such description of $W^+$ lacks an in-budget checked algebraic certificate of the guarded clauses, even though the guarded statement is true everywhere. In fact on those lengths no word with flag one has an accepting description and certificate. Otherwise guess the common description and certificate, check the flag directly and check the guarded clauses. The flag can be substituted as a constant from its checked evaluation. On NO the original gap rules out acceptance, and on all sufficiently large YES the alleged coverage gives acceptance. Finite exceptions can be hardwired. This violates the hierarchy by the same clock as §5.3. The argument also works for the charged exceptional-leaf variant. This is a conditional hard family of **true obligations** with an easy index for the guard and the proof, under the description hypothesis. Its source is the hierarchy. Using whole containment to prove the opposite coverage at $3N$ would itself give the desired exclusion by contradiction.

There is a separate, elementary obstruction to a proof checker using an external seed table only by value queries. Give a checker an arbitrary table $A$ on $r$ bits and the promise that it is identically zero or has at least half ones. Even with arbitrary nondeterministic proof strings, an accepting transcript on the zero table must query more than half the positions if soundness holds for all tables. Otherwise set all unqueried positions to one and replay the same transcript. This applies to a guarded one-clause requirement with fixed flag one, including any proposed algebraic proof whose only validation against $A$ is by such queries. All honest all-zero witness data, including answers to restrictions on the honest table, can be constant. A guessed restriction summary still has to be checked against $A$ for soundness. This obstruction is strictly about that access rule. It does not apply to reading the AND equations of a supplied circuit or to an oracle proof system with universal axioms for functions of $A$.

Thus the selector counterexample is unconditional within its stated syntax, and the black-box argument specifies the missing information in an evaluation-only approach. Neither is an oracle in which $\mathrm E^{\mathrm{NP}}$ has the asserted circuit containment. I have no separation for a general algebraic proof system with description access, and no logical nonimplication of coverage from a possibly false premise. Karp–Lipton style guessing followed by a universal consistency check would still need that check implemented inside the nondeterministic clock. Calling an NP oracle on the expanded constraints inside that clock is not licensed by the definition of the canonical language.

## 8 · Reproduction, scope and checks

Run from the worktree root.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -W error -B rhofloor/sketches/blueprints/seam_22a_dual_fourier_past_1p185_and_paired_3n/probe_seam22a.py)
~~~

The standard-library probe checks affinity, virtual limit, niceness, warning mode, bytecode mode and enabled assertions. The seed is 220428. The final run exited zero, using 20.395 user CPU seconds and 36,208 KiB peak RSS. Times and memory can vary. Every counted circuit is tested on every assignment. The distributions over larger descriptions are finite stress tests.

| Main comparison | Number |
|---|---:|
| All one-gate masks on two raw variables, all readouts, four operand flips | 4,096 |
| All two-gate masks on one raw variable with last-gate readout, sixteen operand flip patterns | 16,384 |
| Other circuits with 3–13 products, including 64 forced conditional/substitution tests | 2,252 |
| Total single and paired comparison cases in these groups, no mismatches | 22,732 |

* The first and third groups test the raw-rank versus dual rule, the forward baseline and the new pair algorithm. They include dense chains, triangular repeated fan-out, depth-three layers, arbitrary constant flips and genuine shifts checked pointwise. The second also checks the affine-difference depth-two specialization. Another 120 small bounded-depth tests check the upper-layer Fourier expansion, including 60 additional depth-two checks. Separate chain checks test the greedy span obstruction and moments in (6)–(7).
* On 240 random small systems the three representations of §1.2 match direct summation. Arbitrary cyclic instances are checked against direct enumeration and the general dual solver. The probe verifies the power inequalities, dimension drops, branch-work bounds, skip encoding and normalization by integer arithmetic. The cumulative counters through the first and third groups, including the preliminary core and reverse tests, record 41,320 rank-three splits, 17,831 rank-two splits, 529 five-form expansions and 4,990 return transforms. Small-rank base cases count as one bounded endgame. Additional tests check tie ranks at multiples of 2766 without exponential enumeration at those sizes.
* The special linear case has 480 random two-output trials with independent affine readouts, forcing the two suffix methods when feasible. The tested mask lists are compared with full filtering. All 2,864 allowed positive $(w,\tau)$ tests over triangular four-gate suffix matrices and output-mask differences also passed. The small tests deliberately vary thresholds and exercise nondefault branches. Only the specified asymptotic thresholds are used in the proof. The Python harness materializes tiny reference lists, sets, coordinate dictionaries and tables for falsification. The polynomial-space proof streams candidates and solves coordinates by elimination.
* The support example attains $2^m$ charged leaves through seven blocks. The probe tests the bilinear identity, repeated-product cancellation, full-rank character spans through odd dimension nine, 4,892 character recoveries, adaptive pair trees through fourteen inputs, the signed clause penalty, a two-copy selector with a product as target, and all short query subsets of a twelve-position table. These tests check the finite identities underlying the obstructions. The extractor theorem, hierarchy, PCP and preprint PRG are external inputs to the sections that cite them.

The main point for review is the disjointness of the two streams in §3 and the two conditional-rank cases in §4. No call on an unconstrained second copy is hidden in (8). The largest gaps left here are the distance from $1/3$, a deterministic additive gain on unrestricted descriptions, the all-large-leaves adaptive problem, and unrestricted algebraic coverage at the original $3N$ budget.
