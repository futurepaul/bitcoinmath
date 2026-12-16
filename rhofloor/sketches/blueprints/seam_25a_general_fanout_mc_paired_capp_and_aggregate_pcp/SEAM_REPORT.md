# Seam 25A · Shared products, joint reverse masks and aggregate verification

This builds on [24A](../seam_24a_paired_mc_past_1p5n_and_low_corr_pcp/SEAM_REPORT.md) at `8c8aa4ef6d71f977b50814af282c53db9f37af48`. The statements below are arguments for review, with a [finite audit](probe_seam25a.py). No priority claim is intended.

| Attack | Verdict | Result |
|---|---|---|
| 1 | **ESCALATE** | Replace the ancestor count $H$ by a recursively computed $J\le H$. In particular $s+F_{\ge2}\ge 2N-o(N)$ when each operand in those trees reads at most two single-use products. Arbitrary raw inputs and arbitrary shared fan-out are allowed. |
| 1, wide operands | **ESCALATE** | For arbitrary operand width, low rank distance to a one-use matrix gives a second theorem. In particular $F_{\ge2}\le N^{1-\xi}$ for any fixed $\xi>0$ suffices for $2N-o(N)$, even when $H$ is nearly $s$. |
| 1, negative tests | **KILL** | Always making the shared value affine can cost the whole incoming forest. Forcing every gate quadratic has a sharp $4N/3$ threshold in a particular fan-out-two family. **MUTATE** unrestricted bounded-degree collapse. |
| 2a | **ESCALATE** | Exact translated exponent $\gamma=19993991891/20000000000$. Solve for both character families in one stream and skip all zero propagation rows in the other. Success on the second test after failure on the first guarantees such a row. |
| 2b | **MUTATE** | A certified deterministic additive shortcut, and two **KILL** results for bounded-degree indistinguishability and individual Fourier queries. No faster general deterministic additive clock follows. |
| 3a | **KILL** | After arbitrary signed cancellations, translated aggregate queries still need large effective matrix rank. Universal splicing also survives aggregation. There is a quantitative reduction back to influence for well-conditioned aggregates. |
| 3b | **ESCALATE** | Language-specific hierarchy barriers for bounded overlap, for locally nonnegative quadratic scores of bounded interaction degree, and for perfect pair predicates. **MUTATE** unrestricted signed low-intersection verification. |
| 3c | **MUTATE** | Rectangle cover cost measures how much a trusted filter can defeat the splice. A simple syntax test attains complete evasion for copies on a restricted family. |

All ranks of bit maps ignore constants. Products are ANDs. All affine operations, exponents of signs and squarefree polynomial degrees use $\mathbb F_2$. Costs, probabilities, signal weights and penalties use ordinary arithmetic. Logs are binary. The input is an explicit program $z_i=U_iV_i$ with operands affine in the raw input and strictly earlier $z$'s and an affine output. There are $s$ products, excluding all affine operations. $O^*$ hides polynomial factors in the explicit description and dimensions. A seed is uniform, including in singular affine parametrizations. The one-point cube and empty programs are allowed.

## 1 · Retiring a shared root without making all its ancestors affine

**External structural input.** Use the polynomial-time family with threshold $k=O(\log N)$ in [Braulov et al., Theorem 2.1, citing Li and Zhong](https://arxiv.org/pdf/2612.22834#page=5). We use only nonconstancy on every $k$-flat, implied by nonconstant directional derivatives there, with $k\ge1$. Their unrestricted lower bound is $3N/2-O(\log N)$. The improvements here have graph hypotheses.

### 1.1 · A charge per tree

Count occurrences of a trace bit in later operand slots, including both slots of the same gate separately and excluding the final readout. Call the set used at least twice $S$, of size $F$. Remove **outgoing** edges from $S$. The remaining graph is a forest oriented toward later gates, including isolated vertices. The child lists $L_i,R_i$ of $i$ are the trace coordinates still present in its two operands. They are disjoint. Define
\[
 e_i=\max\left(1,\sum_{j\in L_i}e_j-1,\sum_{j\in R_i}e_j-1\right),
 \qquad J=\sum_{i\in S}e_i .
 \tag{1}
\]
The trees rooted in $S$ partition the former ancestor closure. Indeed every vertex in that closure reaches a first shared vertex along its unique forward path until sharing, including the case of a shared vertex itself. Each $e_i$ is at most its tree size by induction. Thus $F\le J\le H$. It suffices for $J=F$ that every slot in those trees has at most two children. The condition places no limit on the number of already shared summands.

For $K\ge1$ let $p_K=K+1+(K\bmod 2)$, the first odd integer strictly greater than $K$. There is a nonempty affine flat on which **all** products have degree at most $D=K+1$ and all shared products are affine, at codimension at most
\[
                    \frac{s+J+\lfloor s/p_K\rfloor}{2}.
 \tag{2}
\]
In fact the last numerator term can be replaced by the number of odd ordinary retirements in the construction.

Process gates in order. When a shared gate is reached, make its value affine immediately, a step called sealing below. Its later occurrences can all use this affine form. At any other processed gate retain for future use a sum of affine terms and roots of disjoint trees of retained vertices. Each tree has at most $K$ vertices. A retained vertex uses two affine combinations of raw inputs and its child roots. These are representations on the current flat. Further restrictions preserve them. The final readout can still use all past products. A tree of $b$ vertices has degree at most $b+1$, by taking maxima under sums and adding degree bounds under products.

At a new gate let $l,r$ be the **total retained sizes** on its sides. If $1+l+r\le K$ and no seal is required, retain that product with the contributing trees. Otherwise order the sides with $l\le r$ and call their values $A,B$.

* If $A$ can vanish, take a point witnessing this. Make the $l$ vertices affine through it in order, pinning one now-affine operand to its value there at each step. Pin the resulting affine $A$ to zero. At most $l+1$ equations retire $M=1+l+r$ vertices, including the gate. Its value is zero. The retired right trees keep their old degree guarantees. No retired vertex can return as a nonlinear input elsewhere in the forest.
* If $A$ is identically one, pass the **separate** trees of $B$ onward. Discard the left representation and the product vertex. When sealing, instead recursively make each original child on the $B$ side affine using its saved representation. Any previously bypassed child again uses just its transmitted side. The resulting $B$ is affine. No pin to an unattainable value is made.

Here is a detailed accounting of the recursion. In an ordinary subtree keep credit $w=n+t-2c$, where $n$ is its original vertex count, $c$ counts equations charged so far and $t$ counts odd ordinary zero retirements there. Before any request to seal the subtree, $w$ covers its total retained size. A zero retirement follows from $2(l+1)\le M+[M\text{ odd}]$. A bypass only gives up retained vertices. Such ordinary odd sets are disjoint and have size at least $p_K$. The same credit convention applies just before making the decision at a new vertex, with credit one plus both sides' total credits.

For any subsequent subflat, making the subtree output affine on a further nonempty subflat costs at most $(w+e_i)/2$ additional equations. Prove this by induction. An already zero output is free. For a retained root or a new mandatory seal, the zero procedure costs at most $(M+1)/2$. If bypassed now or previously, the induction costs at most half the sum of $w_j+e_j$ over the transmitted side. Credits on the other side are nonnegative and the vertex itself contributes one, so (1) suffices. Recursive calls are on disjoint original subtrees, can be made sequentially, and preserve affineness already achieved. This is an existence proof, requiring no efficient identity test. Summing over the disjoint final trees, charging seals only at the shared roots, proves (2). In particular a bypass inside a seal never creates multiple future nonlinear uses.

### 1.2 · Wide sums via a triangular correction of low rank

Write $M$ for the $2s$ by $s$ trace coefficient matrix. Let $M=M_0+G$ where both matrices respect the original strict order, each column of $M_0$ has at most one nonzero and $G$ has rank $a$. There is always such a decomposition with $a\le F$ by moving the shared columns to $G$. No search for an optimum decomposition is needed. For the structural family one has
\[
 N+a \ \le\ \left\lfloor\frac{s+\lfloor s/p_K\rfloor}{2}\right\rfloor
      + k-1+(a+1) W_D(k-1),\qquad
 W_D(i)=\sum_{j=0}^{D-1}(D-j)\binom ij .
 \tag{3}
\]
Binomial coefficients beyond the dimension are zero.

Choose independent rows of $G$ greedily in chronological order. Introduce formal raw variables $y_j$ for their values on the trace. At first use each such value depends only on products already computed. Substitute their linear combinations in place of $G$. On the augmented cube of dimension $N+a$ this leaves an ordinary forest. Its original consistency equations are $y_j=g_j z$, with $g_j$ the chosen rows. Over each $x$ the original graph has exactly one $y$, by the chronological choice.

A subtlety is that an arbitrary flat of the forest theorem could miss the graph. Run the ordinary construction with these modifications.

1. Maintain a formal affine flat and at least one **original graph point** on it. At the zero step require the witnessing point to be such a point. Use the current formal representations for pinning through it. All equations can be written using only $x$ and the $y$'s introduced through this gate, by pinning explicit affine formulas in these coordinates. In particular linearizing a pending product fixes one explicit operand after the earlier substitutions. There is no need to solve for that operand using future columns.
2. If no such zero exists, replace the gate by the transmitted side **on the whole formal flat**, even if some off-graph points disagree. Store this as its formal value. Subsequent substitutions and pins use the modified circuit. On the current flat, older formal values keep their degree bounds. On the original graph there, the replacement is correct. Retention and zero retirement work as before. This constructs degree-$D$ or lower formal values $\tilde z_i$ on the final flat, and costs at most $(s+\lfloor s/p_K\rfloor)/2$ equations.

On the final flat impose $y_j=g_j\tilde z$. Exactly the original graph points on the flat survive. The forward inclusion follows by the invariant. For the reverse inclusion, take a formal solution and induct in time, introducing each new coordinate before its first use. If all prior products are correct then its value is the original one at this $x$. At a bypass, the original graph extension of this $x$ therefore satisfies every pin up to that decision, since the pins involve only the already introduced coordinates and $x$. By the bypass rule its smaller operand equals one. Nonbypassed gates agree by multiplication and the identities from pins. One may store each formal gate expression at the time of its creation and merely restrict it later. This induction is why an arbitrary noncausal low-rank replacement would require a different proof.

To finish, on a $d$-flat let $b$ degree-$D$ or lower equations have a common point. They have a common $k$-flat of zeros if
\[
                         d> k-1+b W_D(k-1).
 \tag{4}
\]
From a current $i$-flat $x_0+Vt$ of zeros choose a complementary direction space of dimension $d-i$. For a fresh direction $u$ in it require each difference $P(x_0+Vt+u)+P(x_0+Vt)$ to vanish identically in $t$. The coefficient of each squarefree $t$-monomial of size $j$ has degree at most $D-j$ in $u$ and vanishes at zero. Terms of size at least $D$ vanish identically. Total degree of all nontrivial tests is at most $b W_D(i)<d-i$. The product of one plus each test has even value sum modulo two since every monomial misses a coordinate. The zero solution has a companion, giving the next flat. This proves (4) including $k=1$.

Apply (4) to the $a$ graph equations and the output fixed to its value at a surviving point. Projection of any resulting flat to $x$ preserves dimension by uniqueness of $y$, contradicting nonconstancy. This proves (3). For (2) apply (4) just to the output. Thus for fixed $K$,
\[
       s+J+\lfloor s/p_K\rfloor\ge 2N-2(k-1+W_D(k-1)).
\]
Taking $K$ arbitrarily large after fixing linear slack gives $s+J\ge2N-o(N)$, uniformly since $s>2N$ already suffices. In particular $J\le\eta N$ for fixed $\eta<1/2$ beats $3N/2$. For (3), $W_{K+1}(k-1)=O_K((1+\log N)^K)$. At $K=3$ and $a=o(N/\log^3 N)$ one gets $s\ge5N/3-o(N)$. For $a\le N^{1-\xi}$, $\xi>0$ fixed, every fixed $K$ works and $s\ge2N-o(N)$. The latter includes a single shared gate above an arbitrarily large forest of wide sums.

### 1.3 · Two distinct obstructions

**A seal can genuinely be expensive.** Take $b$ independent products $x_i y_i$, then $1\cdot\sum_i x_i y_i$, and give that product two later uses. It is the only shared vertex. Making it affine requires codimension at least $b$ even with extra unused variables. The polar bilinear form on the displayed $2b$ coordinates is nonsingular, pairing the two halves. The projected direction space must be orthogonal to itself, hence has dimension at most $b$ by rank-nullity. Pinning the $x$'s to zero suffices. For $b\ge2$ the root has charge $b-1$ in (1), exactly paying $b$ with the $b+1$ vertices before the two uses. This defeats a uniform constant charge for always sealing a wide sum, including a proposed two-pin rule. It does not refute a bound on the size of minimal circuits for the structural family.

**Fan-out two and simultaneous quadratics.** Use independent blocks of four gates with fresh arbitrary affine raw forms $a_i,b_i$,
\[
 A=a_1 b_1,\quad B=a_2 b_2,\quad
 C=(A+a_3)(B+b_3),\quad D'=(C+a_4)(A+B+b_4).
 \tag{5}
\]
The readout may include all blocks. Every block can be made quadratic with three pins, by making its first three gates affine in order. The factor three is sharp to leading order for the whole collection even when one asks only for a $k$-flat, $k\to\infty$, $k=o(N)$.

Choose all forms independently uniformly including constants. On a fixed $d=k$ flat their restrictions are independent uniform affine forms. The probability all four gates have degree at most two is at most $512\,2^{-3d}$. Here are the details with $L=2^d$. The quadratic parts $Q_A,Q_B$ are exterior products of the homogeneous forms. Each vanishes with probability $(3L-2)/L^2$ by counting dependent ordered pairs. Any nonzero value has probability $6/L^2$, since its alternating matrix has image the spanned plane, with six ordered bases. Given any previous gates, if either operand of a new gate has a fixed nonzero quadratic part $Q$ and both are at most quadratic, the chance of degree at most two is at most $4/L$. Vary just the other fresh linear part. The cubic change $Q\ell$ has kernel of dimension at most two, since a nonzero coefficient at $12$ determines each $\ell_j$ for $j>2$ from $\ell_1,\ell_2$ in the coefficient at $12j$.

* Both parts zero costs at most $9/L^2$. Then $C$ is a fresh product of affine forms. Its quadratic part vanishes with probability at most $3/L$, otherwise the last gate costs at most $4/L$.
* Exactly one nonzero costs at most $6/L$, and each later gate costs at most $4/L$ since $Q_A+Q_B\ne0$.
* Equal nonzero parts cost at most $6/L^2$ and $C$ costs at most $4/L$.
* Distinct nonzero parts must have intersecting planes. Otherwise the quartic term of $C$ is nonzero, as seen by changing coordinates to start with the four independent forms. For a fixed first plane there are at most $3L/2$ second planes meeting it nontrivially, taking one of its three nonzero vectors and a nonzero coset modulo that vector. Thus this case costs at most $9/L$ and each later gate at most $4/L$.

The constants sum to at most $63+96+24+144<512$. There are at most $2^{(d+1)N}$ choices of origin and basis. For $d>3$ take $b=\lfloor(d+1)N/(3d-9)\rfloor+1$ blocks. The union bound $2^{(d+1)N+(9-3d)b}<1$ gives a countermodel with $4b=(4/3+o(1))N$ products. A finite deterministic specification is the first successful coefficient list in lexicographic order, with no efficiency claim. Conversely $3b\le N-k$ always suffices for a $k$-flat. This locates the leading boundary **in (5)**. Indeed every gate already has degree at most six without restriction. The obstruction is to requiring degree two everywhere. It gives no barrier to allowing a larger fixed degree or to using cancellations in the readout.

## 2 · Exact counting with both character families

### 2.1 · Counting primitives inherited from 24A

Use the unchanged bounds $\gamma_1=23210/28371$ for one readout and $\gamma_c=18221/20000$ for arbitrary cyclic affine product equations. For clarity the following supplies the kernel justification and certificates. We also need affine tests on an input and its trace.

A quadratic sign under affine equations is summed by elimination. Solve the equations and sum two variables with a cross term using $\sum_{u,v}(-1)^{uv+uA+vB+C}=2(-1)^{C+AB}$, for $A,B$ affine independent of $u,v$ and $C$ free of those variables. An isolated variable gives twice an affine equality test. With external parameters the result is a scalar times an affine-space indicator times a quadratic sign, or zero. One can first insert tests by $[w=0]=2^{-1}\sum_h(-1)^{hw}$.

For $m$ triples $Z_i=A_i B_i$ in $v$ free bits and affine phase $L$, stack the homogeneous rows of the triples, of rank $D$. In the Fourier expansion of one indicator the coefficient at $(l,a,b)$ is $F(l,a,b)/4$, where $F(0,a,b)=2[a=b=0]$ and $F(1,a,b)=(-1)^{ab}$, by the four graph points. Sum characters over the $v$ bits. Surviving frequency tuples satisfy $\bar L+\sum_i(l_i\bar Z_i+a_i\bar A_i+b_i\bar B_i)=0$ where bars remove constants. On that solution space of dimension $3m-D$ when consistent, sum the product of $F$'s times the sign of the same combination of constants, with factor $2^{v-2m}$.

Here is the cost argument in brief. Set $(A_*,X_*,B_*)=(11451,8371,3388)/20000$. Unary weights $w_j(0)=j,w_j(1)=1$ for $j=2,3$ cost exponent $\min(k,m\log(3)/4)$ for $m$ weights on $k$ bits with a quadratic sign. Besides enumeration, on five arguments of one type put $y_6=\sum_{i\le5}y_i$ and $Q=\sum_{i<j\le6}y_iy_j$. Use
\[
 \prod_{i\le5}w_j(y_i)=w_j(1+y_6)\left((j^3+j)/2+(j-j^3)(-1)^Q/2\right)
 +(j^4-1)[y_1=\cdots=y_5](-1)^{y_1}w_j(y_1).
\]
At total six-bit weights $2,4$ the parentheses give $j^3,j$ respectively. At $0,6$ the correction gives the required totals $j^5,1$. Three calls remove four weights net. At most eight remaining arguments can be pinned by constant enumeration. Adding binary factors $f(l,c)$ with rows $(2,0),(1,1)$ gives exponent $A_* k+B_* m$ counting both types. Independent arguments split into $l=c=0$ or $l=1$ with losses $2A_*+B_*,A_*+B_*$. Constant $l$ reduces by affine tests. For variable $l$ and dependent $c$, at $l=0$ the value of $c$ decides between forcing $l=1$ and a unary weight. Interpolate the two unary bounds using coefficient $A_*$ on enumeration.

On $m'$ remaining triples and $h$ transferred quadratic terms use budget $X_* k+(A_*-X_*)(m'+h)+B_* m'$. Force $l=1$ when the zero triple is impossible, transfer $ab$ for $l=1$, and enforce $a=b=0$ with scalar two for $l=0$. These operations never increase the budget. Rank three splits into the zero triple and $l=1$ with losses $2X_*+A_*+B_*,X_*+B_*$. With variable $l$ and zero in the image, ranks one and two yield $w_2(l)$ and $f(l,c)$ respectively for an independent second coordinate $c$ at rank two. The sign is linear on the support since $lc=c$ there.

Let the remaining unsigned factors have $d\le2m'$ arguments of joint rank $t$. Keep the present variables, expose the arguments and sum out the old variables, or Fourier-expand these factors and sum out the old variables. Dimensions are bounded by $k,t,d-t+2h$ respectively. Indeed the normalized transforms by direct summation are $w_3/2$ and $f$ with exchanged arguments divided by two. On the radical of the old phase's polar form, of codimension at most $2h$, translation changes the phase by constants. The characters must match these changes, imposing at least $t-2h$ independent linear tests. Symbolic quadratic elimination preserves the required form. Thus one can use a dimension at most $\min(k,m'+h)$ fitting the budget. Initially the resulting exponent is
\[
                      (31581m-8371D)/20000 .
 \tag{6}
\]
For a program with raw operand rank $r$, before any extra equations $D=m+r$ by the trace columns. A raw output part outside the span cancels. Otherwise enumerate the $2^r$ images with equal multiplicity or apply (6). Intersecting these lines gives $\gamma_1 m$.

**Extra tests.** For $j$ affine tests on raw and trace coordinates one can always use $j+\gamma_1 m$ by characters. We will use a more efficient *all bins* implementation in §4. The raw rank in that implementation is taken before conditioning.

For the cyclic bound solve any preliminary affine tests, including splitting a sign by its value. Use (6) for $D\ge399m/250$. Below this use the primal budget $v_0D+(1-2v_0)m$, $v_0=1101/5000$. A rank-three split $A=Z=0$ or $A=1,Z=B$ reduces rank by at least two and removes one equation. At rank at most two inspect the affine image. Zero accepted points fail, one or two give affine tests, and a wholly accepted image disappears. A plane with three accepted points forbids one combination of two independent forms. For $t$ such forbidden pairs of rank $d$, complement to $ab=0$ and use $\min(p d,2t-d)$ with $p=2777/4000$. The first branches $a=0$ or $a=1,b=0$, losing one and two in rank, simplifying degeneracies. The second expands the two-bit indicator with coefficients $(3,1,1,-1)/4$ and enumerates surviving frequencies. At the crossing $d=2t/(1+p)$ the primal budget covers the minimum by $p(1+2v_0)\le1$, and slopes suffice elsewhere. At $399/250$ both budgets per equation are below $\gamma_c$.

For exact certificates take $q_0=10^9$. For $(U,i,j)=(672427206,11451,20000),(748176212,8371,20000),(618030525,2777,4000)$ use $(U-1)^j 2^i<q_0^j\le U^j 2^i$. Writing $a,x,v$ for the respective $U/q_0$, the integer comparisons after clearing denominators are
\[
 (a+a^2)^{20000}<2^{3388},\quad [x(1+xa)]^{20000}<2^{3388},
 \quad 3^{8549}<2^{13552},\quad v+v^2<1 .
\]
They bound the normalized sums of child costs and certify unary interpolation. The empty systems are direct sums over their affine domains.

### 2.2 · The two checks and the rows that never propagate

On $m$ gates with a raw first operand write
\[
 z_i^\kappa=(A_i+\kappa\alpha_i)(B_i+\kappa\beta_i+E_i z^\kappa),\qquad \kappa=0,1 .
\]
Here $A_i,B_i$ are raw affine and $E$ strictly lower triangular. Call $i$ live if $E_i\ne0$. Require $\alpha_i=1$ there. Allow **either** flip freely on zero rows. Write $\ell$ for the number live and $b=m-\ell$. Allow distinct trace readout masks $c^0,c^1$, an arbitrary raw affine phase and the tests
\[
                R z^0=Y(x),\qquad R(z^0+z^1)=w ,
 \tag{7}
\]
with $f$ rows, arbitrary raw affine $Y$ and constant $w$. The algorithm also allows repeated or zero rows. For
\[
 \epsilon=4857/100000,\quad \nu=1483/1000,\quad \lambda=1-2\epsilon
\]
the exact signed sum costs exponent at most
\[
           (1-\epsilon)m+\nu f-\lambda b .
 \tag{8}
\]
With $f=0$ one can instead use $\epsilon'=2239/46000$ throughout (8), hence also the simpler bound $43761m/46000$ strictly improving $1427m/1500$.

Introduce characters $a,h$ for the first and second checks, with scalar $2^{-2f}$ and phase $a\cdot Y+h\cdot w$. Back substitution gives the unique reverse masks
\[
 \lambda^0=c^0+R^T(a+h)+E^T u,\quad
 \lambda^1=c^1+R^T h+E^T v,\quad
 u_i=\lambda_i^0 A_i,\quad v_i=\lambda_i^1(A_i+\alpha_i).
\]
Each substitution adds $p_i B_i+v_i\beta_i$ to the phase, where
\[
 t=\lambda^0+\lambda^1=c^0+c^1+R^Ta+E^Tp,\qquad
 p=u+v,\qquad p_i=t_i A_i+\alpha_i\lambda_i^1 .
 \tag{9}
\]
Use $q$ for the rank of the rows of $E,R$ **projected to live columns**, and $q+j$ for their full rank. Thus $0\le j\le b$. The lost columns matter for the sum mask, even though the corresponding *rows* of $E$ cannot propagate.

**Scan.** Enumerate only $a$. Scan in reverse order. On a live row $t_i$ is fixed by the processed suffix, and $\lambda_i^1$ is affine in $x,h$. Try each $p_i$ by the affine test in (9), checking consistency. Propagate $v_i=p_i(A_i+1)$, by idempotence. At a zero row, leave $p_i$ affine and $v_i$ quadratic by (9) and its definition. There is no update to earlier coordinates. The phase at the leaf is quadratic, including the $p_i B_i$ on skipped rows. Sum it under the tests. This skips even gates whose $\lambda_i^1$ still varies. For example, if the only nonzero block of $E$ is a lower-left identity of side $m/2$, this scan takes at most $2^{m/2}$ leaves at $f=0$, for all readout constants. The example is one of the rank patterns behind 24A's blind mask relaxation.

**Joint guesses.** Guess $t$ on *all* coordinates in its affine space of dimension $q+j$. Guess $\lambda^1$ only on the live coordinates in its projected space of dimension $q$. On live coordinates $p_i,v_i$ are now affine in $x$. Use them to impose the entire $t$ equation and the live $\lambda^1$ equations by affine tests in $x,a,h$. Compute the remaining $\lambda^1_i$ as affine forms by their defining equation, since zero rows of $E$ make no contribution. On those indices $t_i$ was guessed, so $p_i$ is affine and $v_i$ quadratic. Again use a quadratic sum, **including** $a\cdot Y(x)$. Both characters are solved or summed inside this call. The missing side-zero equation follows by addition with $u=p+v$. Conversely for each $x,a,h$ the triangular recurrence selects exactly one guess. Guessing just the live part of $t$ without accounting for the other $j$ dimensions could leave a cubic $t_i A_i B_i$.

### 2.3 · Dispatch and exact powers

Write $b_0=2777/4000$, $\sigma=1-b_0$, $\phi=161804/100000$. Count zeros $z$ of $t$ **only on live indices**. With $a$ fixed, replace the live $A_i$ by separate formal bits. This can only enlarge the feasible prefixes. The test at $t_i=1$ always branches on the fresh bit. Among $z$ zero positions in a processed live suffix of length $d$, let $F_0$ be forced tests and $U$ positions with $p_i=0$. The fiber of formal bits and $h$ has dimension $f+F_0$ since each nonforced test consumed one dimension. Each of the $U$ formal bits is free since it made no update. Hence $F_0-U\ge-f$. Inductively
\[
       \sum_{\rm prefixes}(2/\phi)^z\phi^{F_0-U}\le2^d,\qquad
       \sum_{\rm prefixes}2^{\sigma z}\le2^{d+b_0 f}.
\]
At a zero position the child multipliers sum to at most two, by $(2/\phi)\phi=2$ for a forced test or $(2/\phi)(1+1/\phi)\le2$ for two children. The second inequality uses $\phi^{4000}<2^{2777}$. The omitted zero rows yield no tests. After summing over $a$, put $X=\ell+(1+b_0)f$ for the full-level exponent.

Take $(A,L)=(13/4,5871/10000)$ or, for the stronger bound when $f=0$, $(18/5,5522/10000)$. We need $\log(1+2^{-A\sigma})<L$. Use respectively $y=50220/100000,46630/100000$. For $A\sigma=i/j$ and $L=p/d$ verify $y^j2^i>1$ and $(1+y)^d<2^p$ by integer powers. This checks the actual rounded moment exponent directly.

If $2q+j>\ell+f$ use the full scan. The linear map from arbitrary $(a,p_{\rm live})$ to the live coordinates of $t$ has rank $q$. Choose $q$ information coordinates. Counting zeros there alone gives $\sum 2^{-A\sigma z}\le 2^{\ell+f-q+qL}$ over all those bit strings. Hölder on the two weights $2^{\sigma z}$ and $2^{-A\sigma z}$ with powers $A/(1+A),1/(1+A)$ bounds the feasible leaf exponent by
\[
                \frac{AX+\ell+f-q+qL}{1+A}.
\]
Every feasible prefix extends using any satisfying $x,h$ and the rest of the triangular scan.

Otherwise let $Y=q+j+qL$, $M=\lceil(X-Y)/((1+A)\sigma)\rceil$. Here $X\ge Y$. For $z<M$ use joint guesses. Enumerate fewer than $M$ zeros on the $q$ information coordinates, complete with $j$ further coordinates, and reject any pattern with too many total live zeros. With the $\lambda^1$ guesses, exponent including failed patterns is at most $Y+A\sigma M$ by $\sum_{i<M}\binom qi\le 2^{A\sigma M}(1+2^{-A\sigma})^q$. For $z\ge M$ scan and prune if the current zeros plus remaining live count cannot reach $M$. At live level $d$ the retained exponent is at most $d+(1+b_0)f-\sigma(M-\ell+d)\le X-\sigma M$. If $M>\ell$ omit this stream. Otherwise $X-\sigma M\ge f$, enough to start the scan. Attempted children are charged to their parents. This pays the traversal without assuming pruned prefixes extend into the selected region.

Up to constant rounding the last dispatch costs $(AX+Y)/(1+A)$. The increasing and decreasing lines agree at $q=(\ell+f-j)/2$ even if this lies outside the actual range. With $\theta=(1-L)/(2(1+A))$ their envelope is bounded by
\[
 (1-\theta)(\ell+f)+\theta j+\frac{A b_0}{1+A}f .
\]
For $j\le\ell+f$ weaken $\theta$ to $\epsilon$ (or to $\epsilon'$ for $f=0$). For $j>\ell+f$ use the full-scan bound with $q\ge0$, giving at most $\ell+f+A b_0 f/(1+A)$ and hence the same weakened inequality. Now $j\le b$ and $1-\epsilon+13b_0/17<\nu$ prove (8). In particular a skipped gate costs only $\epsilon$ in that bound. The gain over 24A uses both the projected mask geometry and the disappearance of the explicit first-character enumeration in the small-zero region.

### 2.4 · Unrestricted pairs and a third history statistic

Side zero has operands $A_i+P_i z^0,B_i+Q_i z^0$. Side one has the same masks and additional arbitrary constants $a_i,b_i$ in its operands. Readouts can differ. Put $d=z^0+z^1$ and call the differences $\alpha_i=a_i+P_i d,\ \beta_i=b_i+Q_i d$. A gate is inactive when both vanish.

Generate histories without guessing the input. Maintain the fresh tested rows $R$ with answers $w=Rd$ and the set $I$ of earlier inactive indices. The known span is generated by $R$ and their inactive unit vectors. For quotient rank below two put a known row first, using a swap or $UV=(U+V+1)V$ on both sides if needed. Test the first difference. On success (one) leave the second unread. On failure test the second and swap it to the front on success. Two failures record inactivity. Answer a test in the known span by combination, otherwise append a fresh row and branch on its answer. Fix all choices deterministically.

Consider the auxiliary law appending a fair $d_i$ at an active gate and zero at an inactive one. Given the history, the processed prefix is uniform subject precisely to the fresh equations and inactive zeros. This follows by conditioning successively on affine slices and then appending the prescribed bit. Fresh tests are fair and each inactive unit is independent since earlier tests use strictly earlier coordinates. At a leaf write $f=|R|$, $u=|I|$ and let $b$ count active gates whose **both** rows are known at the end of their local tests. In particular a rank-two first failure followed by success always increments $b$. Leaf probability is $2^{-f}$ and its difference flat has dimension $s-u-f$. Every true input follows one history. The law does not assert uniformity of real differences.

**Fixed differences.** Enumerate that flat. With $z^1=z^0+d$, impose at active gates with side-zero operands $U,V$
\[
 d_i=\beta_i U+\alpha_i V+\alpha_i\beta_i,\qquad
 z_i^0=d_i U\ \text{if }\alpha_i=1,\quad z_i^0=d_i V\ \text{otherwise}.
\]
The first identity follows by expansion and multiplying it by the indicated operand gives $UV$. Thus the affine tests are equivalent to the two original products. Each inactive gate needs one residual equation. Solve the affine tests, split on the affine readout sign and apply the cyclic counter to the $u$ equations. With $\delta=1779/20000$ the cost exponent is
\[
                               H'=s-f-\delta u .
 \tag{10}
\]

**Joint masks.** Introduce $f$ raw variables $y$ for $Rz^0$. At each known operand replace its trace part via the fresh rows and earlier inactive units. Use $y$ on side zero and $y+w$ on side one for the fresh rows, and the same values on both sides for the inactive coordinates. For an active gate replace at least the first row and **also replace the second whenever known**. Leave any other second operand in its oriented form with earlier inactive values substituted. A representation using the final fresh list and earlier inactive units is also safe and may give more zero rows.

At each inactive gate both operands are now equal across sides and raw affine after prior pins. Branch on one operand and replace the output with that bit times the other affine operand. Substitute in later gates, readouts and tests. Solve the branch equations on raw inputs and $y$ with full multiplicity. There remain $m=s-u$ products with flipped raw first operand, at least $b$ of them having zero propagation row. Impose exactly $Rz^0=y$ and $R(z^0+z^1)=w$. Inactive columns in the first test move to the raw right side and cancel in the second, giving (7).

For every solution the tests ensure every replaced operand agrees with its original value on the two transformed traces, including dependent rows. Hence both original triangular recurrences hold, as do all exposed differences. Conversely a true input in the history supplies unique $y$ and pins and recovers those traces by induction. Nothing requires guessing the common raw values again outside the sum. A later row in the representation cannot cause a circular evaluation since $y$ stays formal until the tests. The second replacement is the important departure from 24A §3.2. With the $u$ pins, (8) costs at most
\[
                         L'=u+(1-\epsilon)(s-u)+\nu f-\lambda b .
 \tag{11}
\]
Even if the actual count of zero rows exceeds $b$, this upper bound applies.

**Potential.** Use the cheaper bill per history. Both are nonnegative and each pays for its leaf. A polynomial factor for depth pays for all internal nodes. Put $\mu=1237/200000$. By $\min(H',L')\le(1-\mu)H'+\mu L'$ the total cost is at most
\[
 O^*\!\left(2^{(1-\epsilon\mu)s}\,\mathbb E[B^f Z^u T^b]\right),
 \quad B=2^{(1+\nu)\mu},\quad Z=2^{-\delta+(\delta+\epsilon)\mu},\quad
 T=2^{-\lambda\mu}.
\]
At rank zero the conditional multiplier is at most one. At rank one it is at most one on a known first success and at most $B(1+Z)/2$ on a known first failure. At rank two it is at most $B/2+B^2(T+Z)/4$. In particular **only one** fresh test occurs on the first-success branch. Integer certificates are
\[
 B<2^{61/3972}<1010702/10^6,\quad
 Z<2^{-305/3462}<940762/10^6,\quad
 T<2^{-12/2149}<996137/10^6 .
\]
Compare rational exponents and raise to denominators. Both nontrivial multiplier bounds are strictly below one even on these rational upper estimates. Induction gives expectation at most one. This proves the unrestricted exponent
\[
                 \gamma=1-\epsilon\mu
                 =\frac{19993991891}{20000000000}
                 <\frac{149959339}{150000000}.
 \tag{12}
\]
A translated pair on any affine seed image is included. The empty case is an affine sum. All searches can stream depth first. Matrices and masks have polynomial size. Normalizations are dyadic, local expansion coefficients have bounded bit size, and recursion depth is polynomial. Clearing common dyadic powers and adding even exponentially many contributions costs polynomial bit length. The schedules use rational comparisons only. These exact algorithms use polynomial space.

## 3 · What transfers

The external complexity inputs are [Williams, Theorems 2.1–2.2](https://people.csail.mit.edu/rrw/improved-algs-lbs2.pdf#page=7) for the unary nondeterministic hierarchy and model simulation, and [Ben-Sasson and Viola, Theorem 1.1](https://eccc.weizmann.ac.il/report/2014/017/download/#page=3) for the projected PCP. Fix a unary language in nondeterministic time $2^m$ outside time $2^{m-\lceil\log m\rceil}$, adjusting small lengths. The smaller bound at $m+1$ is $o(2^m)$. The accepting computation with guessed choices can be checked in time $2^m\mathrm{poly}(m)$, giving a proof and a seed padded to width $r=m+O(\log m)$, polynomially many queries with coordinates constants or possibly complemented seed bits, and a polynomial-size 3-CNF decoder. YES has an all-seeds proof and on NO every proof fails at least half the seeds for large $m$.

Recall the routing from [17B](../seam_17b_williams_6n_codesign/SEAM_REPORT.md). Use tagged tables for each literal occurrence starting at the seed and moving by successive coordinate overwrites to a common final proof table at the projected address. Permute representatives of used sources to their destinations by swaps using a zero scratch bit, fill repeats, constants and complements, restore scratch, and allow identity steps. Use separate intermediate tags. Charge the XOR on successive addresses of the same seed. Pin at most the two source bits determining the changed coordinate's old and new values for each transition separately. This yields translated pieces with their actual probabilities. Honest intermediate values apply the remaining operations before lookup, so collisions are consistent.

With initial literal falsities $u,v,w$ and a fresh per-clause seed table bit $z$, charge $uv-2uz-2vz+3z+zw$ in integers. The part before $zw$ is $3z,z,1-z$ as $u+v$ ranges from zero to two. Thus this dominates $uvw$ and equality holds at $z=uv$. Use $2ab=a+b-(a\oplus b)$ to reduce to singles and pairs. A seed rejected on the final proof pays at least one in routing or in clauses. The signed total has YES value zero for an honest word and NO value at least $1/2$ for every word. The number and sum of absolute weights are polynomial. If desired use reference bits to make everything pairs. Decode $D(s)=C(s,0)\oplus C(s,1)$. For a charge $b(\tau\oplus D(s)\oplus D(t))$ use instead
\[
 b(\tau\oplus C(s,0)\oplus C(t,0))+|b|(C(s,1)\oplus C(t,1)).
\]
Reference disagreement can decrease the target by at most $|b|$ in either sign convention, and zero references give equality. Unary charges read a reference pair.

Use increasing, polynomial-time recognizable padded widths $N=m+O(\log m)$. Store the lexicographically first all-seeds proof with honest auxiliaries on YES and zeros elsewhere. Generating the formula for all seeds and finding that proof by NP prefix extension takes $2^{O(m)}$ time including writing queries. This is one word in $\mathsf E^{\mathsf{NP}}$. Under an eventual $\lfloor cN\rfloor$ product bound for rational $c<1/\gamma$, guess the program, check syntax and evaluate on all projected terms. Accept below $1/4$. The deterministic counting time on **every** guess fits $2^{(1-\Omega_c(1))N}$ up to polynomial factors. Finite exceptions can be hardwired. This contradicts the hierarchy. Rational enlargement proves the counting transfer
\[
      \mathsf E^{\mathsf{NP}}\not\subseteq\mathrm{MC}(\lfloor cN\rfloor)
       \quad(0\le c<20000000000/19993991891).
\]
Only this algorithmic route is improved here. The external unrestricted structural lower bound is already stronger for the exclusion alone. An additive error below $1/(8(1+\sum|b|))$ per term would also suffice. An algorithm allowed to fail detectably could reject those guessed descriptions if YES completeness on some guess were independently guaranteed. Random false acceptance on a NO guess is unsafe.

## 4 · Additive counting

### 4.1 · A deterministic test for a useful prefix

Consider the actual translate $F(x),F(x+\Delta)$ on the full uniform cube. Affine seed images can instead be treated separately on the two sides. Choose $d$ affine observations $U(x)$ of the input and its first $k$ products. No program for a decoder is needed. For each label count the two output values and choose a majority $P(u)$ with fixed ties. Let $\eta$ be the sum of minority masses. This is exactly the least possible Hamming error of a function of these observations, by optimizing each label. Count the joint law of $U(x),U(x+\Delta)$ on a concatenation of the two $k$-gate prefixes. Evaluate the disagreement of their majority predictions. Its additive error is at most $2\eta$ by a union bound. For unequal seed images compute both predictors and add their errors. The certificate can reject if the error bound is too large. The factor two is attained even by the toggle bit with no observations, since the best constant predictor has error $1/2$ and predicts zero disagreement in place of one.

To tabulate a $d$-bit label, compute its $2^d$ character sums by the single counter, also with the output sign when needed. The inverse Walsh transform recovers the histogram and signed histogram by orthogonality, with $d$ stages of pairwise sums and differences, dividing by $2^d$. Their half-sums and half-differences give the two counts. Joint labels use $2d$ bits. Total exponent is
\[
                          \max(\gamma_1 s+d,\ 2\gamma_1 k+2d).
 \tag{13}
\]
This version uses exponential table space. For $d\le s/10,\ k\le2s/5$ the bound is below $0.92s$ for $s>0$. Polynomial space is also possible at smaller parameters. Stream joint labels and recompute both majorities and the joint bin by character expansion each time. This costs at most $\max(\gamma_1 s+3d,2\gamma_1 k+4d)$, below $0.92s$ for $d\le s/30,\ k\le2s/5$. Arbitrary truncation of a deep trace lacks this certificate. The method can try a polynomial list and fall back to (12). Arbitrary long computations on the observed labels, or departures on rare inputs, do not by themselves spoil the guarantee.

### 4.2 · Sharp failures of two additive shortcuts

**Bounded-degree moments, even with negligible error.** For $k\ge2$ set
\[
 P(x,l)=l+\sum_{i=1}^b\prod_{j=1}^k x_{ij},\qquad C(x,l,t)=tP(x,l)
\]
on independent bits. This costs $b(k-1)+1$ products. The designated influence is $1/2$. Uniform sampling conditioned on $P=0$ gives zero. Yet for **every** binary polynomial $Q$ of degree less than $k$ on all the bits the two sign expectations differ by at most
\[
 \left(1-2\prod_{j=1}^k(1-2^{-j})\right)^{b/2^k}.
 \tag{14}
\]
Indeed the density is $1+(-1)^P$ since $l$ balances $P$. Bound the correlation with $(-1)^P$ by taking $k$ independent uniform additive differences of $P+Q$. For a sign $f$, $(\mathbb E f)^2=\mathbb E_{h,x} f(x)f(x+h)$. Repeating with Jensen on the previous directions bounds the $2^k$-th power of the absolute mean by the mean sign of the $k$-fold difference. All lower-degree terms disappear. For one block each surviving term assigns all $k$ directions to distinct coordinates, giving the determinant over $\mathbb F_2$. Its probability of one is $\prod_{j=1}^k(1-2^{-j})$ by exposing independent columns. Blocks are independent. This proves (14). The product is at least $1/4$ by keeping the first factor and bounding the tail product below by one minus the sum of its deficits. It is at most $3/8$ for $k\ge2$.

Thus even an exponentially small bias for all affine tests at $k=2$ or for every fixed lower degree at larger $k$ is insufficient as a distributional promise. At $k=\lfloor(\log b)/2\rfloor$ for large $b$ the error in (14) is still at most $2^{-\sqrt b}$. Any linear combination of such signs with coefficient absolute sum $W$ changes expectation by at most $W$ times (14). Degree $k$ itself distinguishes perfectly by the phase of $P$. This tests the sufficiency of the moment guarantee. It leaves open particular generators with extra properties, including sums of independent sources. The conditioned sampler need not have short seed.

**Individual Fourier coefficients.** Use $2b$ bits in two halves $u,v$, $h$ other bits $w$ and a toggle $t$. Let
\[
                 F_{a,c}=u\cdot v+a\cdot w+ct,\quad a\in\mathbb F_2^h,\ c\in\mathbb F_2 .
\]
Each program uses $b$ products. The normalized sign spectrum is supported on the slice with last $h+1$ frequency bits $(a,c)$ and there equals $2^{-b}(-1)^{\xi\cdot\zeta}$ at first frequencies $(\xi,\zeta)$ by summing over $v$. The influence is $c$. A deterministic algorithm seeing only individual coefficients needs $2^h$ queries in the worst case even for error strictly below $1/2$. On the all-zero transcript fewer queries miss some slice of each $c$. Conversely probing one frequency on each $c=0$ slice suffices on this family. Also the autocorrelation sign mean is the sum of squared normalized coefficients weighted by $(-1)^{\omega\cdot\Delta}$, by expanding both signs and using orthogonality. Here every nonzero term has the same sign. Keeping only $K$ such terms leaves absolute sign error $1-K2^{-2b}$ for $0\le K\le2^{2b}$. Exact spectral sampling itself would give a bounded unbiased estimator. These are oracle and truncation barriers only. The displayed programs are easy by inspection.

Ordinary independent uniform input sampling already gives additive error $\tau$ with failure at most $1/(4M\tau^2)$ using $M$ samples by the variance bound and Markov on squared error. This randomized polynomial time does not supply the sound deterministic clock of §3. Neither (13) nor the two obstructions settle unrestricted deterministic additive CAPP.

## 5 · What survives averaging over queries

Use polynomially many explicitly described affine maps and rational weights of polynomial bit length per scalar answer. The black-box model allows polynomially many nondeterministic bits and polynomial-time adaptive processing. An unrestricted existential bit table on $N=m+O(\log m)$ address bits is the only large witness. Completeness permits some table, soundness must hold for every table. We distinguish this language-specific model from a promise to verify every diagonal in a codebook. Arithmetic on exact answers has polynomial bit cost since denominators divide a product of polynomially many supplied denominators and powers of two of polynomial exponent.

### 5.1 · Translated aggregates after all cancellations

Change XORs to products of signs $V(y)=(-1)^{C(y)}$ using $a\oplus b=(1-(-1)^a(-1)^b)/2$. Separate known constants, including loops. A translated aggregate is then
\[
          S(V)=\sum_{\Delta\ne0}\mathbb E_y\, W_\Delta(y)V(y)V(y+\Delta),
 \quad W_\Delta(y)=W_\Delta(y+\Delta).
 \tag{15}
\]
For an image $P$ of dimension $d$ with sign weight $w$, add $w\,2^{N-d}([y\in P]+[y+\Delta\in P])/2$ to its channel. This is an equality even for singular seeds. Let $M$ be the symmetric off-diagonal matrix with entries $M_{y,y+\Delta}=W_\Delta(y)$, and $D$ the number of distinct nonzero shifts before cancellations. Write $R=\operatorname{rank}_{\mathbb Q} M$ and $L$ for its number of nonzero rows. Then
\[
                              R\le L\le D R.
 \tag{16}
\]
Indeed the supports of $R$ basis rows cover all nonzero columns, each support having at most $D$ elements. Symmetry equates the row and column counts. The off-diagonal coefficients are intrinsic to the quadratic score on all words since the distinct unordered pair monomials in the independent signs are orthogonal. The diagonal was removed to avoid assigning spurious rank to a constant.

One can enumerate the $L$ addresses with polynomial overhead per address, even if most terms cancel. For each prefix cylinder $P_0$ test
\[
                       \sum_\Delta\sum_{y\in P_0} W_\Delta(y)^2>0.
\]
Expand squares of the explicit lists of affine indicators. Compute each intersection with $P_0$ by linear elimination, counting zero on inconsistency. Exact positivity decides whether to descend. Only polynomially many nodes per reported address and the empty root test are needed. This algorithm can stop after a specified cap.

Consequently on infinitely many YES lengths of the unary language in §3, every accepting path using translated aggregate answers and point reads needs an answer with $R>2^m/m^B$ for some sufficiently large fixed integer $B$. Otherwise cap the number of addresses per query at $D\,2^m/m^B$ rounded up, reject paths exceeding it and simulate on guessed bits for the enumerated addresses. A single sorted guessed dictionary, checked for strict order and merged with each sorted request list, enforces consistency across adaptive queries. Every partial dictionary extends. Simulating the scalar just adds its surviving coefficients times the endpoint signs. Sorting by repeated bit partitions or merge passes takes polynomial overhead per entry on multitape machines. With $B$ larger than all polynomial overhead exponents plus slack this contradicts the hierarchy after finite exceptions. Caps here and below can be imposed by work counters even if a promised structural parameter is difficult to recognize.

At those lengths some shift has at least $2^m/\mathrm{poly}(m)$ surviving addresses and some original nontrivial term has rank $>m-O(\log m)$ by the union bound on image sizes. This proof uses no access to individual oracle answers for the summands. Unrestricted high-rank unary means would evade this particular address bound.

### 5.2 · Isolating a channel and removing a nonuniform weight

There is also a worst-case **evaluation** reduction for a fixed aggregate. It need not reproduce an earlier transcript. Suppose a channel $\Delta$ of (15) has
\[
                 \beta=\mathbb E W_\Delta^2>0,\qquad
                 \mathbb E W_\Delta^4/\beta^2\le P .
\]
Write $W_\Delta=\sum_j a_j [y\in P_j]$ by the displayed symmetrization. Assume polynomial $P$, codimensions $O(\log N)$ for this channel's pieces, and for an approximate oracle also polynomial $\sum |a_j|/\beta$. For any inverse-polynomial tolerance, polynomially many aggregate evaluations on programs with $O(\log N)$ additional products recover arbitrary designated influence on $N-1$ other bits to that tolerance. Use the sign normalization in (15). If converting oracle units introduces another scale, adjust the tolerance accordingly.

Choose a binary linear hash injective on the shift list with polynomially many output strings. Repeatedly add a row halving the number of still colliding unordered pairs. A random row separates each such pair with probability $1/2$. Choose row bits by conditional expectation since an undetermined dot product on a nonzero difference is fair until its last nonzero position is assigned. After at most $1+\lfloor\log\binom D2\rfloor$ rows for $D\ge2$ no collisions remain. For $D=1$ use zero rows. For hash $H$, query signs multiplied by $(-1)^{r\cdot Hy}$ and average with multiplier $(-1)^{r\cdot H\Delta}$ over all $r$. Orthogonality isolates just the desired channel. These changes use only affine readouts.

Write $y$ in coordinates $(u,t)$ where adding $\Delta$ toggles only $t$. For any supplied bit $F(u,t)$ use its sign as $V$. To weight an isolated channel by an additional $[y\in P_j]$, flip the bit on the set $t=1$ whose **representative at $t=0$** lies in $P_j$. Take half the difference between the isolated original and flipped scores. This inserts the representative's indicator on both endpoints. The flip costs at most the codimension plus one product by a conjunction of affine tests. Summing with $a_j$ inserts $W_\Delta(u,0)=W_\Delta(u,t)$, giving the squared weight. Divide by $\beta$. The accumulated error from each aggregate evaluation at precision $\alpha$ is bounded in total by $\alpha\sum|a_j|/\beta$.

Put $D_0(u)=W_\Delta(u,0)^2/\beta$. Its mean is one and its second moment is at most $P$. By translating the supplied $F$ in $u$, the available weighted expectations use any translate of $D_0$. For $M$ calls to this weighted procedure one can make the average density within $\sqrt{(P-1)/M}$ of one in normalized $L^2$, deterministically. At each step choose a translate whose addition to the sum of centered densities increases squared norm by at most $P-1$. The cross term has mean zero over the translation. Its conditional expectation given a translation prefix is computable by expanding products of at most four affine indicators and counting affine solutions in the point and remaining translation bits. Choose the next bit minimizing that conditional expectation. The moments and $\beta$ are computable the same way. Cauchy–Schwarz now bounds error on **every** sign by this norm. Use $M\ge1$ large enough for half the desired error, and budget the oracle precision for the other half. Influence is one minus the sign mean, divided by two.

Large rank alone gives no quantitative conditioning. Multiplying an entire score by a tiny rational preserves rank and can hide it under additive noise. Low-rank pieces in the same channel may also have very high codimension. The exact support theorem and this conditional additive reduction have different hypotheses.

### 5.3 · Arbitrary affine pairs and universal copy checking

For a pair $Ax+a,Bx+b$ with a common uniform seed put $h=\dim(\mathrm{row}\,A\cap\mathrm{row}\,B)$. Complete a basis of the intersection separately to bases of each row space. Their union with the common part listed once is independent. Conditional on its common $h$ bits the addresses are independent and uniform on the corresponding affine images. Each address alone determines its common label, by the corresponding linear combination of its coordinates and known offset. Thus the pair sign mean is $2^{-h}\sum_t M_A(t) M_B(t)$ for the conditional sign means. This recovers the $h+\gamma_1 s$ clock in polynomial space with no assumption that the images themselves are disjoint. If $h\le\eta N$ on all terms, the corresponding sufficient transfer ratio is $c<(1-\eta)/\gamma_1$ provided the other costs and the canonical-word construction fit. In particular $\eta=18/100$ still allows a ratio above one.

Suppose the verifier must accept $(X,X)$ for each $X$ in a codebook $\mathcal C$ on two disjoint regions and reject every off-diagonal pair from that codebook. Allow arbitrary auxiliaries. Partition the word into $Y$ (the second copy) and $Z$ (all remaining entries). Permit a trusted admissibility relation on $(Z,Y)$ covered **exactly** by $K$ combinatorial rectangles, i.e. Cartesian products contained in the relation whose union is the relation. The cover can depend on the $b_*$ guessed bits. Require acceptance with an admissible witness on each diagonal and rejection on admissible off-diagonals. If $q$ scalar scores each contain at most $p$ affine pair, unary or point terms of shared rank at most $h_*$, then
\[
                \log|\mathcal C|\le b_*+\log K+
                         4qp\,2^{h_*}\log(2^N+1).
 \tag{17}
\]
Use $K=1$ without a filter. Pick one accepting witness per diagonal. Record its guesses and rectangle index. For each term and common label record, for each of its two marginal images, the number of ones on the whole image and in its portion in $Y$. Pad shorter records. Matching records permit taking $Z$ from the first and $Y$ from the second. This witness remains admissible and preserves conditional counts, hence all scalar answers. Induction reproduces even adaptive queries, a contradiction. The recording argument has no need to reveal those counts to the verifier.

One can replace the term charge by a cancellation-sensitive bound. As a function of the two sign vectors write a scalar as
\[
                      f(Z)+g(Y)+ Z^T M_{ZY}Y .
\]
Here the matrix includes both cross orientations. If its rational rank is $R$, record $g(Y)$ and the $R$ entries of $M_{ZY}Y$ on canonical independent rows. These determine the whole vector. Each recorded rational has polynomial bit length by common denominators, even summing over all addresses. For fixed polynomial bit cap $p_0$ including encodings and padding, the last term of (17) can therefore be replaced by $q p_0(1+\max R)$. This variant needs only a mathematical choice of canonical basis. Both versions allow unaries and nonlinear postprocessing.

For distance soundness on tables of length $M=2^r$ with tolerance $\lfloor M/4\rfloor$, greedily remove balls of that radius. Each ball has at most $2^{H_2(1/4)M}$ points, since its points each have probability at least $2^{-H_2(1/4)M}$ under independent flips of probability $1/4$ about the center. Here $H_2(t)=-t\log t-(1-t)\log(1-t)<1$ at $t=1/4$ by strict concavity. Thus one may use $\log|\mathcal C|\ge(1-H_2(1/4))M$. Likewise an injective code carrying $M/\mathrm{poly}(r)$ bits works for exact soundness, and for distance soundness given the requisite separation. At $N=r+O(\log r)$ with polynomial transcript parameters and $\log K=o(\log|\mathcal C|)$ this forces $h_*\ge r-O(\log r)$.

## 6 · Language-specific verifiers without universal copying

These results concern the unary hierarchy language of §3 itself. They require no richness assumption about the set of perfect proofs at a single length. The thresholds hold on infinitely many YES lengths on **every** accepting path, by the same finite-exception argument as in §5.1.

### 6.1 · Exact scalar transcripts with bounded overlap

Allow arbitrary affine seed widths and polynomially many exact aggregate requests, even adaptively, including arbitrary unary terms. Guess the entire polynomial transcript first, check the deterministic computation and obtain the list of maps. This is just a proposal to be checked. Call an endpoint image small if its dimension is at most $m-B\lceil\log m\rceil$, for a sufficiently large fixed $B$, and guess one consistent dictionary on the union of small images. Count endpoints with multiplicity, including both sides of a pair. Suppose each address outside that union belongs to at most a fixed $D$ large endpoint images. For $D\ge1$, one must have
\[
                           D h_*>m-O(\log m)
 \tag{18}
\]
on those hard paths satisfying this overlap restriction. More precisely it is impossible on every sufficiently large YES length to have some accepting path satisfying both the overlap restriction and $D h_*\le m-B\lceil\log m\rceil$. The case $D=0$ alone permits simulation. This result allows signed sums whose local summands may have either sign even on perfect witnesses.

Partition each large image into its $2^h$ conditional images from §5.3, taking $h=0$ for unaries. A point belongs to just one part per incident endpoint. Its list of part labels defines a cell of indistinguishable addresses. On the complement of the dictionary compute all cell sizes as follows.

* For each subset of at most $D$ large endpoints and every choice of their labels, count the intersection of the corresponding affine images by elimination. Include the empty subset. Subtract dictionary points lying in each intersection. To do this efficiently compute all memberships of each dictionary point and emit its contributions to subsets of size at most $D$, sorting and merging by key. This costs a polynomial factor per point for fixed $D$.
* To ensure soundness without trusting overlap, count **also** all $(D+1)$-fold intersections of the original large images **without labels**, subtract the dictionary points in them, and reject if any residual size is positive. This only uses polynomially many extra keys.
* In descending order of subset size subtract each exact cell size from the residual intersection counts for each proper sublist. Emit and merge these updates a level at a time. There are at most $2^D$ sublists per cell. This computes the exact membership counts by disjoint partition, including the empty cell.

Guess a number of ones between zero and the size of each cell. These choices are simultaneously realizable, by filling cells independently. Add the dictionary contributions and group the chosen counts by incident part labels. This computes all conditional means and verifies every proposed answer by §5.3, including queries crossing the dictionary. Small-image conditional counts are computed directly from the dictionary. Thus even exact transcripts can be checked in nondeterministic time
\[
               \mathrm{poly}(m)\left(1+2^{m-B\lceil\log m\rceil}+2^{D h_*}\right)
\]
on the capped paths. All joins use sorts on polynomial-bit keys and scans, avoiding a quadratic time dictionary assumption. Choose $B$ after fixing the overhead and $D$. This proves (18). In particular overlap at most five is impossible at shared rank at most $0.18m$ under these hypotheses.

### 6.2 · Local quadratic penalties with many overlapping images

Here the aggregate can have **unbounded** incidence at word addresses. Require that it be a sum of polynomially many expectations of quadratic multilinear penalties on slots of the same seed within each penalty. Each penalty has at most polynomially many slots, seed length at most $m+O(\log m)$, and rational coefficients. It must be nonnegative on the full Boolean slot cube and perfect acceptance must attain zero. Positive outer weights can be absorbed. Signed pair expansions of such penalties are allowed. Require soundness against every word attaining zero. The list can be determined by polynomial guesses before the score. Nonnegativity is a hypothesis about the verifier for all permitted guesses. This simulation does not need to decide general quadratic nonnegativity.

Join two slots by an edge for a nonzero mixed coefficient after expansion. Assume every such affine pair has shared rank at most $h_*$. If the maximum number of neighbors of any large slot is at most a fixed $D\ge1$, again
\[
                            D h_*>m-O(\log m)
 \tag{19}
\]
in the same capped sense as (18), without its overlap assumption. One can replace the degree condition by a direct cap on the rank of the concatenated neighbor maps, as the proof shows.

Guess the dictionary of all small slots as before. Two large slots cannot be adjacent under the proposed low cap, since their shared rank is at least the sum of their ranks minus the seed length, greater than $m-O(\log m)$ with constants fixed by the dictionary cutoff. For this argument take the cap on $D h_*$ to be $m-B'\lceil\log m\rceil$ with $B'$ sufficiently larger than $2B$ and the seed overhead. Each neighbor of a large slot has rank at most $h_*+B\lceil\log m\rceil+O(\log m)$ by the same inequality. Thus the concatenated neighbor map at each large slot has rank at most $D h_*+O_D(\log m)$.

At a fixed seed, substituting the small values leaves a constant plus a separate linear term $c_i b_i$ for each large slot $i$. The independent minimum is the constant plus $\sum_i\min(0,c_i)$. This lower bound is nonnegative even on seeds where several slots coincide, by the full-cube hypothesis. Compute its expectation exactly as follows.

* The constant part consists of unary and quadratic small terms. Use the guessed bits and conditional counts in §5.3, including when two small images overlap.
* For each large slot enumerate the **joint** affine image of all its neighbors. Lookup their small values and thereby $c_i$. Every joint image point has the same probability. Add its contribution to the minimum. When $c_i$ is nonzero, prescribe bit zero for positive and one for negative throughout the large slot's image of that seed fiber. The latter is an affine coset of a fixed direction space for the slot, independent of the label. There are no prescriptions for ties.

Reject unless the resulting sum of minimum expectations is zero. For each pair of slot lists test whether any opposite prescriptions intersect. For directions $U,V$ the cosets $a+U,b+V$ intersect exactly when $a+b\in U+V$. Sort the coset representatives by their syndromes modulo $U+V$ and compare opposite bits in common buckets. Include the dictionary as a list with zero direction, and include comparisons within a list. This takes polynomial overhead per entry, **without squaring the list lengths**. If conflict free, assign the prescribed bits, retaining the small dictionary, and fill all others arbitrarily. Every local minimum is attained. Conversely a perfect word achieves each independent minimum because each penalty and its independent minimum lie between zero and its realized value. It therefore obeys every prescription.

All lists fit the forbidden hierarchy clock with the stated slack. This proves (19), including a stronger formulation where the verifier merely has no large-large edge and each large slot's joint neighbor rank is at most $m-B'\lceil\log m\rceil$. In particular bounded-arity local replacements patterned on the four-slot clause compiler cannot use only $h_*=o(m)$. The proof needs a decomposition with the stated nonnegativity and edge conditions. A cancellation after adding many local polynomials need not give such a decomposition at the lower shared ranks.

For the special case of perfect Boolean pair predicates there is an even simpler argument, with no seed length cap. For each common label, guess a nonempty subset of allowed bit values on each side. Require their Cartesian product to satisfy the predicate. All address constraints are now unary lists on affine cosets. A conflict is an intersection of opposite singleton lists, checked as above. Completeness follows by using the realized sets, since conditional independence gives the full Cartesian support. Conflict freedom gives a valid word by pointwise choice. This costs $\mathrm{poly}(m)2^{h_*}$ and forces $h_*>m-O(\log m)$. This statement treats perfect acceptance of every predicate, without claiming that arbitrary signed scores are equivalent to those predicates.

### 6.3 · Trusted syntax

An untrusted auxiliary table purporting to certify a code condition is already part of $Z$ in (17). A filter depending separately on the two regions given a polynomial-bit certificate has a cover of size at most two to the certificate length, since each certificate defines a rectangle. Such a filter cannot repair universal low-rank splicing for the large codebooks above. This also applies to separated descriptions with a short interface, provided the actual allowed **word relation** is covered and spliced admissible descriptions can be used with the same guessed bits. In particular a trusted affine syndrome $AZ+BY=d$ of $t$ bits over the original binary tables has a cover by at most $2^t$ rectangles, fixing $AZ$ and the required $BY$ in each one. A small runtime for a joint test by itself says nothing about that cover.

For example, guess a program on $(x,t)$ and reject unless the coefficient of $t$ is zero in every operand and in the readout. This linear scan forces equality of the two slices. Every diagonal computable on $x$ within the same product budget has a passing description. The allowed relation is exactly the diagonal on those tables, so every rectangle in it contains at most one member, and the cover size equals the number of representable tables. Verification of this restricted equality now needs no query. To include arbitrary tables one may allow an unrestricted table shared by the two tags or a sufficiently large program, e.g. the sum of its minterm indicators. This last extension has no polynomial description guarantee. For $s=O(N)$ there are only $2^{O(N^2)}$ descriptions by counting the affine masks, far fewer than the universal packing size. Also a trusted **linear** relation on the two full tables can enforce exact equality just by taking their difference to be zero. Calling that relation trusted changes the soundness domain.

For the language-specific simulations, any extra criterion invariant and efficiently checkable from the guessed dictionary and cell counts in §6.1 can be imposed there. In §6.2 one may add forced values on further affine coset lists fitting its clock, using the same conflict test. A condition requiring the realized word to have a particular short circuit is generally outside these simulations. Neither closure of splices under that condition nor a short description for an arbitrary independently filled word follows. The tag-ignoring example shows precisely such a failure of closure. It supplies no compiler putting a hard language's honest proofs in the accepted syntax. The existence of a language-specific verifier with unrestricted global signed processing, large overlap and small shared rank remains open here.

## 7 · Reproduction, falsification controls and remaining gaps

From the worktree root run

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -W error -B rhofloor/sketches/blueprints/seam_25a_general_fanout_mc_paired_capp_and_aggregate_pcp/probe_seam25a.py)
~~~

The Python 3 [probe](probe_seam25a.py) uses the standard library, seed 250426, integer powers and exact fractions. It checks assertions, disabled bytecode, warnings as errors, nice value 10, address-space soft limit $2^{30}$ bytes and affinity cardinality one. Its linear algebra, dual, cyclic, exposure and portions of the test harness adapt the corresponding 24A routines. The finite oracle comparisons sometimes materialize tables, prefixes or all traces for inspection. This is separate from the space bounds for the algorithms.

| Test | Finite coverage in the pinned run |
|---|---|
| Two implementations of structural restriction | 2,294 runs total, including 373 seal bypasses and 78 ordinary bypasses valid only on the actual graph. The graph check compares both inclusions point by point. |
| Degree controls | Kernel and exterior-product counts through dimension five, four-gate block on a three-flat modulo affine shifts, parity of common zeros, degree sums and union-bound parameters. |
| Counting kernels | 1,200 cyclic systems checked against the dual and enumeration, 320 tests of the three representations, unary identities and integer certificates. |
| Reverse masks | 1,100 raw programs with checks against explicit character sums, 1,037 also with the full joint guessing route. All four-position triangular patterns and base masks with two character choices for the projected prefix moments. |
| Unrestricted | Empty program, 4,096 one-gate and 16,384 two-gate cases in the stated loops, 1,300 further descriptions including genuine translations. Both counters compared at each history on 21,381 descriptions, and 900 exposure tests checking mass and potential at each level. |
| Additive | 160 optimal-label and joint-law tests, signed inverse transforms, determinant differences through block width four, lower-degree correlations on small blocks and hidden Walsh slices. |
| Verification | 170 aggregate tests, 210 conditional-factorization and cell tests and 300 local-minimum simulations against exhaustive word filling, including 11 perfect and 289 imperfect cases. Also signed penalties, hash construction, rectangle and packing checks. |

The pinned run exited zero. The tests exercise zero-dimensional systems, dependent checks, constant-one operands, singular images, ties and cancellations. Finite agreement does not establish the asymptotic bounds, the cited external theorems or optimality outside the explicitly stated models.

The unrestricted structural target still needs either a way around repeated wide constant-one transmissions or a stronger treatment of many simultaneous graph equations. In exact counting, a live row may still be charged as if its propagation mattered to every remaining test. For additive counting, finding or replacing the predictability certificate on arbitrary inputs remains open. For verification, many overlapping large marginals with no bounded local decomposition can evade the two language-specific simulations. The results here give neither an unrestricted improvement over the structural $3N/2$ coefficient nor a superlinear lower bound or a separation of $\mathsf P$ and $\mathsf{NP}$.
