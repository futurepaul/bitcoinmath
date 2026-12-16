# Seam 21A · Counting by the dual of the gate equations

## Results for independent checking

| Attack | Verdict | Strongest result here |
|---|---|---|
| 1. High degree versus pinning | **ESCALATE** for exact degree, **MUTATE** for probabilistic degree | At $(1+\eta)n$ products, force high degree on every useful affine leaf simultaneously. At $(2+\eta)n$, combine this with exact degree $n$, probabilistic degree $\Omega(\sqrt{n\log n})$ at polynomial accuracy, and exclusion of both 20A slice languages. No $n^{1/2+\epsilon}$ probabilistic bound. |
| 2. Branching for the mean | **ESCALATE** | Deterministic **exact** single-output counting in polynomial space and time $O^*(2^{643s/762})$ for $s$ ANDs with arbitrary free affine wiring. This crosses $s=n$ through every fixed $s/n<762/643=1.18506\ldots$. The branches solve equations in Fourier variables. |
| 2. Unrestricted quadratic tests | **KILL** extrapolation from the directional property | The $q=o(n/\log n)$ range of 20A §3.9 is sharp in order for that obstruction. A variant with the same property allows $O(n/\log n)$ initial quadratic queries and one quadratic per answer, with subexponential exact counts even for pairs. |
| 3. Honest proofs | **MUTATE** | A checked algebraic certificate, and a separate way to use the single-output solver via literal selection. Neither is known to cover all honest witnesses under containment. |
| 3. Amplification | **KILL** automatic scaling by the listed operations | If there is an $\mathrm E^{\mathrm{NP}}$ witness exceeding $3n$ infinitely often, there is one doing so with an everywhere $4n$ upper bound. This tests black-box operations on a supplied witness, without claiming a nonimplication between open class statements. |

These are paper arguments. I make no priority claim. No general $3N$ influence algorithm, no determination of the general CAPP threshold, and no superlinear unrestricted MC or P versus NP conclusion is claimed.

I use [17B](../seam_17b_williams_6n_codesign/SEAM_REPORT.md), [19A](../seam_19a_adaptive_period_3n_influence/SEAM_REPORT.md) and [20A](../seam_20a_asymmetric_pcp_and_nonaffine_3n/SEAM_REPORT.md) at ec1b6a8. Logs are binary. Arithmetic on bits is over $\mathbb F_2$ unless specified. A program has $n$ input bits, $s$ products $z_i=A_iB_i$ in topological order, affine operands in $(x,z_{<i})$, and an affine output $L(x,z)$. The input is the program, including all masks. $O^*$ hides polynomial bit cost in $n+s$. The numerical statistic is the uniform mean of $(-1)^L$. Its unnormalized sum $T$ gives the exact number of ones $(2^n-T)/2$. A designated influence is the probability of disagreement of two translates, usually with $N-1$ live bits for a word of width $N$.

## 1 · Exact count past one product per input

### 1.1 · The dual affine space

Write $\bar A$ for the homogeneous coefficient row of $A$ in $n+s$ variables, $A_0$ for the constant. Let $r$ be the rank on the **raw inputs** of the $2s$ operand rows together. If the raw output row lies outside their span the mean is zero by pairing along a kernel direction. Otherwise enumeration in the $r$ independent coordinates gives time $O^*(2^r)$, including the weights of their preimages.

Here is the complementary bound. Introduce three binary coordinates $(l_i,a_i,b_i)$ per gate and solve the single vector equation
\[
 \bar L+\sum_i(l_i e_{z_i}+a_i\bar A_i+b_i\bar B_i)=0.                \tag{1}
\]
The nonempty solution space $D$ has dimension $k=2s-r$, since the $e_{z_i}$ supply all $s$ trace coordinates. Return zero on inconsistency. Write
\[
 Q=L_0+\sum_i(a_i A_{i,0}+b_i B_{i,0}+a_i b_i).
\]
Then
\[
 2^{-n}T=\sum_{D}(-1)^Q 2^{-\sum_i l_i}
      \prod_i [\,l_i=1\ \text{or}\ (a_i,b_i)=(0,0)\,].             \tag{2}
\]
The weight exponent is an ordinary integer. In fact sum over the trace with the indicator of each correct gate. Its expansion is
$[z=AB]=\tfrac12\sum_{l=0,1}(-1)^{lz+lAB}$.
At $l=0$ the only operand frequency is zero. At $l=1$ the four frequencies $(a,b)$ have coefficients $(-1)^{ab}/2$. Orthogonality over $x,z$ imposes (1). The unnormalized sum over $z$ cancels all $s$ initial factors $1/2$. Triangularity gives exactly one valid trace at each input. There is no small graph probability to estimate.

### 1.2 · Branch on a tuple, then sum all remaining weights jointly

Maintain affine coordinates on a subspace of $D$. The rank of a tuple is its image dimension there. Remove impossible branches immediately. Keep all factors $(-1)^Q$ in the sum even after restrictions.

* A fixed $l_i=0$ forces $a_i=b_i=0$. A fixed $l_i=1$ only contributes its scalar weight. A variable $l_i$ in a rank-one tuple determines both other entries. If the zero case is invalid, force $l_i=1$. Repeat forced operations to closure.
* For a variable $l_i$ of tuple rank $j\ge2$, split into $(l_i,a_i,b_i)=0$ and $l_i=1$. The former costs $j$ independent equations if feasible, the latter one. Count both subspaces recursively. Every child loses this variable $l_i$.
* Otherwise all remaining $m$ variable $l_i$ have automatic support constraints. The remaining problem is a quadratic sign summed over an affine space with the weight $2^{-\sum l_i}$. The $l_i$ can repeat and depend linearly on each other. Use the next lemma in $O^*(2^{m/2})$, or enumerate the $k$ remaining independent bits in $O^*(2^k)$.

Here and below $k,m$ in a node are its current quantities. Rank tests, restrictions and finding the forced equations are polynomial time. The branching loses more than one dimension on one child without requiring any shared operand in the given DAG.

### 1.3 · Exact weighted terminal lemma

This is a real rational specialization of the six-bit chain idea of [Qassim, Pashayan and Gosset, equation (10) and Theorem 2](https://arxiv.org/pdf/2106.07740#page=5). The following proof supplies the cost and normalization directly.

Use $w(0)=2,w(1)=1$, dividing by $2^m$ at the end. For six bits of integer weight $j$,
\[
 [j\text{ even}]\,2^{6-j}
 =10[j\text{ even}]-6[j\text{ even}](-1)^{\binom j2}
      +60[j=0]-15[j=6].                                          \tag{3}
\]
The four even weights give $64,16,4,1$. Each summand has affine constraints and at most a quadratic sign because the exponent counts pairs.

For $m>0$ choose the least positive $\ell$ with $4\ell+2\ge m+1$. Chain $\ell$ blocks of six, using one port at each end of a link. Put a fresh bit on one such port and its complement on the other. This leaves $4\ell+2$ external ports. Put the $m$ affine forms there, one extra bit $b$ and $p=4\ell+1-m$ zeros. Given the external forms, successive even-parity constraints force all link bits uniquely if consistent. Exactly one value of $b$ is consistent, by summing these constraints. Each link contributes the constant $w(0)w(1)=2$. For each fixed $b$ divide its sum by $2^{\ell-1+p}w(b)$, then add the two answers. This gives the desired product of $w$'s even for dependent forms. Use the ordinary unweighted sum at $m=0$.

Expand (3) in the $\ell$ blocks, substituting the affine forms. In each of $4^\ell=O(2^{m/2})$ terms solve the linear system and sum the quadratic sign. On independent bits the elimination
\[
 \sum_{a,b}(-1)^{ab+aU+bV+C}=2(-1)^{C+UV}
\]
for affine $U,V$ removes a cross term and its two variables. Finish affine signs by orthogonality. Each step uses polynomial time. Streaming the expansion and scaling (2) by $2^s$ use polynomial space and polynomial bit lengths, including all intermediate signed totals.

### 1.4 · Exponent audit

Use the potential $2^{a k+b m}$ with $a=131/250$ and $b=119/500$. At a terminal,
$\min(k,m/2)\le ak+bm$ since $a+2b=1$. Each binary split pays at most a fraction
\[
 2^{-b}(2^{-a}+2^{-2a})<1
\]
of its parent. For a rational check take $z=69545/100000$. Then $2^{-a}\le z$ and $(z+z^2)^{500}<2^{119}$ by integer powers. Forced restrictions never increase the potential. Stream a depth-first traversal. The polynomial depth pays for all internal nodes, including failed children. At the root $m\le s$, giving the bound
\[
 O^*\left(2^{\min\{r,\,(2a+b)s-ar\}}\right)
 \le O^*\left(2^{(643/762)s}\right).                              \tag{4}
\]
The intersection of the increasing and decreasing lines is at $r=643s/762$. This calculation matters when there are many redundant input coordinates. It suffices to compare integers to select the algorithm.

Thus every fixed $c<762/643$ gives a deterministic fixed exponent saving for exact single-output counting. At $s=n$ the worst upper exponent is $0.84383\ldots n$. Even $s\le(762/643)n-\omega(\log n)$ works for the weaker clock. The proof is independent of depth and probabilistic degree. At $1.5,2,3$ per bit (4) alone has already lost its guarantee. There is no proven upper threshold on CAPP here. Any definition by supremum of successful fixed ratios for single-output CAPP has lower bound $762/643$.

### 1.5 · Pairs and shared computations

For $F(y,0),F(y,1)$ or arbitrary affine translates of the same program, share the first $p$ products with input-only operands, since
$(A+\alpha)(B+\beta)=AB+\alpha B+\beta A+\alpha\beta$.
Then (4) applies to the XOR with $s'\le2s-p$. In particular $2s-p<(762/643-\epsilon)n$ suffices. The exponent also applies to any other explicitly constructed single program for that XOR. For a dense chain $p$ can be one. A separate primitive, [19A §6.1](../seam_19a_adaptive_period_3n_influence/SEAM_REPORT.md), keeps the two processed values affine with constant difference, pinning $\beta A+\alpha B$ when the operand differences $(\alpha,\beta)$ are nonzero and otherwise one operand. It gives at most $2^{\min(n,s)}$ affine leaves. The two estimates can be minimized. The new bound crosses $s=n$ for single outputs and for pairs with enough sharing. The general pair question remains open.

For clarity, applying (1) twice with the common $x$ gives $4s-r$ free coordinates and $2s$ tuples before simplification. Common inputs do not make the two trace parities equal. Counting the truth of one output at a time loses correlations. For example $x,x$ and $x,1+x$ have identical individual histograms and opposite disagreement probabilities. Even exact single-output counting in (4) cannot simply be placed in 17B §1d at the same ratio.

## 2 · Batches that defeat exact low-degree leaves

The inference $D\gg\sqrt n\Rightarrow$ multiplication depth $\gg\log n$ is false. A balanced conjunction has $n-1$ gates, depth $\lceil\log n\rceil$ and degree $n$. The sequential version has depth $n-1$ and the same function. Each has a short-circuit affine tree of $n+1$ leaves and probabilistic degree at most $\lceil\log(1/\xi)\rceil$ at error $\xi$ by random parity tests of the violations. The degree upper bounds $2^{\rm depth}$ and $s+1$ follow by induction and by eliminating distinct last products using idempotence, respectively. Neither implies the proposed sequential expenditure.

Here is a semantic counterexample to another part of that intuition. The property concerns the **output**, even after unrestricted adaptive affine pinning.

**Claim A.** Fix $\eta>0$. With probability $1-o(1)$ a polynomial-time sampler with at most $(1+\eta)n$ products gives a bit $G$ such that, on every affine flat of dimension $h\ge C_\eta\log n$, the exact binary degree exceeds $h^{1/2-\gamma}$ for every fixed $\gamma>0$ at sufficiently large $n$. More quantitatively it is
\[
 \Omega_\eta(h/\log^2(2h))\quad(h\le\sqrt n),\qquad
 \Omega_\eta(\sqrt n)\quad(h\ge\sqrt n).                           \tag{5}
\]
The second bound also holds at $\lfloor\sqrt n\rfloor$. One can require this **after adding a fixed target bit** on the cube, or after any of $2^{O(n)}$ fixed targets, chosen independently of the sampler. The program for $G$ has degree $O(\sqrt n)$ and multiplication depth $O(\sqrt n)$. Claim A does not force short depth or small degree for the external target.

This strengthens the exact-degree obstruction of 19A §1. A batch can miss an entire degree increment. The proof charges many such misses together. We give details since a separate union bound over the failure of each narrow batch would not suffice.

### 2.1 · Scales and the common quadratic layer

Assume $0<\eta<1$, shrinking to rational slack if needed. Use $p=\lceil(1+\eta/4)n\rceil$ independent products of two random affine input forms. Call their list $P$. Fresh random masks on a list use independent fair coefficients, and we allow constants. Put $L=\lceil\log n\rceil$, take $C$ a large power of two and let $j_*$ be the largest $j$ with $2^j C L\le\sqrt n$. For each scale
\[
 r=2^j C L,\qquad 0\le j\le j_*,\qquad H=\min(j+1,j_*-j+1)^2,
\]
allocate three pools of at most $\lfloor b n/H\rfloor$ gates each. Take $b=\eta/32$. The total fits for large $n$ by $\sum_j1/H<4$. Budgeting from both ends ensures $H r^2\le n$ since $(j_*-j+1)^2\le4^{j_*-j}$. The largest scale has $H=1$ and $r>\sqrt n/2$. For each scale choose an integer $D=\lfloor\delta r/H\rfloor$. Constants below can be chosen by fixing $b$, then $\kappa$ for the layer, then sufficiently large absolute constants in the probability bounds, then sufficiently small $\delta$ and sufficiently large $C$. In particular $r/H\to\infty$ uniformly and $H=O(\log^2(2r))$. Take $C_\eta\ge2C$ in (5).

On an affine parametrization by $r$ independent bits use the unique squarefree polynomial of each function. Order monomials first by degree, then lexicographically, greatest first. The possible leading monomials in a space are its pivots. They persist under enlarging the space. If the leading sets of two polynomials are disjoint their product leads on the union. Indeed repeated variables decrease degree and a lexicographically smaller pair of terms cannot tie the leading disjoint union at the same degree. Avoiding a prescribed set of $d$ variables removes at most $dr$ quadratic pivots.

With high probability $P$ has at least $\kappa r^2$ quadratic pivots on **all** the indicated flats, for small fixed $\kappa=\kappa(\eta)$. Here is the version of 19A §1.1 for growing $r$. For any subspace $U$ of dimension $\le\kappa r^2$ in quadratic coordinates, independent uniform slopes satisfy
\[
 \Pr[a\wedge b'\in U]\le 2^{-r+O(\sqrt\kappa\,r)+O(1)}.
\]
If $t=\lceil3\sqrt\kappa\,r\rceil+2$ independent $a$ each gave intersections of dimension at least $t$ between $a\wedge\mathbb F_2^r$ and $U$, their sum would have dimension at least $t^2-\binom t2$ by putting those vectors first in a basis. Hence exceptional $a$ lie in a space of dimension $<t$. For the others the wedge map for nonzero $a$ has one-dimensional kernel. The wedge is exactly the top quadratic part. Apply this estimate to the **current span** while it is too small. Failure at the end requires $\ge p-\kappa r^2$ failures to enlarge it. Union over their locations costs at most $2^p$. As $r^2\le n$, the resulting bound pays for $2^{n(r+1)}$ parametrizations with exponential slack in $nr$. This avoids an unaffordable enumeration of all quadratic spaces.

### 2.2 · The first pool gives high-degree masks

Write $E$ for the span of $P$, inputs, one and all finished batches at this scale. Run $2D$ batches of width $w=\lfloor b n/(2DH)\rfloor$. In each, adjoin products of a uniform mask in the preceding $E$ with a uniform mask on $P$. No within-batch dependencies are used. All degrees are $\le 2+4D$.

Take $t=\lceil K H r/b\rceil$ with $K$ a sufficiently large fixed constant. Choose the constants so that
\[
 w\ge4t,\qquad t\le \kappa r^2/16,\qquad
 (4D+60)r\le\kappa r^2/8 .
\]
Indeed $w\ge bn/(2\delta r)-1\ge bHr/(2\delta)-1$, so $\delta$ small gives the first inequality. The others use $r/H$ large and $\delta$ small. Temporarily use $j$ as a degree index on this fixed scale. For a fixed flat write $R_j(E)$ for the dimension modulo functions of degree $<2j$. Initially $R_1\ge t$. Given $R_j\ge t$ with $j\le D$, call this batch successful if $R_{j+1}\ge t$ at its end. Use the largest attained level up to $D+1$.

While $R_{j+1}<t$, choose a $t$-space in the **old** $E$ whose nonzero elements have degree $\ge2j$. For every such $A$, the map $B\mapsto AB$ on masks of $P$, modulo degree $<2j+2$ and the evolving span, has rank at least $\kappa r^2-(4D+2)r-t\ge2t$. Use all quadratic pivots disjoint from its leading set. In each coset of this $t$-space at most one first mask can have map rank below $t$, by subtraction. The conditional probability of no increment is $\le2^{1-t}$. A failed batch has at least $w-t$ such trials and costs at most $2^w(2^{1-t})^{w-t}\le2^{-tw/2}$ for large $n$.

Missing level $D+1$ at the end needs at least $D$ failed batches before stopping. The probability is at most $2^{2D-twD/2}$, which beats $2^{-4nr}$ by taking $K$ large, since $wD\ge b n/(3H)$ eventually. This holds simultaneously on all flats. In particular the final list supplies $t$ independent masks modulo degree $<2D+2$. A single random output mask is insufficient for our union bound.

### 2.3 · Extra pivots for the small scales

When $r>n^{1/20}$ skip this pool. Otherwise use the second pool to build another list $V$ of low-degree masks from $P$. The following detail allows a single construction to handle small terminal dimensions all the way down to logarithmic. Write $u=\log(r/L)$ and
\[
 J=\lceil .36 L/u\rceil .
\]
In this range, taking $C$ sufficiently large,
\[
 \sum_{i\le2J}\binom ri\le n^{.87},\quad 4J<.04L,\quad
 HJ/r\ \text{is as small as needed}.                              \tag{6}
\]
Indeed $2J\log(e r/(2J))\le(.72 L/u+2)(u+\log u+O(1))$. The ceiling contributes at most $.10L+o(L)$, and $H/2^j$ is bounded.

Start $V_1$ with $P$ and one. For $i=1,\ldots,J-1$ adjoin $\lfloor b n/(HJ)\rfloor$ independent products of a mask on $V_i$ and a mask on $P$. Write $V=V_J$. With high probability on every $r$-flat at least $n^{.69}$ degree-$2J$ pivots avoid **any** prescribed set of $\le4D+2+2J$ variables. Here is the growth argument, adapted from 19A §1.2.

Let $t'=\lceil K H r J/b\rceil$. During a stage call a degree-$2i$ pivot deficient if at least $2t'$ disjoint quadratic extensions are missing from the evolving pivots. When at least $2t'$ pivots are deficient, take their echelon rows. Every nonzero combination supplies rank $\ge2t'$ for multiplication by a mask on $P$ modulo the current span, by the missing leading sets of its leading row. As before, the next product fails to enlarge the span with probability at most $2^{-2t'}+2^{-t'}$. Deficiencies only disappear. By (6) at most $n^{.87}$ increments are possible, which is little-oh of the batch size. Thus the chance of ending with $\ge2t'$ deficient pivots is at most $2^{-(K-o(1))nr}$, including the choices of failed trials. Union over scales, stages and parametrizations.

With $M_i$ the number of pivots avoiding the forbidden set, $M_1\ge\kappa r^2/2$. Since $2t'\ll\kappa r^2$ and $(4D+2+4J)r\le\kappa r^2/4$ by the constant choices, at least half the eligible rows each have at least $\kappa r^2/2$ eligible extensions. A union is counted at most $\binom{2i+2}2$ times. Hence
\[
 M_{i+1}\ge M_i\kappa r^2/(4\binom{2i+2}2)
           \ge M_i\,\kappa r^2/(8J^2).
\]
This maintains the induction and gives $\log M_J\ge J(2\log(r/J)-O_\kappa(1))\ge .69L$, using $J\le L$ and $u$ sufficiently large. The same argument applies to every forbidden set after the choices.

### 2.4 · Readout and the union over target functions

Work in the vector space of tables modulo degree $<2D+2$ on a fixed flat. For small scales XOR $M=\lfloor b n/(2H)\rfloor$ independent triple products $A B B'$ with masks on $E,V,V$. For the large scales use $M=\lfloor b n/(24H)\rfloor$ independent products of one mask on $E$ and **24** masks on $P$. This fits the third pool. XOR the readouts over scales.

For a functional $\xi$ of the quotient let $\beta(\xi)$ be the expected sign of its value on one product. It is nonnegative by averaging the last mask. Set $v_0=\lceil 240 H r/b\rceil$. We show that the fraction of $\xi$ with $\beta(\xi)>2^{-v_0}$ is $2^{-\omega(nr)}$.

The following coset argument is useful for products of any fixed length. With current bias $>2^{-v}$, fix in advance a $(2v+1)$-space of choices of the next mask. Average the product of two signs with all other masks identical and this one sampled twice in the same uniform coset. This is the average of conditional squares, at least the squared bias. By multilinearity it is the average bias with that mask replaced by a uniform element of the small space. Zero costs $2^{-2v-1}$, so some nonzero element keeps bias $>2^{-2v-1}$. Pay for at most $2^{2v+1}$ candidates and replace $v$ by $2v+1$. The space can depend on earlier fixed choices, independently of $\xi$ at each node.

Use this step **once**, for $A$, in the high-degree space of §2.2, with $K$ chosen larger than needed for $2v_0+1$. For every resulting $S$ the leading degree is at least $2D+2$ and at most $2+4D$. There are $\le2^{2v_0+1}$ candidates.

On small scales the remaining bias is $2^{-\operatorname{rank} B_{\xi,S}}$ where $B_{\xi,S}(U,W)=\xi(SUW)$. Averaging over $W$ proves this formula. The dimension of the image as $\xi$ varies is that of the span of $SUW$ in the quotient, by transposition. Use §2.3 twice, avoiding first the leading set of $S$ and then also the first chosen pivot. This gives at least $n^{1.38}/2^{4J}$ distinct leading sets since each union admits at most $2^{4J}$ ordered splits. The uniform image thus has dimension $\ge n^{1.34}$. The number of matrices with the required rank $<2v_0+1$ is at most $2^{O(nv_0)}$ by factoring. Here $r\le n^{1/20}$, so the desired bound follows even after the candidate union.

On large scales **retain all 24 arguments**. Use a basis of the restricted $P$ span, of dimension $m_0=\Theta_\kappa(r^2)$. Its uniform coefficient distribution gives the same masks. The tensor
\[
 (U_1,\ldots,U_{24})\longmapsto \xi(SU_1\cdots U_{24})
\]
has image dimension $\Omega_\kappa(r^{48})$ as $\xi$ varies. Indeed choose 24 disjoint quadratic pivots in sequence avoiding the leading set of $S$. At each step at least $\kappa r^2/2$ remain, by the choice of $\delta$. The multiplicity per union is at most $48!$. All leading terms survive the quotient. It would be wrong to fix 22 more masks and count just the last matrix at these scales.

Here is the needed elementary counting bound. Among scalar $d$-linear forms on $d$ copies of $m_0$ bits, at most
$2^{O_d((v+1)m_0^{d-1})}$ have sign bias $>2^{-v}$, for integers $v\ge1,d\ge2$. For $d=2$ this is matrix factorization. For $d>2$ a fraction $>2^{-v-1}$ of first arguments have slice bias $>2^{-v-1}$, by averaging. They span dimension at least $m_0-v-1$. Choose a basis with at most $v+1$ exceptions, at cost $\le m_0^2$ bits. Pay $(v+1)m_0^{d-1}$ bits for unrestricted slices and use induction on the rest. This yields the bound, also when $v\ge m_0$. Here $v=2v_0+1=o(m_0)$. Thus the exceptional fraction is $2^{-\Omega_\kappa(r^{48})}$ including the candidate union. Since $r>n^{1/20}$ this is $2^{-\omega(nr)}$.

Finally the chance of any specified quotient value is bounded by the normalized dual average of $\beta(\xi)^M$, hence by $2^{-\omega(nr)}+2^{-v_0 M}$. This pays for all parametrizations, scales and prescribed targets. Condition on the good lists and, when analyzing one scale, the other scales' independent readout coins. A low-degree total output prescribes exactly one value in this quotient. There is no union over its low-degree coefficients. The integer lower threshold $2D+2$ on each tested flat gives (5) by taking the largest available scale not exceeding the desired dimension and restricting further. This proves Claim A.

### 2.5 · What this precludes

Even an arbitrary affine partition covering a fixed positive fraction with exact degree $\le h^{1/2-\gamma}$ on each $h$-dimensional piece costs $2^{n-O_\eta(\log n)}$ explicit pieces. The same holds with a global cap based on $n$ **if only widths $h\ge\lfloor\sqrt n\rfloor$ are admitted for the claimed shortcut**, since none of those pieces qualify. For smaller widths the bound must be read at the residual scale. Padding a small piece with dummy variables does not make its enumeration cheaper.

This includes adaptive affine operand pinning, with Dickson quadratic leaves as a special case. It excludes pinning to **certified exact low degree** in the stated range. Degree on a whole large flat alone does not lower-bound pointwise probabilistic degree on it. Counting by (2), uncharged sharing, and general nonlinear paths have different accounting. For small fixed $\eta$ where (4) applies, the sampler itself is easy to count despite the affine lower bound.

## 3 · One family against the two slice languages and low-degree lifting

### 3.1 · A balanced modular gadget and an arbitrary-field rank test

For $m$ data bits let $M(x)=[|x|\equiv b_0\bmod 3]$, choosing $b_0+m\not\equiv0\bmod 3$. With $\omega$ a primitive cube root in $\mathbb F_4$ the bit equals
$1+\omega^{|x|-b_0}+\omega^{-(|x|-b_0)}$. The coefficient of the full monomial is $\omega^{-m-b_0}+\omega^{m+b_0}=1$, since $1+\omega=\omega^{-1}$. Thus $M$ has odd weight. Compute it in $m-1$ products at depth $O(\log m)$. Compress disjoint triples $a,b,c$ to parity and the **complement** of the carry $c+(a+c)(b+c)$ with field operations on bits. Their new integer sum equals the old sum plus one modulo three. Update the target and repeat in parallel rounds. Two remaining bits need at most one product. The degree lower bound forces the bill. Put $P_0(x)=\bigoplus x_i$.

For odd $d$ let $a=(d-1)/2$ and let $V_j$ be the space of degree $\le j$ functions on the binary $d$-cube over a field. Take any $z\ne0,1$ in the field and $g(x)=z^{|x|}$. Then
\[
 V_a+gV_a=\text{all functions}.
\]
Indeed $\prod_{i\in S} z^{x_i}$ form a basis by the two independent one-bit vectors. Small $S$ are in $V_a$, and big $S$ are $g$ times products of $z^{-x_i}$ on the complement. If a rational function $A/B$ with both degrees $\le e$ is defined and agrees with $g$ on $T$, then
\[
 |T|\le\sum_{j\le a+e}\binom dj.                                   \tag{7}
\]
Restrict the spanning identity to $T$ and multiply by the invertible diagonal $B|_T$. Both spaces land in degree $\le a+e$ on $T$. This is a direct dimension argument of the Razborov–Smolensky type. It tolerates poles counted as errors. It also lower-bounds randomized pointwise exact agreement by fixing coins under uniform inputs.

For $d\ge n^\rho$ with fixed $\rho>0$ and error $\le O(n^{-c})$, $c>0$, (7) requires $e=\Omega_{c,\rho}(\sqrt{d\log n})$. To see the lower tail explicitly, the central binomial mass is $\Omega(1/\sqrt d)$ by Stirling. At distances $b\le d/8$ its ratio to the center is at least $\exp(-O((b+1)^2/d))$ by multiplying consecutive ratios and using $\log(1-t)\ge-O(t)$ for $0\le t\le1/2$. Sum $\lfloor\sqrt d\rfloor$ terms just beyond the cutoff. For $e\le c'\sqrt{d\log n}$ with $c'$ small enough this exceeds the stated error. Large $e$ already suffices.

### 3.2 · Simultaneous obstruction

On $n=m+2$ bits use the **single** word
\[
 F(x,t,u)=G(x)\oplus t u M(x)\oplus u P_0(x).                       \tag{8}
\]
Apply Claim A on $m$ bits with slack below $\eta$, including as targets all products of $M$ with two affine bits and all products of $P_0$ with one affine bit, added together. There are only $2^{O(m)}$ choices. On any affine $h$-flat in the enlarged domain there is a subflat projecting injectively to $x$ of dimension at least $h-2$, by taking a complement to the projection kernel. There $t,u$ are affine in $x$. Thus (5) persists up to constants and adjusting $C$. The cost is at most $(2+\eta)n$ for large $n$. The $tuM$ term gives full degree $n$ with no cancellation. This is a randomized sampler with a high-probability guarantee. A deterministic specification can enumerate descriptions of the sampler and test (5) with its actual integer scale thresholds on all flats and targets in $2^{O_\eta(n^2)}$ time, zero at finite failures. It is not a polynomial-time deterministic construction.

**Pointwise probabilistic degree.** Over characteristic two, subtract the two $t$ values at $u=1$ to recover $M$. On fixing one data bit to zero and one in turn we get two distinct residue indicators. The third is recovered by complementation of their sum. Thus four evaluations give $\omega^{|x'|}$ on the remaining bits by a linear combination over an extension. For other characteristics, take $t=0$ and both values of $u$. The XOR of the outputs recovers $P_0$, hence $(-1)^{|x|}$ using $1-2P_0$. Over those fields use $a+b-2ab$ for XOR. Fix one further bit if needed to make the dimension odd. In each case taking a common denominator costs only a constant factor in rational degree and a union bound costs only a constant in error. Equation (7) gives
\[
 \operatorname{pdeg}_{n^{-c}} F=\Omega_c(\sqrt{n\log n})
\]
over **every** field, even for randomized rational functions evaluated for exact agreement. This covers $\mathbb F_3$ and all fixed primes. Numerical closeness of real values and rounding after an arbitrary modular computation are outside (7). The modular gadget itself has a trivial symmetric count. For instance an odd weight can coexist with a mean within $O(2^{-m})$ of $1/3$ by the complex cube-root filter.

**Every affine choice of slice directions in 20A §5.2.** Suppose for every coset of one $h$-space, $h\ge\sqrt n$, the word had pointwise probabilistic binary degree $o(\sqrt h)$ at error $n^{-c}$. Intersect the direction with $t=u=0$, and kill one more data coordinate to use as a marker. Choose an odd-dimensional subspace of dimension $d\ge h-4$ of the resulting data space. Choose $d$ independent information coordinates $I$, giving the identity on the parameter $y$. Use the linear embedding $x(y)$ in this space with marker zero. For each of
$x(y)$ and $x(y)+{\bf1}_{[m]\setminus(I\cup\{\text{marker}\})}$,
toggle the marker and $t$ independently at $u=1$. All eight maps lie in translates of the same $h$-space. Within each such translate the parameter substitution is affine.

The recovered trit weights before toggling the marker sum to $2|y|+m-d-1$ modulo three. Their characters multiply, and an inverse or a square and a fixed scalar give $\omega^{|y|}$. The output has degree at most a constant times the hypothesized degree, with error at most eight times the original. This contradicts (7). In fact the maximum slice degree at that accuracy is $\Omega_c(\sqrt{h\log n})$. In the §5.2 language, for an XOR of $S$ systems of degree-$d_0$ zero tests, take $j=\lceil\log(S n^c)\rceil$ independent random parities of violations per system and AND their zero tests. This has pointwise error $\le S2^{-j}$ and degree $\le j d_0=O_c(h^{1/2-\gamma})$ by that language's cap. Hence **no such slicing works**, including independent systems on each coset. It would be insufficient to show only high global degree.

**20A §5.3 even with arbitrary slice permutations.** A full-degree binary word has odd total weight by summing its monomials. Each $h$-bit slice carrying a polynomial of degree $<h$ after any bijection has even weight. Summing over all slices contradicts (8), without testing conjugates. This is an exact obstruction and a single edit can remove the parity witness.

The same single function can be embedded as a designated derivative by one more bit and product $v F$. These arguments concern the resulting function on its live coordinates. They do not show that a particular PCP checks it. Nor do they rule out certificates defining a different near-perfect word.

### 3.3 · What the construction defeats

The probabilistic lower bound rules out using a small degree parameter to infer a sublinear seed from [Chattopadhyay et al., Theorem 4.3](https://arxiv.org/pdf/2609.28839#page=18), whose stated sufficient seed bound is $\widetilde O(D^2\log^2 n\log(1/\epsilon))$. It gives no lower bound on the actual generator or a mean computed on (8). The obstruction to affine leaves is for **exact** degree, while the stronger probabilistic statement about restrictions is for a **common direction**. Different directions chosen by a decision tree may evade that statement. For $G$ alone (4) already bypasses the pinning obstruction. For (8) I do not give a general fast count.

I did not obtain a power exceeding $1/2$. [Viola, result (1)](https://zesty.cs.uchicago.edu/articles/v022a007/) gives near-linear probabilistic-degree lower bounds in $\mathrm E^{\mathrm{NP}}$ by a different method. It does not supply linear MC for its function. The phase dimension estimate in (7) has only a binomial-tail deficit, exponentially small in $n^{2\epsilon}$ at degree $n^{1/2+\epsilon}$. A claim at that exponent and inverse-polynomial error needs more than this estimate. The sampler in (8) does answer the simultaneous high-degree and resistance-to-pinning question at the $\sqrt{n\log n}$ scale.

## 4 · What genuinely adaptive quadratics change

**Claim B.** For every fixed $\eta>0$ there is a randomized sampler at $(3/2+\eta)n$ products satisfying, with high probability, both

1. for every $v\ne0$ the derivative is nonaffine on every affine $r$-flat, $r=C_\eta\lceil\log n\rceil$, even if the flat does not contain the direction,
2. the word has the form $Q_{Z(x)}(x)$, for $h=O_\eta(n/\log n)$ fixed quadratic bits $Z$ and a quadratic $Q_z$ depending on their values. The latter is computable in coefficient form in polynomial time from the sampled program with its layout and $z$.

Thus one can use a quadratic tree of depth $h+1$ and size $O(2^h)$. Its last query can be a different quadratic on every branch. In particular these examples simultaneously require nearly $n$ fixed quadratic indices with one free added quadratic by 20A §3.1. The ratio $3/2$ in that directional condition and the order of the adaptive prefix rank are separate issues.

### 4.1 · Modify the lists of 20A

Take $\lambda=\min(\eta/10,1/100)$ and the following independent random choices, conditioned only on the earlier lists needed to define each mask. Keep the global quadratic layer $P$ at $\lceil(1+\lambda)n\rceil$ products. Compress it to $h=\lceil A n/r\rceil$ independent random linear combinations $Z$. Use $b_1=\lceil(1/2+2\lambda)n\rceil$ products $R$ of random affine forms on $(x,Z)$. Put $H_0=(1,x,Z,R)$.

Crucially the growth list now starts with **only** $(1,Z)$, with **no raw inputs** and no uncompressed $P$ or $R$. Grow as in §2.3 at $r=C L$ with $L=\lceil\log n\rceil$ and pool $\lfloor\lambda n\rfloor$, $H=1$, using $Z$ in place of $P$, and call the result $V$. XOR $\lfloor\lambda n\rfloor$ independent triple products with the first mask on $H_0$ and the other two on the growth list $V$ at cost two each. Total $\le(3/2+6\lambda)n+2$. Choose $\kappa$ for the initial layer with slack $\lambda$, $A$ sufficiently large depending on it, and $C$ sufficiently large for the growth lemma with half that pivot density. Then $h=o(n)$.

On every $r$-flat the projection of $P$ onto quadratic coefficients has rank $\ge\kappa r^2$ by §2.1. Conditional on that event each $Z$ draw has uniform quadratic coefficients in the projected span. While rank is below $\kappa r^2/2$ a failure to increment costs $\le2^{-\kappa r^2/2}$. The probability of missing that threshold on one flat is at most
$2^h 2^{-(h-\kappa r^2/2)\kappa r^2/2}$. Choose $A$ so this pays for all parametrizations. The argument of §2.3 uses only these pivots at its start, so the absence of raw coordinates does not harm it. In particular for **every** nonzero selector $S$ of degree $\le8$,
\[
 \dim\langle UV:U,V\text{ growth masks}\rangle|_{S=1}\ \ge n^{1.3}.   \tag{9}
\]
Multiply by $S$, choose two degree-$2J$ pivots avoiding its leading set and each other, and divide their number by $2^{4J}$ as in §2.4.

### 4.2 · Check the all-shifts assertion

For completeness these are the difference and readout checks adapting 20A §§3.4–3.7. With high probability every nonzero difference of the $(x,Z)$ inputs changes at least $\rho n$ operand pairs of $R$, for sufficiently small fixed $\rho>0$. The union bound is
$2^{n+h-2b_1}\sum_{i\le \rho n}\binom{b_1}i3^i=o(1)$.
For each parametrized flat $x+Bz$ and shift $v\ne0$, use subscripts 0 and 1 on the two parallel parametrizations. Expose the $R$ pairs one at a time. At a pair $L,M$ condition on their two differences $l=L_0+L_1$, $m'=M_0+M_1$. Both differences are affine in $z$. Each operand independently retains a space of variations with at least $\kappa r^2/2-r-1$ quadratic pivots on side zero, since imposing an affine difference costs at most $r+1$ equations. If active at the anchor, say $l(0)=1$, vary $M$ in
\[
 L_0M_0+L_1M_1=lM_0+m'L_0+lm'.
\]
At least $\kappa r^2/2-O(r)$ pivots survive by avoiding the leading set of $l$. The other active case interchanges the roles.

While the difference span of $H_0$ has dimension at most $T_0r$, the conditional probability of activity and no increment is at most $2^{-\kappa r^2/2+O((1+T_0)r)}$. Missing the dimension threshold on the good code event requires $\rho n-T_0r$ such failures. Union over $2^{b_1}$ locations and $2^{n(r+2)}$ geometries. The probability tends to zero for every fixed $T_0$. Here the local conditional bound is used **without** conditioning on global code success.

Fix all successful lists. For a dual table $\xi$ the triple bias comes from
$\sum_z\xi_z(U_0V_0W_0+U_1V_1W_1)(z)$.
Take $v_0=\lceil K r\rceil$ for $K\lambda>5$ and $T_0>2K+4$. If bias exceeds $2^{-v_0}$ the coset-square step of §2.4 on a $(2v_0+1)$-space of $H_0$ with injective difference gives a candidate $U$ with $U_0\ne U_1$ and remaining matrix rank $<2v_0+1$. At least one selector $U_0(1+U_1)$ or $U_1(1+U_0)$ is nonzero, of degree $\le8$. Restricting $\xi$ to its support leaves just one endpoint. Equation (9) there implies matrix image dimension $\ge n^{1.3}$. There are only $2^{O(nr)}$ low-rank matrices, candidates included. Normalized Fourier inversion bounds the probability of any affine target derivative by
$2^{-n^{1.3}+O(nr)}+2^{-v_0\lfloor\lambda n\rfloor}$ **per target**. Union over geometries and $2^{r+1}$ targets proves item 1.

### 4.3 · The final query and the cost of counting it

Fixing $Z$ makes the $R$ bits quadratic and the growth masks constant. Thus only the first factor of each final triple can remain nonconstant. This proves item 2. Using the joint list in all three factors, as in the earlier construction, could instead leave degree six.

For an affine input restriction the exact sign sum is
\[
 2^{-h}\sum_{z,a\in\mathbb F_2^h}(-1)^{a\cdot z}
              \sum_x(-1)^{Q_z(x)+a\cdot Z(x)} .
\]
Every inner sum is quadratic. With two translates use $Z$ and the affine differences of $Z$ as joint indices, or simply concatenate both lists for time $O^*(2^{4h})$. This also works on unrelated affine projections. The prefix spans at most $h$ quadratic parts modulo affine. Conversely (6) of [20A §3.9](../seam_20a_asymmetric_pcp_and_nonaffine_3n/SEAM_REPORT.md) forces $\Omega(n/\log n)$ maximum path rank for such a small explicit tree with this directional property. Unbounded adaptive queries really do evade that obstruction. This does not prove a universal efficient tree or a lower bound for DAGs sharing subproblems.

## 5 · One-sided verification and amplification

### 5.1 · Two support tests

Use the external unary hierarchy and nondeterministic simulation in [Williams, Theorems 2.1–2.2](https://people.csail.mit.edu/rrw/improved-algs-lbs2.pdf#page=7) and the projected [Ben-Sasson–Viola PCP, Theorem 1.1](https://www.ccs.neu.edu/home/viola/papers/AC0PCP.pdf#page=3) under the parameters of 17B §1. The unary language has nondeterministic time $2^m$ and lies outside time $2^{m-\lceil\log m\rceil}$. At padded address and seed length $N=m+O(\log m)$ there are polynomially many projected queries and a fixed polynomial-size 3-CNF of responses. Completeness is perfect and NO rejection has probability at least $1/2$ on uniform seeds for every proof. Every occurrence reads one common proof $C$. Let $u_{ji}$ be its three false bits for clause $j$. Before routing take
\[
 S(C)=\sum_j \mathbb E_y \prod_{i=1}^3 u_{ji}(y)
\]
with integer products. This is a direct-acceptance version of 20A (2), avoiding the intermediate tags and copies. For the routed score of 17B the analogous numerical test would need the common word with all its tags, weights and actual affine endpoint distributions. A uniform bit tolerance $1/(8B)$ handles total coefficient mass $B$ there. A solver for arbitrary $3N$ influence would suffice by that report. An arbitrary single-output CAPP solver at $3N$ alone is missing a composition argument.

**Algebraic certificates, no mean calls.** Guess one program. For each clause create variables for the seed and the three projected computations, with gate equations over the Boolean ring and three more equations $1+u_{ji}=0$. Shared wires may be identified when they have been derived by the same operations on the same inputs. Check a derivation of $1=0$ by XOR and multiplication by individual variables from these equations. Use explicit squarefree lists, combine duplicates, and charge the whole verification time. Each derived equation holds on every common solution by induction, so acceptance certifies $S=0$. The checker only needs clauses used in the proof, after validating references. One can also omit a checked exceptional set of seeds of small total mass. For example allow a partition by a supplied affine decision tree per clause, refute on its nonexceptional leaves after substitution, and sum the actual masses of all exceptional leaves over all clauses. The union bound gives an upper bound $U\ge S$. Accept if $U<1/4$. This last variant permits short certificates of low aggregate penalty without requiring perfection. Malformed or over-budget guesses fail.

This can ignore real data on **checked** positions. Take a projected clause with false bits $g(y),z,g(y)\oplus z$ on three tags at $(y,z)$. One word computes arbitrary $g$ once and multiplexes these values and zero with three further products. Two extra tag inputs suffice. The literal equations sum to $1=0$ after identifying the two occurrences of $g$ and simplifying the tag choices. This works for all $g$, even if the value on the first tag has an unknown or costly mean. It also works for $3n$ products on $n$ data bits with the augmented $3N$ budget. Guessing the identity of functions without a checked derivation would not be sound. This example is a simple family of verifiers, with no claim that it realizes the hierarchy.

**Literal selectors using (4).** At each clause guess a binary affine decision tree choosing one of its three literals at each leaf. Compute the probability the selected literal is false by summing its single-output count on each nonempty leaf, weighted by the true seed mass. This upper-bounds the all-false probability pointwise. Summing again gives $U\ge S$. Thus a proof of size $s$ with $J$ selector leaves in total has a deterministic verification cost after guessing of
\[
 O^*\big(J\,2^{643s/762}\big).
\]
All substitutions are affine and preserve the product budget. A sharper per-leaf cap is the minimum in (4) after substitution or simplification, with enumeration also available. In particular $\log J+643s/762\le N-\omega(\log N)$ suffices. The selector needs only to pick some true literal on most seeds, separately at each clause. A different cheap selector at each seed may cost a full truth table. The assumption $s\le3N$ does not give the desired estimate for $J=1$ from (4).

For either support test fix a computable time limit $2^{N-\omega(\log N)}$, including guessing, parsing and checks, with the required polynomial overhead absorbed. On NO no guess passes. If on every sufficiently large YES some guess passes, guessing and checking plus finitely many exceptions would decide the unary language in $o(2^m/m)$ nondeterministic time. Hence on infinitely many YES lengths **no** such witness exists. The canonical lex-first all-seeds proof on increasing padded lengths, zero otherwise and on NO, is a language in $\mathrm E^{\mathrm{NP}}$ by explicit constraint expansion and NP prefix queries in $2^{O(m)}$ time. The NP oracle is confined to that definition. This proves a lower bound against the supported representations. To derive unrestricted MC exclusion one still has to prove coverage on YES under containment, the existential step of [20A §1.1](../seam_20a_asymmetric_pcp_and_nonaffine_3n/SEAM_REPORT.md). A verifier that requires a rejection-free **proposed** word to have a short refutation on every possible instance is a much stronger goal. The one-clause requirement $g(y)=0$ would already demand such certification for arbitrary zero circuits. The algebraic example establishes no separation of deterministic CAPP and proof verification as complexity classes.

### 5.2 · A fixed ratio can have a witness with a linear upper bound

Suppose $H\in\mathrm E^{\mathrm{NP}}$ has $\mathrm{MC}(H_n)>3n$ infinitely often. At each length compute the entire table with an NP oracle in $2^{O(n)}$ time. Let $H_{n,j}$ agree with its first $j$ entries and be zero elsewhere. For each $j=0,\ldots,2^n$ ask NP if this explicit table has a program of cost $\le3n$. Verifying a program by direct evaluation is polynomial in table length. Choose the **first** failure, or output zero if none. Exhaustive scanning fits the clock, without a monotonicity assumption. The resulting language $B$ is in $\mathrm E^{\mathrm{NP}}$. On a failure the preceding table has cost $\le3n$ and adding one point indicator costs at most $n-1$. Thus
\[
 \mathrm{MC}(B_n)\le4n-1\quad(n\ge1),\qquad
 \mathrm{MC}(B_n)>3n\quad\text{whenever }\mathrm{MC}(H_n)>3n.          \tag{10}
\]
The same construction works for a given integer budget of polynomial magnitude. In particular a black-box amplification theorem using **any** witness above the ratio has to work on witnesses with this upper bound.

* Lengthening by dummy bits never raises required MC. Hardwiring the dummies gives the reverse inequality. Shortening the active width while retaining the full function by an affine projection needs enough coordinates for its essential affine dimension, with no compression guaranteed by a lower bound.
* Independent products or XORs of $k$ copies of $B_n$ on $kn$ bits use at most $k(4n-1)+k-1$ ANDs. Even a matching direct-sum lower bound would preserve a constant ratio. Any fixed number of copies on common inputs with linear-cost preprocessing and postprocessing again costs $O(n)$. An increasing number of overlapping copies on nearly the original width and a lower bound against sharing would be a new amplification theorem. Ordinary output restrictions only recover one copy.
* The strengthened [18D §§3–4 selector](../seam_18d_polykey_derandomization/SEAM_REPORT.md) asks for a hard table on $O(\log N)$ inputs, inside a prescribed mapping, with hardness $>N^a$ and an efficient selector. No restriction of (10) by affine substitutions can exceed $4N$ at length $N$. Applying a linear lower bound at the short width instead yields only $\Omega(\log N)$ as the guaranteed scale. Reading the long truth table or making NP calls on it is exponential in $N$. Substituting (10) for that selector does not give its hypotheses.
* On a circuit of size $s$ pad to $N'\ge s/3$ to invoke a $3N'$ procedure. If its guarantee is $2^{N'-g(N')}$, a guarantee below $2^{N-\omega(\log N)}$ requires $g(N')\ge N'-N+\omega(\log N)$ even for **one** call. At $s=N^{1+\epsilon}$ this asks for nearly all of $N'$ in savings. A fixed fractional improvement also fails this test. A restriction can reduce width by one while retaining the full listed product budget. For the straightforward reduction to $2^t$ calls on $N-t$ bits the new circuits must fit the smaller cap too. No such shrinkage follows from (10).
* Padding an exponential-time oracle table computation to polynomial length in its running time replaces the length by $2^{\Theta(n)}$, and its NP oracle is still present. Even an NP circuit of linear size in that padded width would be exponentially large on restriction to the old inputs. The inclusion $\mathrm{SIZE}(s)\subseteq\mathrm{MC}(s)$ for charged binary gates follows by expressing a two-bit truth table as an affine part plus at most one product. It does not move a witness from $\mathrm E^{\mathrm{NP}}$ into NP. No $\mathrm{NP}$ exclusion or P versus NP implication is obtained by these transformations.

Logical independence remains unproved. A fixed hierarchy word with a solver satisfying the full paired contract for **each** fixed $c$ would escape every $O(N)$ MC bound. One uses the same canonical word, and an alleged eventual linear upper bound fixes the one constant needed for the contradiction. A different witness at every ratio needs its quantifiers checked. Even the common-word conclusion does not by itself specify a power $N^{1+\epsilon}$. For that, coverage at a corresponding growing budget or an additional speedup or amplification argument would suffice.

## 6 · Reproduction and limits

Run [probe_seam21a.py](probe_seam21a.py) from this directory on Linux.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -W error -B probe_seam21a.py)
~~~

The standard-library probe checks the resource settings and assertions. Seed 210428. The final run exited zero without warnings, using 17.792 user CPU seconds and 21,364 KiB peak RSS. The run tests identities and small cases. The probability bounds, time hierarchies and asymptotic savings come from the proofs and the named external inputs.

* **Dual expansion.** All 144 random single-output counts and 48 additional translated-pair counts matched direct evaluation. All 144 translated programs with shared input-only prefixes were checked pointwise. The walk visited 17,177 splits of local rank two and 36,292 of rank three. There were 2,933 weighted terminals. The separate six-port tests on one through fourteen forms used 5,960 Gaussian calls. The rational potential inequalities were tested by integer powers.
* The table gives totals over 24 single circuits per row. The pinning column gives the **upper cap** $24\cdot2^{\min(s,n)}$. Dual terminal counts exclude the internal character expansions so elapsed work can be larger. For stress the probe forces the dual walk even when (4) chooses raw enumeration.

| $n$ | $s$ | Pinning cap | Dual terminals | Raw enumeration preferred |
|---:|---:|---:|---:|---:|
| 5 | 3 | 192 | 11 | 0 |
| 6 | 6 | 1,536 | 53 | 2 |
| 7 | 8 | 3,072 | 94 | 0 |
| 7 | 10 | 3,072 | 822 | 24 |
| 6 | 12 | 1,536 | 4,231 | 24 |
| 5 | 15 | 768 | 33,505 | 24 |

* **Degree and leaves.** Sequential and parallel conjunctions and the carry schedules were checked on every assignment through eleven bits. Dynamic programming over all 26,387 nonempty six-bit affine flats minimized explicit parity-tree leaves under degree caps $1,2,3$. The small example of (8) needed $9,7,5$, the conjunction $6,5,4$, and a fixed table $10,6,3$. A toy four-batch program was tested on all 10,668 five-flats of seven bits. One final output restriction had degree two, 125 had degree three, 5,166 had degree four and 5,376 had degree five. These small constants do **not** yield the asymptotic all-flats property.
* **Rank growth and bias.** 420 extension-rank checks, 2,048 triple-bias checks and all 256 trilinear tensors on three copies of two bits, of which 190 had bias $>1/2$. There were 200 tests of disjoint versus repeated pair supports in the 24-factor argument. The probe also checks batch and budget inequalities at 3,266 scale indices for $\log n=1024,2048,4096$ using integer arithmetic, without generating programs at such lengths.
* **Probabilistic obstruction.** The $\mathbb F_4$ spanning test used dimensions $1,3,5,7$. At seven bits the degree-$0,1,2$ sampled predictors had minimum observed errors $85,81,84$ against universal bounds $64,29,8$ in 128 entries. All 6,561 affine numerator/denominator pairs over $\mathbb F_3$ on three bits had at least two errors or poles on the parity phase. The complementary-mask trit identity was checked 89,280 times.
* **Quadratic adaptivity.** Truth mask 0xa312fdc98f229933b0a1c00358ce9641 on seven bits uses two initial quadratic bits and a branch-specific quadratic. Every nonzero shift on every affine six-flat passed the nonaffinity test, 32,258 checks. Character expansion matched the single sum and all 128 translated sums. This tests the representation, with no claim about its minimum MC.
* **Verification and scaling.** 4,096 tagged assignments, 576 literal selector checks, and all 128 tables outside the one-product class on three bits for the first-failure argument.

The most consequential remaining gap for (4) is how to count a translated **pair** without paying for two sets of dual gate tuples. For Claim A the remaining gap is a probabilistic-degree bound with adaptive choices of directions. For §5 the missing statement is the short-certificate consequence of the whole containment hypothesis. None of these gaps can be closed by applying the finite tests to larger constants.
