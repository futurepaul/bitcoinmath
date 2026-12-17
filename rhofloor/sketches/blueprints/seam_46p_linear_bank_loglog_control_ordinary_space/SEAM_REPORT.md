# Seam 46P · Linear banks for binary formulas and limits on compressed matching vectors

Stage 1. Base `eb09d003f27f4c4ce7af54f71755b7420e56284f`. [Exact probe](probe_seam46p.py). Arguments for review, without a priority claim.

## Results

All logs are binary. Put $B_N=\sqrt{N\log N}$, $u=\log\log s$, $v=\log\log\log s$ for sufficiently large parameters. A bank is **ordinary work space**, charged in full even if it is restored. The algorithms below have **zero catalytic tape**.

* **Binary circuits.** For a group of $j$ binary levels, the storage per output drops from the $O(j4^j)$ of Seam 45P to **$O(2^j)$**. This includes all argument banks and all suspended intermediate tables. The number of control bits per descent, apart from routing, is $O(\log^2(j+2))$. Alternatively, for every fixed $\delta>0$, we get **$O_\delta(j2^{(1+\delta)j})$** bits per output at **$O_\delta(\log(j+2))$** control bits. Theorem 1 interpolates. It uses the circuit structure, so the first bound is linear in the number of slots of the complete formula. It does not give a linear translator for arbitrary functions of that many bits.
* **Composite moduli.** For $h<p$ children and canonical binary CRT scores modulo $2p$, $p$ an odd prime, the exact minimum for joint translated readouts is **$2^h(h+1)$** terms, allowing linear mixing. This includes 4 and 12 over modulus 6. The one-scalar sum shortcut fails there. For scores depending only on symbol Hamming distance, Theorem 3 proves a **$\Omega(b\log b)$** bit obstruction even for arbitrary growing moduli and packing that need only answer zero tests after arbitrary additions. For a fixed product of $t\ge2$ primes, optimizing the full alphabet grid gives a sharp **$\exp(\Theta_m(b^{1/t}(\log b)^{1-1/t}))$** bit bound within this model, independent of decoder sparsity.
* **Shared masks.** Theorem 4 bounds sums of arbitrary readouts of the same shifted mask, with no order or triangularity. For the full $b$-fold product, if each pair of shifts differs on at most $E$ interacting input pairs, then $k=\Omega(b^2/(b+E))$ readouts are necessary. This permits common dense nonlinear terms, arbitrary linear changes on the bank, and unbounded degrees. In particular it rules out near-linear sparse dictionaries with subpolynomially many such readouts.
* **Uniformity.** Theorem 5 gives one advice-robust linear-space language with exponentially small absolute prediction advantage against all listed rows, including size $\lfloor n^2/2^{j+a}\rfloor$ at depth $\lfloor nj/J\rfloor$, where $1\le a\le j$ and $J=\lceil\log(j+2)\rceil(1+\lceil\log\lceil j/a\rceil\rceil)$. A further row in §5 permits all polynomial gate caps with an explicit depth adjustment. The same language covers nested pieces, unbounded gates and time clocks. There is also a row for arbitrary polynomial-size circuits given a suitable order with at most $n$ live gate values.

**Boundary.** The new bank bound beats the $4^j$ dependence. At fixed $a/j$ it retains the asymptotic depth window $D=o(B_s u/v)$ of 45P. It does **not** remove $v$ in that window. The worst-case charge of this family cannot do so. Neither unrestricted $o(B_s)$ nor unrestricted multitape $o(B_T)$ follows. The unchanged worst-case ceilings and the reasons for them are quantified below.

### Sources and scope

The prior anchor is Seam 45P, *Single-exponential storage for grouped Boolean levels*, §§1, 3–6. Its grouping, degree lemma and selection argument are reproved where used. The one-sided step is adapted from [Ragavan v2, §7.3, Lemmas 7.12–7.16 and Theorem 7.17](https://hexagonmath.org/pdf/2612.01006v2#page=73). [Ben-Or and Cleve, 1992](https://doi.org/10.1137/0221006) give three-register algebraic formula evaluation. [Williams, Dec 13, 2026, §§2–5](https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf) gives a catalytic matrix construction with an explicit author caution. We use neither matrix-word length nor catalytic storage as a free resource. Our improvement comes from allocating different quadratic tables at different heights of the actual formula.

The comparison results are [Cook–Mertz on tree evaluation](https://iuuk.mff.cuni.cz/~iwmertz/papers/cm25.tree_evaluation_is_in_space_lognloglogn.pdf), [Williams 2025, Theorem 1.1](https://arxiv.org/pdf/2502.17779#page=2), [Shalunov 2026, Theorem 2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.3/LIPIcs.CCC.2026.3.html) and [Sibgatullin–Williams, TR26-223, application 2](https://eccc.weizmann.ac.il/report/2026/223/). The last gives $O(B_s)$ for unrestricted-depth unbounded AND, OR, XOR and NOT. The simulations used here are proved in §§1 and 5. The distinction between free and total space matters in [Henzinger–Pyne–Ragavan v3, Corollaries 4.7–4.10 and §5](https://arxiv.org/pdf/2602.14320v3#page=28), abbreviated HPR.

Use a deterministic fixed-alphabet multitape machine, read-only indexed input accessed by scans, and count every work bit, including addresses. Circuits have polynomial description length in the cap, sources of depth zero, each gate adding one to maximum parent depth, one designated output and arbitrary fan-out. Indexed access costs $P$ scratch, additive in the bounds. Descriptions can instead be generated on demand. Small or empty instances use direct evaluation. Arithmetic conventions involving iterated logs or asymptotic cutoffs apply only in their indicated ranges.

## 1. Unequal slices of an unfolded formula

**Theorem 1.** Fix integers $1\le a\le j$ with $j=O(\log(s+2))$, $r=2^j$, $1\le M\le s$, $R=\lceil D/j\rceil$. Starting at height $z=0$ above the leaves, take a slice of height $d=a$ and subsequently take $d=\min(j-z,\max(1,\lfloor z/2\rfloor))$ until $z=j$, updating $z\gets z+d$ each time. In sums below $z$ denotes the height **before** a slice. Write $q=2^d$, $N_q=1+q+\binom q2$, and $L_q$ for the number of steps from $q$ to zero by $t\mapsto t-\max(1,\lfloor t/8\rfloor)$. Put
\[
 \begin{split}
 C&=2+\sum_{(z,d)}2^{j-z-d}(2q+L_q N_q),\\
 K&=2\prod_{(z,d)}(8L_q),\qquad
 J=\lceil\log(j+2)\rceil(1+\lceil\log\lceil j/a\rceil\rceil).
 \end{split}
\]
Every binary Boolean circuit with at most $s$ gates and depth $D$ can be evaluated in
\[
 O\left(P+\operatorname{polylog}(s+2)+MC+
 R\left[\log K+\log\left(2+\frac{s}{MR}\right)\right]\right) .             \tag{1}
\]
Omit the last term when $R=0$. Uniformly,
\[
 C=\Theta((a+1)2^{j+a}),\qquad \log K=\Theta(J).                              \tag{2}
\]
A bound on depth may include empty groups. Even $D<j$ is allowed by padding.

### 1.1. A quadratic slice from first principles

For $x\in\mathbb F_2^q$ let $\mu(x)$ list $1$, the singles and the distinct unordered pairs of bits multiplied together. The square-free polynomial of $g$ has coefficients $c_S=\sum_{U\subseteq S}g(1_U)$ since summing over $S\subseteq V$ counts all $U\ne V$ evenly. In particular the representation is unique.

For every $g$ of degree at most $t$, $1\le t\le q$, there is a readout $H_g$ with
\[
             \deg_x\big(g(x)+H_g(Y+\mu(x))\big)
                    \le t-\max(1,\lfloor t/8\rfloor)                    \tag{3}
\]
for **every** table $Y$. By linearity it suffices to handle the full product of $t$ variables $\lambda$. For a shorter monomial, place its variables in the first slots, fill the rest with ones and use the corresponding table entries, including the constant. The masks can repeat since the identity holds for all tables. For $t<8$, multiply the masked singles. Only the all-true choice has degree $t$ before substitution.

For $t\ge8$ let $h=\lfloor t/8\rfloor$. For each centre $A$ containing slot 1 of size at most $h$, let $O=[t]\setminus A$, $m=|O|\ge7h$. We need a family of $m$ by $|A|$ binary matrices $B(v)$ affine in $v\in\mathbb F_2^h$, all rows odd, all rows at zero equal to $e_1^\top$, and
\[
                    |B(v)y|\ge h\quad(v\ne0,\ y\ne0).
\]
For the singleton use the single column of ones. Otherwise interpret $v$ and $y'=(y_i+y_1)_{i\in A\setminus\{1\}}$ in increasing order as binary coefficient lists of polynomials in $Z$, lowest degree first. Number the rows from zero. With seed $\sigma$ of $m+2h$ bits take
\[
 (B(v)y)_i=y_1+\sum_{l=0}^{2h-2}\sigma_{i+l}[Z^l](v(Z)y'(Z)).
\]
The constant word of ones maps to ones. For $v\ne0$ and nonconstant $y$, the nonzero product polynomial makes the $m$ seed forms independent by their strictly increasing last nonzero positions. A random seed gives a uniform output word. Its probability of weight below $h$ is at most $4^{h-1}(5/8)^m$, by weighting the binomial sum with $4^{-i}$ at weight $i$. Fewer than or equal to $4^h$ pairs are tested and $16(5/8)^7<1$. Exhaustive seed search with counters and unit-column evaluation uses $O(t)$ bits. This is the linear-scratch variant from 45P.

On a table $T$ define
\[
 H_A(T)=\sum_{v\ne0}\prod_{i\in O}
                   \left(\sum_{p\in A}B(v)_{ip}T_{\{i,p\}}\right).
\]
After shifting, expand by the rows $U\subseteq O$ using mask terms. At $|U|\ge h$ the product misses every variable in $U$. Otherwise the true factors equal $\lambda_{[t]\setminus U}$, using subscript sets for products. Indeed they require every outside variable used to be one and $B(v)(\lambda_A+\mathbf 1)$ supported on $U$, forcing $\lambda_A=\mathbf1$. The converse uses odd rows. The remaining mask factors have degree below $h$ in $v$, so their sum over the complete cube is zero by a missing variable in every monomial. Summing over nonzero $v$ leaves the value at zero, $\prod_{i\in U}Y_{\{i,1\}}$.

Sum $H_{\{1\}\cup V}$ over all $V\subseteq W\subseteq[t]\setminus\{1\}$ with $|W|<h$. For any small $U$ avoiding 1, fixed $W$ allows $2^{|W\setminus U|}$ choices of $V$ disjoint from $U$. The survivors $W\subseteq U$ give $2^{|U|}$ copies, so only $U=\varnothing$ remains at high degree. This proves (3).

**Translation contract.** For a list of rows of $q$ pins, assume a service XORing the entire true pin vector into either of two argument banks $V,W$, restoring all other storage. For each row allocate one dirty table per degree step. For table $e$, traverse the four corners obtained by toggling $V,W,V,W$ in that order. At each corner before the toggle add $V_iW_l$ to each pair entry $i<l$ in its row. Add singles from $V$ at the first two corners and one constant at the first. The mixed difference is $x_i x_l$, the single difference is $x_i$, and both banks return to their initial values. This realizes $\mu(x)$ without knowing the masks.

Starting with $g_0=g$, set $g_e(x)=g_{e-1}(x)+H_{g_{e-1}}(Y_e+\mu(x))$, using the **original** table $Y_e$. Shift table $e$, add its indicated readout to the output, and undo the shift. Earlier tables are already restored. At the end add the constant $g_{L_q}(0)$. The sum telescopes to $g(x)$. All rows are handled together, with exactly $8L_q$ pin translations, from arbitrary initial bank contents. The target must be distinct from this slice's banks. The readouts never use its value.

No coefficient is retained through a pin translation. Recompute a coefficient of $g_e$ by enumerating the subsets of its support, and at each trial point enumerate the monomials of $g_{e-1}$ up to the previous cap. Fetch one coefficient recursively, then evaluate its monomial and its padded contribution in (3). The coefficient routine at level zero evaluates the original slice formula by a local traversal. Each suspended degree step takes $O(q+\log(q+2))$ bits for subsets, loop indices and parities, with the matrix search done after a return. From $t\ge16$ the next degree is at most $15t/16$, and from $t\ge2$ it stays at least $t/2$, so $L_q=\Theta(1+d)$. Local scratch is $O(q(1+d))$ plus formula access, reused between row visits. There is no table of $2^q$ values. Even for a single output this local scratch is absorbed by $O(C)$ because its slice has at least one row, with $L_q N_q=\Omega(q(1+d))$ bits. Only this order estimate is used, with a separate transient buffer so no active row is overwritten. High local time is allowed.

### 1.2. Composition and routing

Compute longest-path ranks by testing exact path lengths up to $s$ from sources. Split a length into two nearly equal parts and enumerate middle gates recursively, using equality and the wire predicate at lengths zero and one. Use dummy source inputs for constant gates. This uses $O(\log^2(s+2))$ bits plus access. Group consecutive $j$ ranks, order each group by index and batch into at most $M$ real sites per batch, padding by zero outputs to $M$. Each site unfolds down to primary or strictly earlier pins in a tree of height at most $j$. Fill to height $j$ by projections and unused leaves, including zero trees for padding. Positions are obtained by following at most $j$ choices from the site. Repeated pins are legal. Every real gate is a site, including those used internally by other expansions.

For each slice the number of simultaneous rows is $M2^{j-z-d}$. Its target is the next higher slice's selected argument bank, or a raw output bank at the very top. Its pin service runs the entire next lower slice into that target. All slice arrays are disjoint. The lowest service adds primary contributions directly and treats each contributing earlier batch in canonical order. Let $F$ be the binary wiring map from its $M$ outputs to the requested pin positions and $X$ its true vector. With $U$ the other of two raw banks, add $F(U)$, recursively toggle $U$ by $X$, add $F(U)$ again and repeat that toggle. The sum is $F(X)$. This takes two calls per contributing batch per bottom service. A batch with only known pins may instead add its answer directly. Zero trees give zero net increments even if their temporary masks are nonzero.

Induct first on group, then from bottom to top within the current batch. The earlier batch contract holds for every initial state and preserves everything except its requested raw target, including a partially changed argument, a shifted table or an ancestor's raw target. Hence it can reuse **all** slice banks, even those of the calling slice. Within one batch the lower slice acts only on its own arrays and the named upper argument, by §1.1. Thus the full batch XORs its output and restores everything else. Start the requested raw bank at zero and read the output bit. Only one global set of banks is allocated.

A suspended path uses unary gaps of strictly decreasing group numbers from a virtual $R+1$, costing $O(R)$ bits total. For a group of size $s_i$ record the batch in $\lceil\log\lceil s_i/M\rceil\rceil$ bits. The mixed-radix list of slice steps, first or second walk and corner, plus one of the two raw toggles, takes $\lceil\log K\rceil$ bits. Argument roles follow from the corners, raw roles alternate. Constant extra flags suffice. At return use the completed child's identifier to find the next contributing batch, before erasing it. Scanning from the root reconstructs descriptors, group lengths and all counters. No row, coefficient, pin position or physical tape address is saved per descent. A single current list and transient indices cost polylogarithmic space in the stated range. Summing $\log(2+s_i/M)$ by concavity proves (1).

The first slice contributes $\Theta((a+1)2^{j+a})$. Dividing all later costs by $2^j$ gives at most a constant times $\sum_{z\ge1}(1+z)2^{-z/2}$, with $z=1$ absorbed separately. The series is finite by the geometric series and its derivative. Except for a final short slice and $z=1$, each new height is at least $4z/3$. This bounds the number of slices by $O(1+\log(j/a))$ and proves the upper bound in (2).

**Optimality within these compositions.** In fact every partition of $j$ into positive slices with the displayed $C,K$ and $C\le C_1(a+1)2^{j+a}$ for a fixed $C_1$ has $\log K=\Omega_{C_1}(J)$. Each slice alone costs at least $c_1 2^{j-z+d}$ for an absolute $c_1>0$, hence $d\le z+c_2 a$ for some fixed $c_2\ge4$. Use the potential $\log^2(z+c_2a)$. Putting $x=z+c_2a\ge\max(4,d)$, the increase across a slice is
\[
  \log(1+d/x)(\log(x+d)+\log x)=O(d\log x/x)=O(\log(d+1)).
\]
The last inequality uses that $\log x/x$ decreases for $x\ge4$. This is bounded by a constant times the log of the slice's call factor. The total increase is $\log(1+j/(c_2a))\log((j+c_2a)c_2a)=\Omega_{C_1}(J)$, by concavity of log and $j/a\ge1$. This proves (2) and shows why reordering slice heights alone cannot buy linear banks with $O(\log j)$ control under the product schedule.

### 1.3. What improves

Taking $M=\lceil\sqrt{s/C}\rceil$ when $C\le s$ and using $\log(2+x)\le1+x$ gives, apart from access and polylogs,
\[
 O\left(\sqrt{s(a+1)2^{j+a}}+(1+D/j)J\right).                 \tag{4}
\]
At $a=1$ we have linear bank storage and $O(\log^2(j+2))$ phase bits. Taking $a=\lceil\delta j\rceil$ for $0<\delta\le1$ gives the other claimed tradeoff, which also suffices for larger $\delta$. For example at $j=\lfloor3u/4\rfloor$, $a=\lceil j/4\rceil$, (4) is
$O(\sqrt{s}(\log s)^{15/32}\sqrt{u}+(1+D/u)v)$ plus access and polylogs. At this **same** $j$ the old $j4^j$ bank factor exceeds $\log s$. When $j$ can vary, both methods give little-oh throughout $D=o(B_s u/v)$. A fixed height parameter comparison is different from optimizing over all heights.

For the charge in (1) this last boundary persists. Set $D_*=\lceil B_s u/v\rceil$. If $j\le2u$, $\log K=\Omega(\log(j+2))$ since $\prod(1+d)\ge1+j$ and $L_q\ge d$. Monotonicity of $\log(j+2)/j$ gives $\Omega(B_s)$ control. If $j>2u$ and $MC<B_s$, then $C\ge2^j$, $j=O(\log s)$, $R\le2D_*/j$ and
\[
 \frac{s}{MR}\ge \frac{s2^j j}{2B_sD_*}
             =\Omega(2^{j-u}jv/u)=\Omega(2^{j/2}).
\]
The address charge alone is $\Omega(D_*)$. Larger $R$ cannot decrease the charge by monotonicity of $R\log(2+c/R)$. This lower bound applies to the numerical charge, with no claim of a circuit space lower bound.

There is also a structural restriction on improving storage. Suppose the only input-dependent information in a fixed schedule for $M$ disjoint full products of $r$ independent pins is $k$ predetermined linear sketches of at most $MC'$ bits each, with arbitrary processing. A common nonzero kernel vector would preserve every answer, but setting its affected lane to all ones changes that product under the shift. Hence $k C'\ge r$ by injectivity. In particular $C'=2^{o(j)}$ and $k=2^{o(j)}$ cannot coexist there. For a single fixed pin sketch $C'\ge r$. This argument concerns independent inputs and a fixed list of sketches. Input sharing and adaptive sketches require separate analysis.

## 2. A sharp composite decoder with separate offsets

The Grolmusz set-system construction and [Efremenko's STOC 2009 decoding approach](https://www.cs.cmu.edu/~odonnell/hits09/efremenko-subexponential-ldcs.pdf) motivate these questions. We use the offset condition of [HPR, Definition 2.8, Lemma 3.19 and Theorem 4.4](https://arxiv.org/pdf/2602.14320v3#page=21). That condition normalizes only at offset zero. Treating the decoding polynomial of a locally decodable code as an ordinary-space recursive algorithm would omit the register representation, the offset recovery and the restoration. Related [Dvir–Gopi–Gu–Wigderson work on local correction](https://www.math.ias.edu/~avi/PUBLICATIONS/DvirGoGuWi2020.pdf) is not needed as a matching-vector dimension hypothesis.

Let $m=2p$, $p$ an odd prime. The canonical score set consists of the residues with both CRT components in $\{0,1\}$. Inner product zero means equal labels. With two children the sum of two pure binary scores $p+p=0$ makes one scalar sum unusable on this full set. Over 6, even just forbidding the score 3 forces every off-diagonal entry to be nonzero modulo 3. In dimension $d$ the polynomials $1-\langle X,v_y\rangle^2$ over $\mathbb F_3$ then evaluate to the identity on the $u_x$, giving $2^b\le\binom{d+2}2$ by counting monomials. This is why the distinct **odd** prime assumption in HPR Corollary 4.10 matters.

**Theorem 2.** Let $1\le h<p$. Write $s$ for a tuple of $h$ canonical scores and $z\in(\mathbb Z_m)^h$ for arbitrary offsets. Suppose
\[
 \sum_{i=1}^k f_i(z+A_i s)=0\quad(s\ne0,\ \text{all }z),
 \qquad \sum_i f_i(0)=1\quad\text{in }\mathbb Z_m .                      \tag{5}
\]
Here $A_i$ are arbitrary $h$ by $h$ ring matrices and the readouts are arbitrary joint functions into the ring. Then $k\ge2^h(h+1)$, attained even with diagonal $A_i$. The lower bound also works if the normalization is only nonzero modulo $p$.

**Proof of necessity.** Reduce the output modulo $p$. Write $z=(y,w)$ by CRT and $s=(u,t)$, with $u\in\mathbb F_2^h$, $t\in\{0,1\}^h\subseteq\mathbb F_p^h$. The two components of $A_i$ are $B_i,C_i$. For each binary frequency $\xi$, take the coefficient $2^{-h}\sum_y(-1)^{\xi\cdot y}f_i(y,w)$, denoted $g_i(w)$ for that frequency. Orthogonality follows by pairing along a differing bit, giving inversion. Some frequency has $H(w)=\sum_i g_i(w)$ nonzero at $w=0$ by normalization. Fix it. Equation (5) gives
\[
 \sum_i(-1)^{(B_i^\top\xi)\cdot u}g_i(w+C_i t)
                    =1[u=0]1[t=0]H(w).
\]
Taking binary coefficients now in $u$, for **every** $\eta$ the terms with $B_i^\top\xi=\eta$ sum to $2^{-h}1[t=0]H(w)$. If this class has at most $h$ terms, assign distinct axes $l_i$ of $t$ to them. Substitute $w=-\sum_i C_i e_{l_i}t_{l_i}$ and take the alternating sum over the binary $t$ cube. Each term misses its assigned axis, whereas the right side gives $2^{-h}H(0)\ne0$. Thus each class has at least $h+1$ members. The same argument permits more offset coordinates on either CRT component, provided the displayed score shifts remain linear.

**Construction.** For each binary coordinate use the two integer readouts $-1[y=1]$ at multiplier zero and $1[y=0]$ at multiplier one. Their translated sum is zero when the binary score is one and is $(-1)^y$ at zero. Multiply over coordinates. For the odd component sum its offsets to $w_*$ and its scores to $a\in\{0,\ldots,h\}$. With $T$ the cyclic operator $f(w)\mapsto f(w+1)$ on $\mathbb F_p$, form
\[
               \prod_{l=1}^h (X-T^l)=\sum_{c=0}^h X^c P_c(T).
\]
Use $P_c(T)f$ at multiplier $c$. At $X=T^a$ the sum vanishes for $1\le a\le h$. At $a=0$ choose $f$ so that $(\prod_l(1-T^l)f)(0)=1$ modulo $2p$. To see existence, work modulo 2 and $p$ separately in the cyclic polynomial ring. Modulo $p$, $T^p-1=(T-1)^p$ and the product has multiplicity exactly $h<p$ at 1. Modulo 2, any irreducible factor of $1+T+\cdots+T^{p-1}$ gives a nonidentity element of order $p$ in the quotient field, so no $1-T^l$ vanishes there. Thus the reduced cyclic product is nonzero in each characteristic. A delta function and scaling select a nonzero coefficient at zero in each, and CRT combines the two choices. These operations use only polynomial division, the Euclidean algorithm and the fact that a nonconstant polynomial admits an irreducible factor by repeated factorization.

For $h=1$ use $-1[w=-1],1[w=0]$. For $h=2$ the following integer choice is HPR Lemma 3.19's odd-prime factor, indexed by $c=0,1,2$,
\[
                 -1[w=-2],\quad 1[w=0]+1[w=-1],\quad -1[w=1].
\]
At shifts $a=1,2$ the positive indicator arguments cancel the negatives in pairs. At zero offset and score the sum is one. Pair each binary multiplier vector with each common odd multiplier by CRT and multiply the two readouts. Distributivity proves (5) with the exact term count. In particular the bivariate 12-term statement uses the full score promise. It is not a lower bound for a family missing possible scores or for arbitrary nonlinear shifts.

**Ordinary-space implementation.** Suppose $u_x,v_y\in\mathbb Z_m^d$ give these scores. For fixed $h,p$, keep $h+1$ interchangeable registers of $d$ residues. A call adds a specified multiple of $u_x$ or $v_x$ for its true label $x$ to the requested register. Given child registers $\tau_i$ and destination $D$, recover $g_i=\langle\tau_i,v_{x_i}\rangle$ by recording $\langle\tau_i,D\rangle$, calling child $i$ on $D$ with its dual vector, subtracting the old dot product from the new one, and undoing that call by negating the multiplier. This restores $D$. For each diagonal decoder term translate $\tau_i$ by the appropriate multiple of $u_{x_i}$, loop over all candidate tuples $y$, evaluate the term on the vector of current dot products with $v_{y_i}$ minus $g_i$, and add its value times the requested output vector and multiplier for the local function on $y$. Undo all child translations. For a fixed $y$, the initial offset is independent of the term and vanishes at the true tuple. Equation (5) selects exactly that tuple. Leaves add directly. Induction proves the arbitrary-state contract, even during offset recovery. The root label can be identified by scanning candidates for its unique zero score.

There are $2h(1+k)$ child calls, with constant flags for roles, signs, multipliers, offsets, term and child at fixed parameters. For a tree of height $H$, path-replay access and local evaluation space $P'$, this costs $O_{h,p}(d+b+H+P')$ ordinary bits including candidate counters. For varying parameters the direct schedule retains $O(h\log m+\log(k+1)+\log(h+1))$ bits per frame using canonical register choices and the incoming destination, with direct register cost $(h+1)d\lceil\log m\rceil$ and enumeration scratch $O(hb+\log(d+1)+h\log m)$ plus access. None of this makes a large $d$ free.

## 3. A dimension and packing obstruction independent of sparsity

Consider labels on the full grid $[Q]^w$ with $Q\ge4$, and charge $b=w\log Q$ bits of label information. A score matrix over any integer modulus $m>1$ is **radial** here if its entries are $f(D(x,y))$, where $D$ is symbol Hamming distance, $f(0)=0$ and $f(i)\ne0$ for $1\le i\le w$. We also allow a tuple of such distance functions with joint zero test, dropping the separate nonzero condition. This permits several simultaneous distance scores. A packed register must support all additions of encoded labels, arbitrary repetitions, and zero tests for the resulting joint scores against every candidate. It suffices that it do so from a common start, even with an arbitrary encoding of the state. This is a condition on the operations supported by the packed representation. A fixed tree may visit a smaller set of states.

**Theorem 3.** For each prime power $p^e\Vert m$, expand each component modulo $p^e$ in the Newton basis $\binom Di$ for $0\le i\le w$. Discard zero projections. Let $r_p$ be the largest nonzero index across the components of this projection. Let $L_p$ be the largest additive order of a coefficient at this index and $A_p$ the largest additive order at **any** index of this projection. Define $P_p=A_p\,p^{\lfloor\log_p r_p\rfloor}$. Then
\[
 \prod_p P_p>w,\qquad
 \text{register bits}\ \ge\sum_p(\log L_p)\binom{w}{r_p}(Q-2)^{r_p}.         \tag{6}
\]
In particular the latter cost is $\Omega(b\log b)$ uniformly in $m$, and it is $\Omega(b^2)$ if any $r_p\ge2$. For fixed $m$ with $t\ge1$ distinct prime factors the optimal order, minimizing over alphabet grids supporting at least $b$ bits with $O(b)$ bits including rounding, is
\[
                 \exp\left(\Theta_m\left(b^{1/t}(\log b)^{1-1/t}\right)\right). \tag{7}
\]
The upper bound uses canonical scores (0 or 1 in every prime-power component). The lower bound requires the grid or a restriction containing such a grid.

**Proof.** The Newton basis is triangular with diagonal one, also over a ring. Orders in each projection are powers of $p$ so all divide $A_p$. We have $P_p>r_p$. For $1\le i\le r_p$, the identity $i\binom{P_p}i=P_p\binom{P_p-1}{i-1}$ shows that $\binom{P_p}i$ is divisible by $A_p$, since $i$ contains at most $\lfloor\log_p r_p\rfloor$ powers of $p$. Taking coefficients in $(1+X)^{D+P_p}=(1+X)^D(1+X)^{P_p}$ shows that $P_p$ is a period after multiplying the basis functions by their coefficients. If the product in (6) were at most $w$, that distance would collide with zero in every component.

For a component attaining $r=r_p$ with coefficient of order $L_p$, the matrix of $\binom Di$ is the sum over $i$-subsets of positions of tensor products with $J_Q-I_Q$ at those positions and $J_Q$ elsewhere, where $J_Q$ is all ones. This counts subsets of differing symbols. Test the rows and columns on tensors indexed by $r$-subsets $A$ and a choice $l\in[Q-2]$ independently at their positions. Use row contrasts $e_l-e_{Q-1}$ and column contrasts $e_l-e_Q$ on the chosen positions, and $e_Q$ elsewhere. Each $J_Q$ kills either contrast. Thus a contributing subset must contain both chosen sets, which forces all three sets equal and $i=r$. The pairing through $J_Q-I_Q$ on a contrast position is $-\delta_{ll'}$ in every characteristic. The contracted matrix is thus the top coefficient times $(-1)^r$ times an identity of size $B_p=\binom wr(Q-2)^r$. Its generated row group has exactly $L_p^{B_p}$ elements, including when the coefficient is a zero divisor. Taking linear combinations of rows and applying a column map cannot increase the size of the generated row group.

Arbitrary sums of rows of the joint score matrix form a group whose size is the product of the prime-power row-group sizes. CRT can choose the coefficient of each row independently in each projection (multiply by the complementary modulus and its inverse in the desired projection to isolate it). Two different sums cannot reach the same state. Append the same list of additions realizing the negative of the first sum, using $m-1$ copies for each inverse. The first is then zero everywhere and the second fails a joint zero test at some candidate. Thus even exact zero tests force (6). In a conventional dot-product representation the projected $d$-coordinate register has at most $p^{ed}$ states, so $d\ge B_p\log L_p/(e\log p)$, with $d\ge B_p$ for squarefree $m$. The same argument works for a fixed invertible scaling of all updates.

For details of the estimates put $q=Q-2\ge Q/2$. For $1\le r\le w$, $\binom wr q^r\ge wq$, since $\binom wr\ge w/r$ and $2^{r-1}\ge r$. For $r\ge2$ the same quantity is $\Omega(w^2 q^2)$ by $\binom wr\ge w(w-1)/(r(r-1))$ and boundedness of $r(r-1)/2^{r-2}$. If any $r_p\ge2$ this suffices. Otherwise every active projection has $r_p=1$ and $P_p=A_p=L_p$, so $\prod L_p>w$ and (6) is $\Omega(wq\log(w+1))$. This dominates $b\log b$ because $\log b=\log w+\log\log Q$ and $(\log Q)(1+\log\log Q)=O(q)$. The estimate is sharp in order with growing modulus on grids, for example take $Q=4$, $m=2^e$, $w=m-1$, and score $D$ using the sum of single-symbol mismatch matrices. Each mismatch factors through four coordinates, so $O(w\log m)$ bits suffice. Sharpness here concerns storage, with no phase guarantee for that example.

For fixed $m$, $P_p\le p^e r_p$ gives some $r\ge (w/m)^{1/t}$. For $t=1$ this already gives log rank $\Omega_m(w\log Q)$ from $q^r$ (here and below “log rank” refers to $\log B_p$, the log of the contracted identity size). Now suppose $t\ge2$. For $r\le\sqrt w$, $\binom wr\ge(w/r)^r$ by its product formula, giving log rank $\Omega_m(w^{1/t}\log w)$. For $r>\sqrt w$ and $r\le w^{3/4}$ the same calculation gives at least as much. For $r>w^{3/4}$ use $q^r\ge2^r$ and $t\ge2$. In all cases the log rank is also $\Omega_m(w^{1/t}\log Q)$, including bounded $w$. Since $\log(wQ)\ge\log b$ and $\log(wQ)\ge\log Q$, their weighted geometric mean gives the exponent in (7).

Conversely take $l=\lceil\log(b+2)\rceil$, $Q=2^l$, $w=\lceil b/l\rceil$, encoding in consecutive digits. For each prime take the first power $P=p^\nu>w^{1/t}$ and use the score $1[D\not\equiv0\bmod P]$ modulo $p$. The product of the powers exceeds $w$. To see the degree bound, the score has a Newton expansion through $P-1$ on $0,\ldots,P-1$, extended by periodicity as above. More explicitly the zero-residue indicator equals $(-1)^{P-1}\binom{D-1}{P-1}$ in the field, interpreting at $D=0$ via the coefficient in $(1+X)^{-1}$. This follows from periodicity and the initial $P$ values. Factoring each mismatch by the row symbol gives dimension at most $\sum_{i\le \min(w,P-1)}\binom wi Q^i$ per prime. A coordinate tests the selected symbols on the left and their mismatches on the right, with the Newton coefficient included once. For $p^e\Vert m$ lift entries to integers and raise the dot product to the fixed power $e\,p^{e-1}(p-1)$ using tensor powers on both sides. A multiple of $p$ becomes zero modulo $p^e$, while any unit becomes one since multiplication by it permutes the $p^{e-1}(p-1)$ units and their product is invertible. This increases log dimension by at most a constant factor depending on $m$. Concatenate, using CRT idempotents to isolate components. The dimension has log $O_m(w^{1/t}\log(wQ))$, as claimed since $\log(wQ)=O(\log b)$ and $w=O(b/\log b)$ for this grid. Subsets, symbols, coefficients by finite differences or Pascal addition, and digit extraction need $O_m(b)$ scratch by simple enumeration (one Pascal row through $P-1$ suffices, truncated if necessary). Thus this is also an ordinary explicit-bank upper bound. For a binary grid the triples $000,011,101,110$ give an equidistant four-symbol restriction of length $\lfloor b/3\rfloor$ with distance doubled. In particular purely binary radial scores at fixed $m$ cost $\exp(\Omega_m(b^{1/t}\log b))$ bits.

**Scope of inversion.** For 6 the optimized radial cost is $2^{\Theta(\sqrt{b\log b})}$, subpolynomial in $2^b$ but superpolynomial in $b$. No exact minimum for unrestricted encoders is claimed. For context [HPR after Corollary 4.10](https://arxiv.org/pdf/2602.14320v3#page=29) records the general fixed-modulus $\Omega_m(b\log b)$ dimension lower bound from [Bhowmick–Dvir–Lovett](https://www.cs.princeton.edu/~zdvir/papers/BDL12.pdf) and [Gowers–Green–Manners–Tao on bounded torsion](https://arxiv.org/abs/2404.02244). HPR's matching upper hypothesis is conditional. [Saraogi, Definition 1](https://arxiv.org/pdf/2608.27859#page=1) counts the diagonal in “3-restricted”, whereas canonical modulus 6 has four possible scores including zero. These literature comparisons are not premises of (6) or (7).

At block height $\Theta(N/b)$, even $b\log b+N/b=\Omega(B_N)$, splitting at $b=N^{1/4}$ and using the arithmetic-geometric mean above it. This rules out the indicated packing route regardless of how few terms a bivariate, CRT or sparse $S$-decoding polynomial uses. Scores depending on more than distance or an implementation limited to special additive continuations would require a different argument.

## 4. Non-triangular readouts of shared masks

**Theorem 4.** Suppose for all binary $x,y$ one has
\[
                F(x)=\bigoplus_{i=1}^k H_i(y+Q_i(x)).                    \tag{8}
\]
The mask has arbitrary width. There is no limit on the Boolean degree of the shifts or readouts. A term may ignore coordinates, so several shared banks and arbitrary joint nonlinear readout within one view are allowed. Invertible affine maps of $y$ specific to a term can be absorbed by changing the readout and transforming its shift. Count an unshifted readout as one term. On a set of $b$ variables, let $E$ bound, for each $i\ne l$, the number of unordered pairs appearing together in some square-free monomial in any coordinate of $Q_i+Q_l$. Other variables may first be fixed. If the restricted $F$ has degree $b\ge1$, then
\[
                         k\ge \frac{b^2}{8(b+2E)}.                        \tag{9}
\]
In fact the conclusion holds for a full product using the original variables even if $E$ is measured in a different invertible affine input basis, since the parity of a Boolean function on the whole cube is its top coefficient.

**Proof.** A single term is constant in $x$ by setting $y=Q_1(x)$. For $k\ge2$, try choosing axes $a_i$ independently uniformly in $[b]$. A bad event for $i,l$ is equality or membership of the selected pair in their interaction set. Its probability is at most $(b+2E)/b^2$. Each event shares indices with at most $2k-4$ others and is independent of the family of all disjoint events.

Here is the probability argument explicitly. If each bad probability is at most $1/(8k)$, put $\rho=1/(4k)$. By induction on the number of avoided other events, the conditional probability of any bad event given their avoidance is at most $\rho$. First condition on avoiding those disjoint from its indices, which leaves its probability unchanged. The conditional probability of avoiding the remaining neighbours is at least $(1-\rho)^{2k-4}\ge1-(2k-4)\rho\ge1/2$, by exposing them in order and using the induction hypothesis on shorter conditions. If there are none, independence alone suffices. All conditions have positive probability by the same successive product starting with the empty condition. Division gives the claim, hence a choice avoiding all bad events exists.

For such a choice define $y(x)$ monomial by monomial. If a monomial meets an assigned axis $a_i$, take its vector coefficient from $Q_i$, and otherwise take zero. If it meets two assigned axes the coefficients agree by avoidance. Now $y(x)+Q_i(x)$ is independent of $x_{a_i}$. Substitution in (8) makes the parity of each term over the whole cube zero, contradicting a nonzero top coefficient. This proves (9), even allowing all the shifts to share an arbitrary dense polynomial. The argument can also be applied to the support of any monomial of maximum degree by setting all other variables to zero.

**Consequence for banks.** If each shift, after subtracting a common function, is a linear image of at most $W$ monomials of degree at most $d$ plus arbitrary affine terms, $E\le2W\binom d2$. Thus $W=O(b A)$ and $d\ge1$ force $k=\Omega(b/(1+A d^2))$. This handles cubic and higher bounded-degree dictionaries with reuse of the same masks in different orders. For $A=O(\log b)$ and $d=b^{o(1)}$ a full stage index costs $\Omega(\log b)$ bits. If $A\ge1$, the weaker numerical target $bA+(N/b)(1+\log k)=o(B_N)$ already requires $A=o(\log N)$, $b>N^{1/4}$ and $b=O(B_N)$, by the product of the two summands and the path cost. Hence the sparse regime cannot meet it. The conclusion charges a common fixed schedule with a stage index at each descent. A bank of width $W$ by itself need not imply this monomial bound. In particular dense *differences*, genuinely adaptive changes of mask between queries, or nonlinear combinations of several different views are outside (8). The slice composition of §1 changes intermediate tables.

## 5. Uniform simultaneous exclusion

**Theorem 5.** Fix rational $c\ge1$, rational $0<\epsilon<1/2$ and integer $p_0\ge1$. For large $n$ define
\[
 \begin{gathered}
 l=\lceil\log(n+2)\rceil,\quad h=\lfloor n/l\rfloor,\qquad U=\lfloor n^2/l\rfloor,\\
 1\le a\le j,\quad j+a+2\lceil\log(l+1)\rceil\le l,\qquad
 S=\lfloor n^2/2^{j+a}\rfloor,\quad D_0=\lfloor nj/J\rfloor
 \end{gathered}
\]
with $J$ as in Theorem 1. One deterministic ordinary $O(n)$-space language $F$ satisfies, for each fixed description below, at every sufficiently large length, simultaneously for all admissible parameters and all advice of length at most $\lfloor cn\rfloor$,
\[
          \left|\Pr_{x\in\{0,1\}^n}[G(x)=F(x)]-\tfrac12\right|
                         \le 2^{-(1/2-\epsilon)n}.                        \tag{10}
\]
The input is uniform. The following predictors may also OR over $n$ read-only guess bits and average over $n$ independent fair coins, with the caps applying on every branch.

| Predictor | Exact caps or promise |
|---|---|
| Binary Boolean circuit | $S$ gates and depth $D_0$ |
| Binary circuit, $1\le p\le p_0$ nested partitions | Each partition has at most $h$ consecutive children in a supplied topological order. Each child uses at most $n$ distinct outputs from earlier siblings. Terminal pieces have at most $S$ gates and internal depth at most $D_0$. |
| Unbounded AND, OR, XOR and unary NOT, also a fixed binary basis | $U$ gates, unrestricted depth |
| Deterministic fixed multitape machine $M$, zero on timeout | $\lfloor n^2/(A^2 l)\rfloor$ steps for each fixed integer $A\ge A_M$ |
| Supplied topological order with at most $n$ live gate values after each prefix | Any polynomial number of the above gates, also unweighted threshold gates |
| Unbounded AND, OR, XOR, NOT and unweighted threshold | At most $n^e$ gates and depth $\lfloor n/(e l)\rfloor$ for each fixed integer $e\ge1$, with at most $n^e$ pins per gate |
| Binary formula | Any polynomial size, unrestricted depth |
| Binary circuit with a supplied path decomposition of the constraint graph | At most $n^e$ gates and $n^e$ bags, width at most $\lfloor n/(e l)\rfloor$ for each fixed integer $e\ge1$ |

A fixed polylog-space indexed generator on length, advice, public parameters and optionally guesses and coins supplies polynomial-length descriptions including the promised order, decompositions or partitions, independently of the data. Data, advice, coins and guesses can be primary inputs. Internal depth treats all incoming edges as sources. At each nesting level count only earlier siblings in the current parent. The constraint graph has one vertex per gate and a clique on the output and nonprimary inputs of each local gate constraint. A path decomposition is a list of bags covering vertices and edges in which each vertex occurs in a consecutive nonempty interval. Width is maximum bag cardinality minus one. For ordinary binary circuit wire graphs a supplied path decomposition also suffices up to a factor three in bag size, by adjoining to each bag the gate parents of each member. The added occurrences of a parent are intervals intersecting its old interval, so contiguity is preserved.

**Binary budget and comparison.** Write $M_0=\lceil n/C\rceil$. Since $2^{j+a}\le 2(n+2)/(l+1)^2$, we have $C=O(n/l)$ and $2^j(j+1)=O(n/l)$, uniformly. Thus $M_0 C\le n+C$. With $R_*=\lceil D_0/j\rceil=\Theta(n/J)$, pad by empty groups to bound (1). We have
\[
        S/(M_0R_*)=O((a+1)J),\qquad
        R_*\big(\log K+\log(2+S/(M_0R_*))\big)=O(n).
\]
Indeed $J=O(\log^2(l+2))$, $J\ge\log(j+2)$ and $\log J=O(J)$. All leading constants are independent of $a,j$ and the generator. At $a=j$ this recovers the old binary row. At $a=\lceil j/2\rceil$ and growing $j$ the gate cap for the **same** $j$ is larger by order $2^{\lfloor j/2\rfloor}$ with at most a factor two debit in the depth formula before flooring. At $a=1$ it is of order $n^2/2^j$ at depth of order $nj/\log^2(j+2)$. These statements describe a tradeoff. Reparameterizing the old $j$ can match orders for some rows. For example both give order $n\log\log n/\log\log\log n$ at gate cap $n^2/(\log n)^\delta$ for fixed $0<\delta<1$.

**A larger set of simultaneous caps.** The first two rows may also use the following pairs $(S',D')$ in place of $(S,D_0)$, including at the terminal pieces. For fixed integer $e\ge1$, take any integers $n\le S'\le n^e$, $1\le a\le j$ with $(a+1)2^{j+a}\le n$. Set
\[
   J'=J+\left\lceil\log\left(2+\frac{S'(a+1)2^{j+a}J}{n^2}\right)\right\rceil,
   \qquad D'=\min\{S',\lfloor nj/J'\rfloor\}.
\]
In particular any fixed polynomial factor in $j$ on the original gate cap costs at most a constant factor in asymptotic depth when the gate cap lies in this range. We have $C=O(n)$ and $J'=O_e(\log n)$, hence $D'\ge\lceil\log(S'+1)\rceil$ eventually for fixed $e$. Pad the analysis up to $R'=\lceil\lfloor nj/J'\rfloor/j\rceil=\Theta(n/J')$ groups even when depth is clipped. Then
\[
 \frac{S'}{M_0 R'}=O\left(\frac{S'(a+1)2^{j+a}J}{n^2}\cdot\frac{J'}{J}\right).
\]
Its contribution inside $\log(2+\cdot)$ is $O(J'+\log J')=O(J')$, with absolute leading constant. The same budgets and literal tree constructions apply because $D'\le S'$ and $S'\ge n$. All integer logs of ratios can be determined by comparing integers after shifts. Encode $S'$ in at most $l^2$ bits for enumeration, enough for every fixed $e$ eventually.

### 5.1. The general label algorithm used below

Consider a path-recoverable computation tree of height $H$, constant arity $a_0$, labels of at most $b$ bits, and total local functions (give defaults on invalid codes). Navigation and evaluation use $P'$ transient bits. A variant allows one argument to be the XOR of contributions from many earlier indexed nodes if their indices strictly decrease in $[H]$ along each path. We give the packed polynomial interpolation proof of the Cook–Mertz bound
\[
                       O_{a_0}(P'+b+H\log(b+2)).                         \tag{11}
\]

Construct binary fields of power-of-two dimension by repeated quadratic extension. In a finite binary field $z\mapsto z^2+z$ is additive with kernel $\{0,1\}$ and hence misses half the field. Find a missing $c'$ by exhaustive scans. The polynomial $X^2+X+c'$ has no root and is irreducible, giving a field by polynomial division and the Euclidean algorithm. The list of defining elements takes less than the final dimension $e$ in bits. Compute the half-size products in a multiplication sequentially and reduce the quadratic. Scratch obeys $W(e)\le O(e)+W(e/2)$, hence $O(e)$, including searches and exhaustive inversion.

Split a label into $m_0=\lceil b/w_0\rceil$ digits of $w_0=\lceil\log(b+2)\rceil$ bits, with zero padding. Let $E=a_0m_0(2^{w_0}-1)$. Take the first power-of-two dimension $e\ge w_0$ with $2^e>E+1$, so $e=O_{a_0}(\log(b+2))$. Embed digits by zero extension and project by taking their original bits, both additive. For each output digit sum over all digit tuples the embedded table value times the product of the univariate factors $\prod_{v\ne u}(X-v)/(u-v)$ for each corresponding input digit $u$ in the digit alphabet. This polynomial of total degree at most $E$ agrees on all valid tuples. Tuple enumeration and evaluation use $O_{a_0}(b)$ bits plus the local table work.

Allocate $a_0+1$ interchangeable dirty banks of $m_0$ field entries. For $E+1$ distinct nonzero points $z$ in a fixed order scale each nontarget bank by $z$, then recursively XOR the corresponding true embedded child label. The argument point is $x+z\eta$, with true tuple $x$ and original masks $\eta$. Evaluate the extension there and multiply by $\prod_{y\ne z}(-y)/(z-y)$ over the chosen points. Project to output bits, ignore padding and XOR their embedding into the target. Repeat the child additions and undo scaling. Summing gives the value at zero by interpolation on the line, since a nonzero univariate polynomial cannot have more roots than its degree by successive division by linear factors. Leaves add directly. The proof works for arbitrary initial masks by induction and reuses all banks. In the XOR variant add all contributions to one bank before the readout and again afterwards. Decreasing source indices use unary gaps costing $O(H)$ on a path. Apart from these gaps each frame stores a point index with $O(\log(b+2))$ bits and constant child, role and direction flags. Regenerate the points and weights between calls. This proves (11).

**Nested pieces.** A child requests its at most $n$ earlier sibling outputs in a canonical order. Each source sibling returns a vector with its contributions in those positions, otherwise zero. A final root asks for the desired bit. The earlier indices decrease and each request is recovered from the caller's index and the description. Within a local table, once this input vector is supplied, compute the requested outputs one at a time by the terminal binary algorithm, or by the next nested level. Ancestor inputs remain fixed and readable during that evaluation. No outer recursion is made during local table evaluation. Each partition level adds (11) with $b=n$, $H\le h+1$, plus storage for a constant number of $n$-bit vectors. The bound is $O_{p_0}(n)$.

**Unbounded row.** Order by rank and index, and block topologically into $P_0=\lceil U/n\rceil$ blocks of at most $n$ gates. A finished block returns its gate values. A partial for block $i$ starts with neutral values combined with primary wires, then incorporates finished blocks $1,\ldots,i-1$ in order, using the corresponding associative operation. NOT gathers its one pin by XOR then negates at finalization. Binary gates may collect two separate bits. Resolve internal wires topologically at the end. A partial through earlier block $t$ has parents the previous partial and finished block $t$. By induction its height is at most $2t+1$, and finished block $i$ has height at most $2i$, starting at a primary leaf. Path replay therefore needs only the choice of parent and scans. Labels and local tables use $O(n)$ bits. Equation (11) gives $O(n+P_0\log(n+2))=O(n)$ space.

**Multitape row.** Let $T=\lfloor n^2/(A^2 l)\rfloor$, $b=\lfloor n/A\rfloor$, $B=\lceil T/b\rceil$. Partition time into intervals of $b$ steps, allowing a short last interval, and each tape into blocks of $b$ cells. Include read-only tapes, use known initial positions and pad halts by stationary steps. Enumerate the strings of changes in starting block per head between intervals, each in $\{-1,0,1\}$. These take $O_M(B)$ bits. Each proposal fixes a triple of blocks centred on the proposed starting block on each tape. A head starting there stays within the triple through the interval. A label returns final triples, positions, state and a failure flag. Parents supply control from the previous interval and each block from the latest earlier interval whose triple contained it, or directly from initial data. Constantly many choices and scans of the proposal recover these requests. Blocks untouched by writes are returned unchanged. The local function checks the starting blocks against incoming positions, propagates failures, and otherwise simulates the interval, giving total defaults on invalid codes. Induction gives the true record on every consistent prefix and propagates the first discrepancy down the control chain. At least one proposal succeeds, and every successful one gives the same verdict, including timeout.

For fixed $A,M$, eventually $\log(T+2)=O(b)$. Thus the label width and scratch are $O_M(b)$ and height at most $B$ up to a leaf. Equation (11) costs $O_M(n/A)+O_M(\operatorname{polylog} n)$ with leading constant independent of fixed $A$. A universal simulator scans the fixed code for alphabet, head and tape information and computes packed layouts by counters, incurring a finite $M$-dependent factor. Taking $A_M$ large enough fits a common linear workspace eventually. This gives an eventual $\Omega_M(n^2/\log n)$ worst-case time lower bound for correct advised deciders. It does not exclude all constant multiples.


### 5.2. Structured circuits and feasibility

For a supplied topological order define the live set after a prefix to consist of its gate outputs needed later, counting a final read of the output. Regenerate this set in increasing index order by scans. Two vectors of at most $n$ bits suffice at successive cuts. Read each pin by its live rank, use a logarithmic bit counter for threshold, and copy survivors into the new vector. For general live bound $W$ the cost is $O(W+P+\log(s+2))$ for polynomial wiring. This includes bounded-width layered circuits with wires only from primary inputs or the preceding layer, using at most twice the layer width live. Rank width alone does not bound liveness across skip wires.

For the explicit depth row simply enumerate pins recursively with a gate, pin, accumulator and phase at each level. Threshold means comparing an unweighted count to a supplied cutoff and pins may repeat. The cost is $O(P+(D+1)e\log(n+2))$ with an absolute constant for fixed $e$, and similarly $O(P+(D+1)\log(s+2))$ at polynomial wiring in $s$. In particular fixed-depth $\mathrm{AC}^0$ and $\mathrm{TC}^0$ need only logarithmic work beyond access. For a binary formula, compute subtree sizes by following unique parent pointers from each gate to test membership. Evaluate the larger subtree first and retain a result and a side bit only while entering a smaller subtree. At most $\log(s+1)$ such descents can be pending since the size at least halves. Alternatively keep a parent index at each such descent, costing $O(\log^2(s+2))$. When a subtree ends, the parent, the side and the evaluation order are recomputable from the completed root. A primary occurrence is identified by its parent and pin. This covers arbitrary formula depth.

For the path row, each constraint fits in some bag since pairwise intersecting intervals on a line share a point (take the largest left endpoint). Assign it to the first such bag. Decide existence of a satisfying sequence of bag assignments agreeing on consecutive intersections, including the output-one test. Contiguity glues such a sequence to a global assignment, unique for the underlying circuit at fixed input by acyclicity. Recursively bisect the bag list and guess by exhaustive enumeration both assignments adjacent to the split, checking their intersection and recursing on each half with the prescribed endpoint assignments. At the outermost level enumerate both endpoints, and require equal endpoints and all assigned constraints at singleton intervals. Assignments cost $O(W+1)$ bits per level for width $W$, since vertex lists can be regenerated. The bound for $L$ bags is
\[
            O(P+(W+1+\log(s+L+2))\log(L+2)).
\]
This is $O(n)$ in the row with leading constant independent of fixed $e$. In particular for polynomially many bags the ordinary bound beats $B_s$ at $W=o(\sqrt{s/\log s})$ with small access cost. For a topological live bound it suffices that $W=o(B_s)$. Sublinear width alone gives neither comparison by these estimates.

**Exact cap checks.** Uniformly in $j,a$, $S\ge\lfloor n^2(l+1)^2/(2(n+2))\rfloor$, $D_0\le nl$, and $D_0\ge\lfloor n/(C_0\log^2(l+2))\rfloor$ since $J\le C_0\log^2(l+2)$ for an absolute constant $C_0$. In particular $\lceil\log(S+1)\rceil\le D_0\le S$, $M_0\le S$, and $S\ge n$ eventually. For literal constructions use a spine of $D_0$ gates, completing the other slots in breadth-first order within the first $D_0$ levels until there are exactly $S$ gates. There are $2^{D_0}-1$ available slots. These positions are specifiable in polylog space by reserving the leftmost spine and counting nonspine positions level by level, saturating counts at $S+1$. Extra slots occur only within $O(\log(S+2))$ levels. List gates in reverse level order. Every gate feeds the root. Use primary bits on free leaves.

For $p$ partitions repeat this tree $h^p$ times, dividing consecutive lists into $h$ equally sized children at every partition. In every tree after the first, place the previous root on a deepest free leaf and $n-1$ other distinct outputs of the preceding tree on other free leaves. There are $S+1$ free leaves per tree. Exactly $n$ earlier sibling outputs are needed at each nonfirst child boundary, since only the first tree of the new child looks outside it. The first child has zero such inputs by definition. This realizes $h^p S$ live gates in the sense of connection to the final output, and depth $h^p D_0$. The unbounded row admits a chain of exactly $U$ gates. The machine clock eventually exceeds $n$ for every fixed $A$, and a nonhalting scanning machine uses the entire timeout.

The live-set row can have $n$ primary-fed gates followed by an AND collecting all of them, then any desired number of unary gates, reaching the bound exactly. For each fixed $e$ put $V=n^e$, $d=\lfloor n/(e l)\rfloor$. Eventually $2\le d\le V$. The threshold row can have $V-d+1$ primary-fed gates, a gate collecting them, and $d-2$ unary gates. Padding the collecting gate by repeated primary pins realizes $V$ pins. For the path row take a chain of $V$ unary gates, with sliding windows of $d+1$ consecutive gates, repeating the last window to obtain exactly $V$ bags. The supplied width is $d$, regardless of the minimum width. The formula row admits a live chain of any positive polynomial length. All descriptions just given are indexable by polylogarithmic-space counting. The caps are upper limits, with no assumption that every generator saturates them.

### 5.3. Selecting the language

Count descriptions of length at most $n$ including row codes, the fixed exponents and machine constants, advice of length at most $\lfloor cn\rfloor$, the full coin string and public $a,j,S'$ when applicable. Since $l^2=o(n)$, at most $2^{(c+4)n}$ predictors result eventually. OR over guesses within a predictor by an $n$-bit counter. Each indexed generator invocation has an $n$-bit encoded configuration allowance and $2^{n+1}$ steps, with description length capped at $2^{l^2}$. These eventually suffice for fixed total polylog-space access algorithms on polynomial descriptions, since a deterministic halting computation cannot repeat a configuration. Queries, input heads and indices are included. Use a fixed interpreter capped at $Kn$ bits for a sufficiently large constant $K$ (unrelated to the slice parameters) and $2^{K'n}$ steps, returning zero on overflow, timeout or failure. The configuration count for the interpreter before adding its timer is at most $2^{K'n}$ for fixed large enough $K'$, including all counters and read-only head positions. No restoration is needed after abort. The bounds above ensure faithful simulation of every fixed valid description eventually, uniformly over the promised parameters and branches. The auxiliary timer has linear space too.

Choose a fixed integer $k$ with $2k\epsilon>c+4$. Embed inputs by padding in the binary field of the first power-of-two dimension $e'\ge n$ constructed in §5.1. The candidate functions are one fixed binary coordinate of polynomials of degree below $2k$ with $2k$ independent uniform field coefficients. Evaluations at any at most $2k$ distinct points are jointly uniform by Lagrange interpolation and equal fibers of a surjective linear map. For a fixed predictor $G$, let $Z=\sum_x(-1)^{F(x)+G(x)}$ for a random candidate. In its $2k$-th moment every tuple containing a singleton vanishes. The remaining tuples have at most $k$ distinct indices and can be specified by $k$ input strings and $2k$ choices among them. Hence
\[
        \mathbb E Z^{2k}\le (2k)^{2k}2^{kn},\qquad
        \Pr\big[|Z|>2^{\lceil(1/2+\epsilon)n\rceil}\big]
                   \le (2k)^{2k}2^{-2k\epsilon n}.
\]
The union bound is below one eventually. Enumerate coefficients in fixed order, taking the first tuple passing every test on fresh enumerated inputs, with default zero if none passes. Selection depends only on length. The linear-size coefficients, field arithmetic, signed counters, interpreter and timers fit $O(n)$ bits. Divide the passing threshold by $2^{n+1}$ to obtain (10), including rounding. Averaging over fixed coins preserves the absolute bound by the triangle inequality. The allowed advice length is fixed in advance. The selected coefficient tuple itself uses linear advice with another constant.

## 6. Remaining wall and reproduction

A sufficient whole-label construction would use $O(bA(b))$ banks **and transient work**, plus $O(H(b))$ bits per descent including routing, with $bA+(N/b)H=o(B_N)$. This requires $AH=o(\log N)$ by multiplication of the two charges. At linear total banks and $H=O(\log\log(b+4))$ the choice $b=\Theta(\sqrt{N\log\log(N+4)})$ would suffice. In §1 the cheap bank is tied to a formula of controlled height and leaf count. Applying that theorem to arbitrary functions on $b$ bits would require a small structured formula, which the label interface does not provide. For example even the number of formulas on $b$ pins of size $O(b)$ is at most $2^{O(b\log(b+2))}$ by listing gates and inputs, compared with $2^{2^b}$ truth tables. Section 2 solves the phase problem for a composite score model but §3 precludes the corresponding radial banks. Section 4 leaves dense shift differences and more general permutations open. For general labels (11) still charges $\Theta(\log b)$ phase bits in this implementation. Thus the unrestricted comparison with Williams and Sibgatullin–Williams is unchanged.

Run from the worktree root.

```sh
(ulimit -v 1048576 && nice -n 10 taskset -c 3 python3 -W error -B rhofloor/sketches/blueprints/seam_46p_linear_bank_loglog_control_ordinary_space/probe_seam46p.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 3 python3 -O -W error -B rhofloor/sketches/blueprints/seam_46p_linear_bank_loglog_control_ordinary_space/probe_seam46p.py)
```

Both runs exited zero with byte-identical standard output.

```text
16-pin seed and large reduction evaluations 6 460544
recursive argument, quadratic, layer and batch checks 529408 140608 35084 2117644
CRT full offset tests and recursive calls 5432 8430
short Fourier classes, distance ranks and shared-mask points 6561 47 7680
prime-power contractions and nonunit cases 158 52
integer schedules, extended caps and passing seeds 218 865 48
46P exact checks passed
```

Each nested binary call checks its entire bank state, including the complete constant, single and pair dictionary after **each** four-corner walk. The tests check layer outputs, restoration, immediate source-call multiplicities, both raw roles, partial batches, long edges and both final bit values. The recursive slices use 2 or 4 pins, with cuts $(1,1),(1,2),(2,1)$ including an alternative partition. Separately, bit-sliced checks at 8 and 16 pins examine every input for seven masks per size, the per-centre high coefficients and the final degree drop. The ring test checks all canonical tuples and offsets for one and two children at $p=3,5,7$. Its nested modulus-6 implementation checks each candidate's accumulated coefficient against the full decoder, every offset recovery and the complete register postcondition of every call. The short-class tests construct alternating cancellation certificates for all ordered pairs of two-by-two matrices over $\mathbb F_3$ in one binary Fourier class.

Additional checks cover prime-field distance ranks, contractions over moduli 4, 8 and 9, additive orders, periodicity, canonical lifts, shared masks on 64 variables in the strict numerical regime of (9), integer cap calculations and a finite pairwise-independent selection experiment with its own strict union bound. Snapshots, truth vectors and cached functions in this probe are test fixtures. The proofs establish the asymptotic claims independently of the finite checks.
