# Seam 18B · Every direction can defeat a common affine split

**Verdict.** The common-basis criterion of [17B §2](/home/futurepaul/dev/bitcoinmath-wt-seam17b/rhofloor/sketches/blueprints/seam_17b_williams_6n_codesign/SEAM_REPORT.md) fails for MC already at **every fixed ratio above one half**. One explicit family defeats it both for the stored word and for **all nonzero first differences**, even on any affine query image of codimension at most $\lfloor\log_2^{3/2} N\rfloor$. This includes the whole $3N$ question for that criterion. The threshold is an infimum. I leave equality at $\lfloor N/2\rfloor$ open.

The adversary is deliberately easy to count. Independent affine summaries **chosen per slice** suffice for it, including for shifted pairs. It isolates a compatibility requirement on the joint information needed by two slices. A general $3N$ influence solver, a coverage theorem for adaptive representations and an unconditional superlinear MC lower bound remain open.

For [17D §5.3](/home/futurepaul/dev/bitcoinmath-wt-seam17d/rhofloor/sketches/blueprints/seam_17d_cross_track_locksmith/SEAM_REPORT.md), a 73-product phase on 28 bits meets the literal $<m^2$ group test. There is also an exponential lower bound on the number of groups at unbounded widths. I do not obtain the near-$2^m$ group lower bound at unbounded widths. The fixed presentation itself admits the ungrouped inner-product algorithm of 17B.

## 1 · Contracts and quantifiers

| Attack | 1. Upstream | 2. Acceptance | 3. Payment | 4. Adversary and conclusion |
|---|---|---|---|---|
| Slice compression | One word, free affine masks of inputs and earlier binary products. A common affine coordinate system as in 17B §2. | Every slice must have bit rank $\le R$ over $\mathbb F_2$ after at most $\lfloor 2^{N-w^2}/R\rfloor$ total edits. | 17B permits $k\ge w^3$, $qww'\le k$. Tables plus certified use on all edges must fit $2^{N-\omega(\log N)}$. | All affine bases, all origins, all allowed widths, arbitrary edits. The family below violates this test. |
| Influence | [Track 88](../../frontier_tracks/track88_alien15b_full_degree_quad_counting_and_pair_penalty/BRIEF.md) with the one-word routing of 17B §1. One guessed description on $N=m+O(\log m)$ bits. | Original seed measure. Honest cost zero, no-case expectation at least $1/2$, threshold $1/4$. Bit error $1/(8B)$ for the routed coefficient mass bound $B$. | Polynomially many calls, inverse-polynomial error, construction and verification within the same clock. | Adversary sees the direction. Even choosing it after seeing this circuit cannot buy common low rank. Exact estimation still works here. |
| Grouped compiler | 17D §5.3 allows many signed terms, varying splits and certificates. We test a single specified table in a specified term. | Exact representation or certified sign mean error $\le 1/(24L)$ for $L$ clauses. Common proof for every term. | $T_{\rm build}+2^m\sum_j(1+g_j)\operatorname{poly}(m)$ for $2m$ seed bits. | Arbitrary affine predictors, overlaps, exceptions and partitions. Bounds below concern this fixed grouping step. Alternate presentations remain available. |

All internal arguments are paper calculations. Transfers to a hierarchy inherit the external machine, PCP and rectangular multiplication inputs of 17B. There is no invocation of those inputs in the counterexample proof.

Put $w=\lceil\log_2 N\rceil$, $w'=\lceil\log_2 w\rceil$, $q=\lceil\log_2(2R+2)\rceil$. Write $\Delta_d f(x)=f(x)+f(x+d)$ in characteristic two. Let $A$ be an affine flat of dimension $n_A$. A split of width $k$ consists of disjoint $k$-spaces $U,V$ in its direction space, and all cosets of $U+V$ in $A$. We measure the **maximum** matrix rank over those cosets. Changes of bases within either space, translations and choices of coset representatives merely permute indices.

### The quantitative result

Fix any integer $b\ge16$. For all sufficiently large $N$ the construction in §2 gives a word $f_N$ with
\[
 \mathrm{MC}(f_N)\le (1/2+2048\cdot2^{-b})N+o(N).
\]
Its circuit description is deterministically constructible in $2^{O(N)}$ time, so the family is explicit in E. The proof gives a polynomial-time randomized sampler with vanishing failure probability too. I do not claim a polynomial-time deterministic construction.

Choose **any** of $f_N$ and $\Delta_d f_N$ for any $d\ne0$, any $A$ of codimension $\le D=\lfloor w^{3/2}\rfloor$, and **any** split as above with $w^3\le k\le n_A/2$. Let $K=2^{\lfloor\log_2 k\rfloor}$ and $\ell=K/2^b$. Then

* without edits the maximum rank is at least $2^{\ell-14}$,
* after changing at most $2^{n_A-w^2}/R$ values on $A$, for **any** integer $R\ge1$, the maximum rank is at least
\[
 2^{\min(\ell,\,w^2-4w-6+\lfloor\log_2 R\rfloor)-14}. \tag{1}
\]

In particular this beats every allowed $R$ of 17B, since $\log_2 R\le k/(ww')=o(\ell)$ uniformly. It also beats $R=2^{o(k)}$, and gives rank $2^{\Omega(k)}$ even after the corresponding edits for $R$ exponential in $k$. For subexponential $R$ and $k\gg w^2$, (1) promises more than the target $R$ but does **not** promise exponential-in-$k$ rank after all those edits. This distinction matters for sparse tests. The result concerns some slice per split, as needed to refute an all-slices upper bound.

Conversely, if $s\le(1/2-\epsilon)N$, the $2s$ raw masks have common kernel of dimension at least $2\epsilon N$. Take $U$ inside it, $V$ any disjoint space, say $k=\min(\lfloor\epsilon N\rfloor,\lfloor N/2\rfloor)$. Every product is invariant under $U$ by induction. The affine readout contributes at most a row term, so each slice has rank at most two. This proves the infimum $1/2$. Letting $b$ grow slowly, for instance $16+\lfloor(\log_2 w)/2\rfloor$, also yields $(1/2+o(1))N$ for the precise 17B cap. In that version replace the fixed positive exponent in $2^{\Omega(k)}$ by (1) with the varying $\ell$.

## 2 · A selectable system of quadratic equations

The idea is to produce a sparse set of density about $2^{-r}$ for each useful $r$. On a suitable tag the set has close to the independent collision rate along **both** sides of any proposed split. A small translated rectangle then contains many isolated ones. They witness binary rank directly and cost edits to remove. We reuse the same disjoint products for all choices. Extra coding and the cubic tag ensure that pinning a few address parities or choosing a difference direction cannot erase the test.

### 2.1 · Circuit

Choose $h$ equal to $64D$ or $64D+1$ to make $n=N-h$ even. Write the inputs as $(z,x)$ with $h$ control bits and $n$ data bits. Put $\tau=2w$ and $\lambda=24Dw$ (even), $2M=n+\lambda$. Use a systematic linear injection $G:x\mapsto(x,Ex)$ into $2M$ bits. Compute
\[
 p_i(y)=y_{2i}y_{2i+1},\quad 0\le i<M,\qquad y=Gx .
\]
For every $j$ with $\lfloor\log_2(w^3)\rfloor\le j\le w-1$ put
\[
 K_j=2^j,\quad t_j=K_j/4,\quad \ell_j=K_j/2^b,\quad H_j=128(w-j+1).
\]
Use $H_j$ binary matrices $B_{ja}$ of shape $\ell_j\times M$. Each triple $(j,a,r)$ with $1\le a\le H_j$, $1\le r\le\ell_j$ has a distinct $\tau$-bit label as specified in the bill below. All other labels are inactive. A vector of cubic forms $T(z)$ produces the label. For a valid label set
\[
 Q(x)=B_{ja}[1:r]\,p(Gx),\qquad Z(z,x)=[Q(x)=0].
\]
Set $Z=0$ on unused labels. The word is
\[
 f_N(z,x)=T_1(z)+\sum_{i<n/2}p_i(Gx)+Z(z,x). \tag{2}
\]
The baseline keeps influences nonnegligible. The redundant coordinates only participate in the selectable tests.

**Bill.** Use $M$ products for the pairs. All cubic monomials and their readout cost $O(h^3)$ products. There are
\[
 P=\sum_j H_j\ell_j \le 128\cdot2^{w-b}\sum_{a\ge1}(a+1)2^{-a}
 \le 768\cdot 2^{-b} N
\]
labels. Assign labels by concatenating a field for $(j,a)$ of $O(\log w)$ bits and a field for $r-1$ of $\lceil\log_2\max_j\ell_j\rceil$ bits, with zero padding to $\tau$. Build all matrix indicators in $\operatorname{poly}(w)$ products. Build length indicators up to the maximum by a prefix tree in at most $4\max_j\ell_j$ products. For each matrix XOR all its prefix tests masked by the respective length indicator, then gate the result by the matrix indicator. All prefix zero tests for one matrix take at most $\ell_j$ products by multiplying in one complemented equation at a time. Thus the additional cost is at most $2P+4\max_j\ell_j+\operatorname{poly}(w)$. This proves the displayed bill including $\lambda/2$. The label density is $O(1/N)$.

### 2.2 · Required matrices and injection

The following simultaneous requirements have elementary deterministic constructions within the stated time. Write $t=t_j$, $\ell=\ell_j$, $H=H_j$ locally.

1. For **every** set $J$ of $t$ pair indices, fewer than $H/4$ matrices have a nonzero row combination of weight less than $t/4$ on $J$. Call the remaining matrices good for $J$. Goodness descends to every row prefix.
2. In every matrix, the first $4D$ rows restricted to **any** $4D$ columns have rank at least $2D$. Eventually $\ell\ge4D$ at the smallest scale, also for the indicated varying $b$.
3. Every nonzero $Gx$ has weight at least $8D$. Moreover, for every matrix and every $v\in\mathbb F_2^{2M}$ the linear part of
\[
 y\longmapsto B_{ja}[1:4D]\,(p(y)+p(y+v))
\]
loses at most one rank upon substituting $y=Gx$.

To prove 1, sample independent uniform entries. A specified nonzero combination fails on a given $J$ with probability at most $2^{-t/8}$ by the binomial bound. Union over $J$, $H/4$ distinct matrices and their chosen combinations gives log probability at most
\[
 t(w-j+3)+H+(H/4)(\ell-t/8)=-\Omega(t(w-j+1)).
\]
For 2, failure implies a $2D$-space in the left kernel of the $4D$ square. There are at most $4\cdot 2^{4D^2}$ such spaces by counting ordered bases, each costing $2^{-8D^2}$. The choices of columns cost $2^{O(Dw)}$, negligible since $D/w\to\infty$. There are only polynomially many matrices.

Fix those matrices. Draw $E$ uniform. Each nonzero ambient word belongs to the image with probability at most $2^{-\lambda}$. There are at most $(2M+1)^{8D}$ words of positive weight below $8D$. For the rank condition, fix $v$ and two independent vectors in the indicated row space. Each has the form $(u_i,v_i')$ on the systematic and redundant positions. Both can be annihilated only if $v'_1,v'_2$ are independent, since annihilation requires $u_i=E^\mathsf{T}v_i'$. The probability is then $2^{-2n}$. Union over at most $2^{2M+8D}$ choices per matrix suffices. In particular, for a nonzero **data** shift $d$, at least $4D$ pairs of $Gd$ are active. On those pairs the individual product differences have independent nonzero linear parts before substitution. Thus every prefix of length at least $4D$ has difference rank at least $2D-1$ after substitution, and at least $D-1$ even after restricting the data to codimension $D$.

For deterministic choice fix matrix entries one by one to minimize the conditional expected number of the listed bad witnesses, then do the same for $E$. For 1 each specified row combination on each column is fixed or unbiased, independently across columns and across the chosen distinct matrices. Use a binomial tail on the remaining columns. All other witnesses above are linear systems in the entries being filled. In 2 one can enumerate reduced bases. The number of witnesses for 1 is at most $2^{O(t(w-j+1)+H\ell+H)}=2^{O(N)}$ per scale. All these conditional probabilities are dyadics of polynomial bit length. Use zero to break ties. This is a deterministic E construction, without advice or assumptions on finding a good random seed.

### 2.3 · Control bits that survive affine conditioning

We require that for every $u\ne0$ and nonzero output character $a$ the quadratic $\Delta_u(a\cdot T)$ have polar rank at least $h/2$. The polar form of $q$ is $q(x+y)+q(x)+q(y)+q(0)$. Sample independent homogeneous squarefree cubic coefficients. For fixed $a,u$, change variables to $u=e_1$. The degree-three part stays uniform because linear substitution on degree at most three modulo degree at most two is invertible. Thus on the other $h-1$ coordinates the polar is a uniform alternating matrix. The full polar has $u$ in its radical.

Here is a deterministic construction within the E bound. Count ordered quadruples independent in the quotient by $u$ and in this radical, using a fixed complement. For each quadruple the probability is $2^{-4(h-1)+10}$, since the first four rows of an alternating matrix must vanish in an adapted basis. The expected number summed over $a,u$ is at most $2^{h+\tau+10}$. A single failure gives at least $2^{4(h/2-2)}$ quadruples for large $h$. The expected total is smaller. Conditional expectation again uses only linear equations in the cubic coefficients, with $2^{O(h+\tau)}$ witnesses. Markov also bounds the random failure probability.

A quadratic of polar rank $s$ has character bias at most $2^{-s/2}$, by squaring and averaging its linear differences. Hence on the whole control cube any nonzero Fourier character of $(T(z),T(z+u))$, $u\ne0$, even twisted by an arbitrary linear form of $z$, has bias at most $2^{1-h/8}$. Indeed equal nonzero coefficients give the quadratic just analyzed. Unequal coefficients give a nonzero cubic combination plus lower terms. Square the bias and average over all differences. Apart from the zero difference each quadratic has rank at least $h/2$, giving an upper bound $2^{-h}+2^{-h/4}$ on the square. The single-label statement follows too.

On any control flat of codimension $\le D$, Fourier expansion of its indicator loses at most $2^D$. Since $2^{D+1-h/8}\ll2^{-2\tau}$, any prescribed pair of labels occurs with probability at least $2^{-2\tau-1}$ there. A single prescribed label has probability at least $2^{-\tau-1}$. On a uniform affine address flat the control marginal is uniform on just such a flat, and each nonempty data fiber has codimension at most $D$. These facts use linear projection and rank-nullity. They also explain why an unprotected raw tag, easily pinned to an inactive value, would have been insufficient.

## 3 · Proof of the rank bound

### 3.1 · Find one test for both sides

Fix the flat and split **after** the circuit is fixed. Intersect $U,V$ with the kernel of the raw control projection to get data spaces $U_0,V_0$ of dimensions at least $k-h$. Work at $j=\lfloor\log_2 k\rfloor$. A set of independent coordinate functionals on $GU_0$ of size $k-h$ hits at least $(k-h)/2\ge t$ distinct pairs. Retain one independent coordinate from each of $t$ such pairs and call their indices $J_U$. Do the same for $V$. More than half the matrices are good for both $J_U,J_V$. Fix one. In this section $4D\le r\le\ell$, $p=2^{-r}$ and $Q$ uses this prefix.

For $f_N$ choose the corresponding control label. For a derivative with data shift only, choose the same label. For a derivative with a nonzero control shift choose that label at the first endpoint and one fixed inactive label at the second. Section 2.3 gives a set of control values of conditional mass at least $2^{-2\tau-1}$ in $A$. After fixing one such $z$ we have a uniform data fiber $x_*+W$ with $\operatorname{codim}W\le D$. In all three cases the function is a quadratic baseline plus one of
\[
 S(x)=[Q(x)=0],\qquad S(x)=[Q(x)=0]\oplus[Q(x+d_x)=0]\quad(d_x\ne0). \tag{3}
\]
Here and below the baseline for a derivative is actually affine on the fiber. The spaces $U_0,V_0$ are contained in $W$.

### 3.2 · Collision estimate with arbitrary affine offsets

For every nonzero coefficient $a\in\mathbb F_2^r$, the equation $a\cdot Q$ before substitution is a sum of at least $t/4$ disjoint products. Its polar rank is twice the number of selected products. Restriction to $G W$ loses at most $2(\lambda+D)$ rank by deleting rows and columns in an adapted basis. Put
\[
 \eta=2^{-t/4+\lambda+D}.
\]
Any nonzero combination has bias at most $\eta$ on the fiber, even after translating and adding affine terms. In particular $\Pr[Q(x+u)=0]=p\pm\eta$ for any fixed data offset $u$.

Write $\rho_W(v)$ for the rank on $W$ of the linear part of $Q(x+v)+Q(x)$. Expanding the two zero indicators in characters gives
\[
 \Pr[Q(x+u)=Q(x+u+v)=0]\le p\,2^{-\rho_W(v)}+\eta . \tag{4}
\]
Indeed unequal coefficients give a nonzero quadratic combination with an affine twist. Equal coefficients give linear characters, of which at most $2^{r-\rho_W(v)}$ survive. For the second case of (3), §2.2 gives $\rho_W(d_x)\ge D-1$. Thus in both cases $\Pr[S(x)=1]\ge0.9p$ eventually.

The essential point is an **average over a whole direction space**, with any extra offset $e$. If $v$ is uniform in $e+U_0$, then
\[
 \mathbb E_v 2^{-\rho_W(v)}
 =p\sum_{a\in\mathbb F_2^r}
   \Pr_v[\text{the linear part of }\Delta_v(a\cdot Q)\text{ vanishes on } W]
 \le p+\eta. \tag{5}
\]
For nonzero $a$, before restricting, the coefficient vector is $Gv$ masked to the chosen pairs, with the two coordinates within each pair exchanged. This affine random vector has dimension at least $t/4$ by goodness on $J_U$ and the retained independent coordinates. It has to land in $(GW)^\perp$ of dimension $\le\lambda+D$. This proves the probability bound $\eta$. The same proof uses $J_V$ on the other side. This handles sparse, dense and translated subspaces without assuming that their coordinates are independent.

Combining (4) and (5), shifting either endpoint as needed, gives
\[
 \Pr_{x,v}[S(x)=S(x+v)=1]\le4(p(p+\eta)+\eta)\le5p^2 \tag{6}
\]
for $x$ uniform on the data fiber and $v$ independent uniform in $U_0$ or $V_0$. The four terms are a union bound in the XOR case. The constants hold uniformly since $\lambda+D=o(t)$ and $r\le\ell\ll t/8$.

### 3.3 · Rank and edits

Draw $x$ as above, $m_0=2^{r-6}$ independent uniform $u_i$ in $U_0$, and $m_0$ independent uniform $v_j$ in $V_0$, with replacement. Consider the entries $S(x+u_i+v_j)$. A fixed entry is uniform in position on the data fiber. Two entries sharing a row have uniform first position and independent uniform difference in $V_0$, since translating a uniform $x$ by the sampled directions leaves it uniform. Likewise for columns. The expected number of ones isolated in both their row and their column is at least
\[
 m_0^2\left(0.9p-10(m_0-1)p^2\right).
\]
These ones index a permutation submatrix. Repeated sample indices are harmless, as sampling with repetitions cannot increase the rank of the original slice. The baseline on this grid has bit rank at most $k+2$ by expanding its polar cross term and its two local terms.

If the total edit density on $A$ is $\delta$, some eligible control fiber has density at most $2^{2\tau+1}\delta$. The choice can depend on the edits. Expected edited entries on its grid are at most $m_0^2 2^{2\tau+1}\delta$, counting repeats. Each costs at most one rank. For $2^{2\tau+1}\delta\le p/8$, taking expectations yields some original coset with edited rank at least
\[
 \tfrac12 m_0^2 p-(k+2)=2^{r-13}-(k+2)\ge 2^{r-14}
\]
for the choices below. The grid lies inside one coset even when $U,V$ themselves move the controls.

Take $r=\ell$ without edits. For the stated edit budget take $r=\min(\ell,w^2-4w-6+\lfloor\log_2 R\rfloor)$. Then $r\ge4D$, $r\gg w$ eventually and the edit inequality holds. This proves (1). The exponent depends on the **same** $R$ as the edit budget. A single test of density $2^{-\ell}$ could simply be erased at small $R$ for large $k$. That is why the selector implements every prefix length.

### 3.4 · Why the error parameter cannot simply be dropped

For this family there is an upper bound in the other direction. In particular the stronger demand of rank $2^{\Omega(k)}$ even after the **largest**, $R=1$, edit allowance is false for (2) at $k=\Theta(N)$.

Replace each zero test on a vector of equations by a zero test on $u=w^2+\lceil\log_2 R\rceil+2$ independent random linear combinations of those equations. Every nonzero vector passes with probability $2^{-u}$ and a zero vector always passes. For the word or a difference the expected disagreement on any specified flat is at most $2^{1-u}$, so a choice fits its edit allowance. There is no need to choose different combinations per point. The resulting function has binary degree at most $h+2u$ by expanding over the raw control settings and using the product of at most $u$ complemented quadratic equations. This also holds for its translates and differences. On **every** split its bit rank is at most $\sum_{i\le h+2u}\binom{k}{i}$ by expanding in row monomials. For $R=1$ this is $2^{O(w^3)}$. The adversary defeats the coupled rank and edit caps in full, with an exponential exact-rank bound. The stronger uniform rigidity objective remains open here.

This compression of a conjunction does not immediately hash a whole MC execution. For an input with one valid history out of $2^s$, summing over putative histories can charge up to $2^{s-u}$ spurious mass per input. The test in (2) has no auxiliary history to sum out.

### 3.5 · Interpretation for a query on fewer live bits

For a signed projection with affine image $A$, each preimage has the same size within the seed support. Apply (1) in intrinsic coordinates on $A$, including when $A$ is the base of a pinned-bit edge. If a query keeps redundant seed directions, they can give trivial rank splits. The statement uses live coordinates. In the full-dimensional neighbor case $A$ is a hyperplane and $d$ is the unit normal-coordinate shift. For codimension above $D$ the original enumeration clock already saves $\omega(\log N)$ bits for a polynomial-time-evaluable witness. Equation (1) does not require the given proof word to be a valid filling of the PCP. It rules out universal algorithms based on the proposed **coverage of arbitrary descriptions**. It says nothing against a semantic argument applying only to honest canonical fillings.

## 4 · Which changes of basis can actually be used?

### 4.1 · Fixing affine inputs versus fixing an execution

On an individual adaptive path, once previous products are affine on the current leaf one can fix an affine operand of the next gate, spending at most one independent equation. At depth $N-2k$ this guarantees at most $\max(0,s-N+2k)$ surviving products. For $s=N,2N,3N$ the bounds are $2k,N+2k,2N+2k$. Even $2k$ leaves no useful subexponential rank guarantee. At $k=\Theta(N/\log^2 N)$ or $k=\epsilon N$, (1) precludes a universal $o(k)$ bound on cross communication on a common split.

The operands chosen on different paths can be different parities. For $p=x_1x_2$, $q=(p+x_3)x_4$, fixing $x_1$ changes the next left mask between $x_3$ and $x_2+x_3$. Fixing both raw left masks $x_1,x_3$ leaves $q=x_2x_4$ on one fiber. A common cut can always freeze both raw masks of the first $\lfloor(N-2k)/2\rfloor$ products, or one each for input-only products. The adaptive one-per-gate count needs a separate argument to become a common cut. Guessing internal values as if they were additional free coordinates has a different defect. Already $p=0$ on two inputs has three solutions. A guessed path needs all its defining constraints or a sound verification of an alternative word.

Even the elementary rank estimate needs care. The one product $(a_1+b_1)(a_2+b_2)$ has rank four by its squarefree coefficient matrix. A safe estimate for $s'$ general surviving products is $2^{2s'+1}$ by communicating the two local contributions for each gate in order and a final bit to determine the output on one side. A deterministic protocol of cost $p$ gives at most $2^p$ rank-one rectangles (allow a local output on each leaf). If only $m_{\rm cross}$ gates require such exchanges and the remaining local computations really use only that side and shared history, the same estimate uses $m_{\rm cross}$. A one-bit protocol per cross gate needs a specified one-bit interface. Counting syntactically mixed products while letting later gates use unavailable values does not provide one. On our examples (1) forces $\Omega(k)$ such exchanges somewhere at zero error. At the 17B edit allowance it forces the logarithm of (1).

### 4.2 · A compatible adaptive replacement

17B §2 uses a **single** affine basis. An edge from $x$ to $x+\delta$ changes the slice index to $c+\delta_c$ in general. Even with a common slice direction, the two local coordinate systems might be related by a dense invertible map of $2k$ bits. For example replacing $a$ by $a+b$ already makes a formerly local row lookup use both variables. Two arbitrary affine decision trees can also have many intersecting translated leaves. Their description size alone does not pay for the intersections. Changing the dictionary of directions after guessing the circuit still has to preserve the same proof and every charged path.

There is a useful positive extension. Allow a **common** outer affine quotient with fibers of dimension $d_0$. On fiber $c$ supply a table on $e_c$ arbitrary affine summaries of the $d_0$ coordinates. They can be unrelated across all fibers. It suffices that for every verifier edge and fiber the stacked linear parts of the two summary maps have rank at most $d_0-g$, $g=\omega(\log N)$, with the same bound for singles. One may simply impose $2\max e_c\le d_0-g$. Reduce each summary to full row rank. For each edge and fixed $c$, intersect with the query flat, translate the other endpoint, and enumerate the joint affine image of the two summaries there. Every image point has equal multiplicity, found by elimination. Accumulate the exact signed count. Check all caps and dimensions on the guess. No representation hypotheses are needed for soundness, since a syntactically legal guess defines one common word.

The cost is $O^*(2^{N-d_0}2^{d_0-g})$, including reading tables and checking all pairs of fibers used by the polynomial edge list. Tables may be accessed by batched sort and merge as in 17B. Optional global exceptions of size $\le2^{N-w^2}$ cost $O^*(2^{N-w^2})$ using batched single lookups, deduplicating endpoints. This also works for an explicit adaptive partition into affine leaves, **provided** the intersections with shifted leaves are enumerated and the sum of $2^{\text{joint rank}}$ over nonempty intersections, the partition check, table sizes and enumeration all fit the clock. A checked parity tree ensures a partition but does not ensure that cost bound.

**Exact invariant for this extension.** For an uncorrected word with a fixed outer quotient, let
\[
 P_c=\{v:f_c(y+v)=f_c(y)\ \text{for all }y\}
\]
in the common fiber direction space. These are linear spaces. An affine summary suffices exactly when its kernel lies in $P_c$, since this says the value is constant on each summary fiber. Choose the quotient by $P_c$ for every $c$ simultaneously. For a pair $c,c'$ and a query intersection of direction $W$ in the fiber, the least possible joint rank of **full-fiber** summaries on that intersection is exactly
\[
 \dim W-\dim(W\cap P_c\cap P_{c'}).
\]
Indeed the kernel of the stacked map is the intersection of the kernels, and translation leaves periods unchanged. This single choice minimizes every edge cost at once. In particular one can replace the worst-rank cap by the sum of $2^{d_0-\dim P_c}$ over fibers plus the sum of the displayed joint image sizes (two to the displayed ranks) over all nonempty edge intersections, with polynomial slack for enumeration and syntax. A simulator need only check the billed ranks of the supplied maps, never their optimality. A word with exceptions uses the periods of its guessed uncorrected part. Checking only that each fiber has many periods can miss two transverse period spaces with zero intersection. This exact characterization is specific to separate full-fiber summaries. The XOR of two answers might itself have many additional periods.

For (2) fix the controls and one systematic bit per pair. The other $n/2$ bits are free. On this fiber the systematic products are affine, and **all** redundant products depend on only $\lambda$ additional linear forms of the free bits. Thus at most $\ell_{\max}+\lambda+1$ summaries suffice, counting a baseline form and the systematic contributions to the chosen equations. The stacked rank is at most twice this, well below $n/2$. This defeats the adversary itself. For a concrete flexible rank split choose one side inside the kernel of the summaries on each fiber. A different kernel can be used at the next fiber. This is precisely the freedom missing from a single common split.

| Extension | 1. Input | 2. Soundness | 3. Total cost | 4. Failure test |
|---|---|---|---|---|
| Joint summaries | One common word specified by an affine quotient and variable local tables | Exact edge counts on original query flats, shared exceptions | $O^*(2^{N-g}+2^{N-w^2})$ | Arbitrary changes of summaries and shifts pass if stacked ranks fit. Applies to (2). |
| Adaptive leaves | One checked tree, all translated intersections | Exact counts, disjoint coverage inherited from tree | Enumeration plus sum of image sizes plus tables | Two transverse partitions can have a singleton for every input. No universal saving follows from the tree height. |

## 5 · Influence, cuts and direction choice

For $I_t(F)$ use the bit mean of $\Delta_{e_t}F$. For $F(y,t)=t f(y)$ this is the ordinary acceptance fraction of $f$, at a cost of one additional product. The inverse-polynomial task therefore already includes general single-copy CAPP with one product of slack. In the syntax of [17B §1d](/home/futurepaul/dev/bitcoinmath-wt-seam17b/rhofloor/sketches/blueprints/seam_17b_williams_6n_codesign/SEAM_REPORT.md) use one guessed circuit, then the prescribed substituted edges. If the direction bit is pinned at the first endpoint, integrating it over both orientations gives the same XOR. The estimator must use the original projected seed distribution.

**Derivative accounting.** With $Y=LR$ one has $\Delta Y=L\Delta R+R\Delta L+\Delta L\Delta R$. Unaffected gates share their values. If the two differences are constants $\alpha,\beta$, then $\Delta Y=\alpha R+\beta L+\alpha\beta$ costs no new product given the old wires. It is affine in those wires. It need not be affine in the original inputs, as $Y=t(x_1x_2)$ shows. After the first affected product the differences can themselves be nonconstant. Sharing $p$ input-only products gives the familiar $2s-p$ upper bound on the duplicated calculation. A cheap first update does not imply a cheap total.

**What guessing can buy.** Suppose $g$ internal Boolean values make a residual formula easy on each assignment to them. For a sign $S_z(y)$ computed under that assignment and a vector $C_z(y)$ of its true local defining right sides, triangularity gives the identity
\[
 \mathbb E_y S(y)=2^{-g}\sum_{z,\alpha\in\mathbb F_2^g}
 (-1)^{\alpha\cdot z}\mathbb E_y S_z(y)(-1)^{\alpha\cdot C_z(y)} .
\]
All definitions must be evaluated consistently, even on incorrect assignments. For a pair include values from both uses unless actually shared. This simple implementation pays $4^g$ and needs individual errors $\le\epsilon 2^{-g}$ for final error $\epsilon$. A base algorithm saving $b_0$ bits at the necessary precision needs $b_0-2g=\omega(\log N)$ after other expenses. This accounting does not exclude joint transforms or sign cancellation. A small bottleneck in the propagation of $t$ alone gives no such algorithm, since $t f(y)$ has only one affected product.

**Low fan-in directions.** Even before using predecessors there need be no low-weight nonzero input difference. For example take $2N$ independent random affine masks for $N$ products. The probability that some nonzero shift affects fewer than $N/8$ masks is at most $2^N 2^{-2N(1-H_2(1/16))}=o(1)$, by the elementary binary entropy bound. Such a circuit could have quadratic output. Raw incidence alone therefore misses the issue in both directions. The stronger obstruction is (1) applied directly to the **computed derivative** in every direction. It also applies after an invertible affine reparameterization. For syntactic neighbor queries with a large image, an adaptive basis direction cannot force this bit-rank property. One could still exploit a different statistic.

**Verifier order.** The edge directions in the original compiler are fixed by routing and conditioning, independently of the guessed description. Choosing a different coordinate basis and transforming the circuit and the queries together preserves every pulled-back numerical function. Replacing the queries by unrelated low-influence directions changes the checked constraints. For example a truth table depending only on one coordinate has zero influence on every direction of a hyperplane and influence one on every direction outside it. Uniform random directions instead average to $2p(1-p)$ on the full cube, $p=\Pr[F=1]$, since $x,x+d$ then become independent. Neither number controls a prescribed edge on a projected image. A circuit-dependent routing scheme needs honest intermediate values for the same word and a paid soundness argument on every accepted guess. In particular a path confined to a proper direction space never connects two different cosets of that space.

**A positive control.** For the full cube all influences of (2) are $1/2+O(1/N)$. The baseline derivative is exactly balanced for a nonzero data shift by the nonsingular pairing of the systematic bits. For a pure control shift its bias is $\le 2^{-h/4}$ by §2.3. Changes to the baseline affect the derivative only when one endpoint has a valid label, of probability $O(P2^{-\tau})$ by the single-label estimate. For higher accuracy, even exact single or pair signs of (2) under arbitrary affine projections can be computed from its supplied tables. Enumerate the control assignments of both copies, solve their joint affine constraints, and on each nonempty fiber expand
\[
 (-1)^{[Q=0]}=1-2^{1-r}\sum_{a\in\mathbb F_2^r}(-1)^{a\cdot Q}.
\]
Use one for an inactive label. Every residual term is the sign of a quadratic in a basis of the fiber. Sum it by eliminating $ab+aU+bV+C$ to twice the sign of $C+UV$ on the remaining coordinates, or directly sum the final affine phase. This costs $O^*(2^{2h+2\ell_{\max}})$ with polynomial-bit integer arithmetic, including the outer aggregation. It uses the supplied model (or a checked template with arbitrary matrices, which still defines a word). No recovery from an unknown alternative circuit for the word is implied. The E-time construction of the particular good matrices need never run in the verifier.

| Method | 1. Available description | 2. Required guarantee | 3. Payment | 4. Limit |
|---|---|---|---|---|
| Difference cut | Guessed internal values for a triangular paired computation | All local equations, bit error $1/(8B)$ or better | $4^g$ times the residual cost at tighter precision | A single affected product already contains ordinary CAPP |
| Quadratic tests | Control maps and lists in (2) | Exact counts on all affine images | $O^*(2^{2h+2\ell_{\max}})$ from the description | All-direction rank obstruction coexists with easy estimation |
| Direction selection | One word and a putative new routing | Same completeness, gap and original seed weights | Include route construction and all charges | Changing directions can drop indispensable edges. No universal low-rank direction exists. |

## 6 · Grouped affine predictions

Here $m$ denotes a half-width. For $F:\mathbb F_2^m\to\mathbb F_2^m$ define
\[
 \alpha(F)=\max_{H,v}|\{a:F(a)=Ha+v\}|,\qquad
 g(F)=\text{minimum number of such sets covering the cube}.
\]
Any cover can be disjointified, and exceptional singletons are allowed, so this is exactly the fixed-table tariff count. Affine corrections to $F$ preserve both invariants. For the **scalar** phase $F(a)\cdot b$ the implementation here debits $m$ more products for the dot product. A small vector circuit alone and a small scalar witness have different budgets.

### 6.1 · A concrete $3N$ witness below the $m^2$ threshold

Take $m=14$, $N=28$ and $F(a)=a^3$ over $\mathbb F_2[X]/(X^{14}+X^5+1)$ in polynomial coordinates. Squaring and reduction are linear. To multiply two polynomials of degree less than 14, use their residues modulo every monic irreducible of degrees 1 through 4 and one of degree 5. There are $2,1,2,3,1$ selected moduli respectively, with total degree 27. Chinese remaindering on the result is a fixed binary linear map since the product has degree at most 26. The probe verifies coprimality via irreducibility, the 27-dimensional residue rank, and the product identity on all basis pairs.

The bills for degrees $1,2,3,4,5$ are $1,3,6,9,15$. For 3 and 5 compute the diagonal bit products and each product of two corresponding pair sums to recover the cross sums. For 2 and 4 use the three-product half split recursively. Thus the cube needs at most $2+3+12+27+15=59$ binary products. The phase costs at most **73**, below $3N=84$.

For $d\ne0$, $F(x+d)+F(x)=d x^2+d^2 x+d^3$ has fibers of size zero or two, since the linear part has kernel $\{0,d\}$. In any agreement set $S$ every pair with difference $d$ gives the same output difference $Hd$. Hence at most one unordered pair realizes each nonzero $d$. Therefore
\[
 \binom{|S|}{2}\le 2^{14}-1,\qquad |S|\le181<196,\qquad g(F)\ge91 .
\]
This answers the literal finite realization question. At general widths the same argument gives only $O(2^{m/2})$ rows, and this small multiplication bill is specific to the selected width. It gives no asymptotic polynomial group cap.

### 6.2 · What is provable at arbitrary widths

**Easy end.** A vector history with $s$ products admits a partition into at most $2^s$ affine groups by successively branching on an affine operand, simplifying on each leaf and extending the affine output there to the cube. This gives $\alpha(F)\ge2^{m-s}$. If $s\le m-\omega(\log m)$ the partition itself fits the tariff, with the tree generated and the lists enumerated within budget. This uses a vector presentation and its actual bill.

**Harder end.** At scalar budget $3N=6m$ there are quadratic vector tables with
\[
 \alpha(F)\le 2^{m/2+O(\sqrt m)},\qquad g(F)\ge 2^{m/2-O(\sqrt m)},
\]
and with **no affine 4-flat** inside any agreement set. Here is a direct simultaneous proof.

Take $5m$ independent products of two independent uniform linear forms and apply an independent uniform $m$-by-$5m$ binary output matrix $C$. Add the $m$ products for the dot phase. For any nonzero $d$, each product has at least one operand changing with probability $3/4$. The chance that fewer than $m$ products are active is at most $2^{5m}4^{-4m}=2^{-3m}$, by choosing $4m$ inactive positions. Conditional on the activation pattern, the linear parts of the active differences are independent uniform elements of $d^\perp$. For example if both operands change, their sum is uniform there. Use the first $m$ active rows. For $u=\lceil2\sqrt m\rceil$ the chance of nullity at least $u$ on the $(m-1)$-dimensional quotient is at most $4\cdot2^{u(m-1-u)-mu}$. Applying $C$ loses fewer than $u$ more ranks except with probability at most $4\cdot2^{-u^2}$ by the same subspace count on a fixed image of dimension at most $m$. Union over directions gives simultaneous rank $\ge m-1-2u$ with high probability. For an agreement of size $a$, count ordered pairs of different points by their difference. This gives $a(a-1)\le(2^m-1)2^{1+2u}$.

For any fixed 4-dimensional direction, each product supplies the six polar coefficients of the wedge of two independent uniform 4-bit forms. The probability that this vector lies in any specified hyperplane is at most $5/8$. Indeed the corresponding nonzero alternating test matrix has rank at least two, so the first form lands in its kernel with probability at most $1/4$ and otherwise the test is unbiased. Let $e$ be the dimension spanned by the $5m$ coefficient vectors. Conditional on these, the output polar vanishes with probability $2^{-me}$.
If $e\ge5$ this suffices by itself. For $1\le e\le4$ also charge $63(5/8)^{5m}$ for containment in some hyperplane. For $e=0$ a single wedge vanishes with probability $(3\cdot16-2)/256=46/256$. The sum
\[
 2^{4m}\left(2^{-5m}+63\cdot2^{-m}(5/8)^{5m}+(46/256)^{5m}\right)
\]
tends to zero. The polar condition is translation invariant, so the union over directions covers all affine 4-flats. An agreement containing such a flat would force its polar to vanish. Thus searching only for large affine **subspaces** as groups can fail drastically. The actual groups in 17D are arbitrary subsets.

**The missing scale.** For a fixed table let $\alpha_S$ be the largest agreement restricted to a nonempty subset $S$ of rows, and $P_*=\max_{S\ne\emptyset}|S|/\alpha_S$. Then
\[
 P_*\le g(F)\le 1+(\ln 2^m)P_*.
\]
The lower bound restricts a cover to $S$. For the upper bound repeatedly take a maximum agreement on the remainder. Each step removes at least a $1/P_*$ fraction, giving the estimate by geometric decay. In particular an obstruction to the clock up to polynomial factors is equivalent to a subset of at least $2^m/\operatorname{poly}(m)$ rows on which **all** affine agreements are polynomially bounded. This is more precise than requiring the whole cube to have small maximum agreement. Finding large agreements quickly when they exist is a further compiler expense. The exponential estimate above leaves a large gap to this hereditary condition.

Finally, the phase $l(a)+r(b)+F(a)\cdot b+a\cdot G(b)$ itself has bit rank at most $2m+2$. Given its tables, 17B's ungrouped binary inner-product count handles it. A bound on $g(F)$ cannot rule out this counting method, changing splits, new tables per term, or certificates of closeness in mean. Conversely (1) precludes even a **single** exact direct phase on a common useful balanced split, independent of how its rows are grouped.

| Test | 1. Object | 2. Acceptance | 3. Cost or count | 4. Scope |
|---|---|---|---|---|
| Field cube | Scalar phase on 28 bits | Exact table, every $H,v$ | 73 products, at least 91 groups | Literal $<m^2$ at $m=14$ |
| Random quadratic vector | Scalar phase at $6m$ products | Simultaneous derivative and flat bounds | At least $2^{m/2-O(\sqrt m)}$ groups | Exponential, still short of the tariff obstruction |
| Residual subsets | Fixed row table | Overlaps and exceptions allowed | Cover optimum within a linear factor of $P_*$ | Combinatorial criterion only. Search, re-splitting and multi-term compilation remain separate. |

## 7 · Finite checks and exit ledger

Run [the standard-library probe](probe_seam18b.py) in this directory.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -W error -B probe_seam18b.py)
~~~

The complete run exited 0 with no warnings (9.75 seconds user CPU). The finite tests check the component identities and small instances. The large-$N$ construction uses the proofs above, without extrapolating any measured rates.

**All affine splits.** For each syntactic product budget on six bits the probe uses one seeded triangular circuit with free affine masks, plus a separate 17B heap. It enumerates all 651 two-spaces and 1,395 three-spaces by echelon bases, keeping disjoint unordered pairs. There are 182,280 pairs at $k=2$ and 357,120 at $k=3$. Every coset is used. The rank columns minimize the **maximum** slice rank. The edit columns independently minimize total flips needed for the specified rank cap at $k=2$. These distances are exact by multi-source breadth-first search on the entire 16-bit matrix cube and addition over disjoint cosets.

| Products | Rank at $k=2$ | Edits to rank 1 | Edits to rank 2 | Rank at $k=3$ |
|---:|---:|---:|---:|---:|
| 3 | 1 | 0 | 0 | 1 |
| 6 | 1 | 0 | 0 | 2 |
| 9 | 2 | 5 | 0 | 4 |
| 12 | 2 | 5 | 0 | 4 |
| 18 | 2 | 6 | 0 | 4 |
| 3, heap | 1 | 0 | 0 | 1 |

**Grouping at $2m=10$.** The same five ratios are charged to a scalar phase, with five of the products reserved for the dot product. One fixed-seed vector draw per row, independent of the six-bit examples. These are exact optima **for the supplied tables**. They are neither extrema over the budget nor estimates of minimum MC.

| Ratio | Vector products | Largest agreement | Minimum groups |
|---:|---:|---:|---:|
| 0.5 | 0 | 32 | 1 |
| 1 | 5 | 13 | 4 |
| 1.5 | 10 | 10 | 4 |
| 2 | 15 | 11 | 4 |
| 3 | 25 | 11 | 4 |

A maximal agreement spans the domain, since one can extend an affine map freely at a point outside the span. The enumeration grows the graph of an affine map along the greedy independent basis of its agreement. A new match at a smaller point outside the old span would contradict greediness, so that branch is discarded. At full span the match mask is known. All maximal agreements occur this way. A three-bit comparison uses all 4,096 predictors. To certify minimum covers the search considers sets in nonincreasing order of original size. With $s$ rows left and $j$ sets available the next size must be at least $\lceil s/j\rceil$. It tries every qualifying choice until a cover is found, starting at the counting lower bound. It checks each returned group by comparing input and graph affine ranks. The probe prints the actual covers as masks. For the larger field example it checks all 16,383 nonzero linearized derivatives for rank 13.

**Other checks.** On a 12-coordinate example there were 4,093 shifts with no loss of derivative rank and three losing one. Sixty translated-space character sums check the rank identity. On ten control bits, the 3,069 nonzero character/shift tests gave polar ranks $4,6,8$ with frequencies $3,408,2658$ respectively. This toy draw falls below the asymptotic $h/2$ condition three times. The probe checks the distributions directly and uses the large-width argument only in the proof. There were 128 exact shifted quadratic sign computations against evaluation and 100 variable-summary comparisons over 2,992 image entries. Each summary case also checks the period-space formula against enumeration of all translations on the two full fibers. On 128 sampled grids each, the single tests yielded 405 isolated entries among 523 ones and the differences yielded 375 among 542. Rank after one, two and three sampled flips was checked against the isolation bound. Those grids are diagnostics at small parameters. The actual robustness proof counts arbitrary edits.

| Exit item | Result |
|---|---|
| 1. Model | A single E-constructible family in every fixed budget above $N/2$. The lower side of the infimum follows from the raw kernel. Endpoint equality is open. |
| 2. Acceptance | The obstruction addresses all common bases and all nonzero differences with the **coupled** 17B edit bound. Exact algorithms on the example preserve all projected means. |
| 3. Clock | A new sufficient joint-image bound pays for varying summaries. No coverage or general estimator for $3N$ or $N\log N$ is proved. |
| 4. Adversary | Even adaptive choice of direction and low-codimension pinning do not restore the common split. Independent summaries beat this example. The fixed-table grouping obstruction at unbounded widths still falls short of the full tariff. |

**Recommendation.** Retire universal common-basis coverage, including its application to a circuit-dependent derivative. Test a joint bound on information needed across shifted slices, or a method that estimates the signed mean directly. Keep separate the question of whether the canonical honest word has special structure, and the stronger request for exponential rank after an edit budget independent of the target rank.
