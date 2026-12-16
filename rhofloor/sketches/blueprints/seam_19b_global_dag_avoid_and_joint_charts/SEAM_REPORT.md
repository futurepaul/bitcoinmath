# Seam 19B · Global avoidance and the common flat

## Verdicts

* **ESCALATE for truth tables.** The list-distinctness volume lower bound gives a deterministic table avoiding every supplied binary DAG of size $o(\ell(\log\ell)^\sigma)$ for some $\sigma>0$. This direct application of an external result goes through the row obstruction of 18C. The stronger $\sqrt{\log\ell}$ version uses the separate 17D/18A clock argument. Neither needs to inspect the program.
* **MUTATE for ordinary AVOID.** The linear threshold quoted in the question belongs to a different problem. For ordinary stretch one I give a global affine restriction algorithm, including instances with linearly many nonlinear reveals, dense masks and an unrestricted polynomial DAG behind them. I give exact accounting for free, consistent and adaptive cuts. I do not obtain polynomial time for all linear-size generators.
* **KILL fractional stretch for the 18D decoder with its guarantee.** The additive optimum is $\Theta(A)$ on those key coordinates. A fixed flat and a single constant predictor suffice for the upper bound on savings. A shorter legal subfamily reduces the required output length to $\Theta(AN)$ for a single stretch-one call. It does not give a deterministic selector.
* **KILL separate balance and coverage even at the original radius and constant degree for general bases.** Section 6 keeps every unlabelled projection covered while a degree-12 change to the labels defeats both groups on a common flat. The two-coefficient question has a different obstruction.
* **KILL small bias as a sufficient condition for the charts.** In a polynomial basis, even superpolynomially small bias of the coefficient law and exactly uniform raw images at each point of a particular flat can coexist with almost certain failure on that flat. Polynomial lists of nearly optimal bias for their length miss it altogether, after repair and for any labeling. There is also a counting obstruction to exact conditional expectations, and a support lower bound for the second moment.
* **ESCALATE a finite, uniform fallback above $7N/3$.** A direct directional polynomial using a block indexed by a restricted sum gives an even involution with $T_{\rm clean}\ge 5N/2-O(N^{4/5})$. The explicit bound is **78,366,947 at $N=33,358,410$**. This is a separate route. [17D §1.3](/home/futurepaul/dev/bitcoinmath-wt-seam17d/rhofloor/sketches/blueprints/seam_17d_cross_track_locksmith/SEAM_REPORT.md) already gets the stronger logarithmic loss via Li–Zhong. **MUTATE** the $2.5458156N$ task. The joint deterministic construction and any uniform improvement over $2.5N$ remain open here.

These are paper arguments with [finite checks](probe_seam19b.py). No priority claim, new general circuit lower bound or separation of P and NP is asserted. In particular the external list bound is an imported preprint result.

## 1. Two different quantifier orders

The read-only starting points are [18C §§1–5](/home/futurepaul/dev/bitcoinmath-wt-seam18c/rhofloor/sketches/blueprints/seam_18c_whitebox_formula_dag_avoid/SEAM_REPORT.md) and [18D §§3–4,6–8](/home/futurepaul/dev/bitcoinmath-wt-seam18d/rhofloor/sketches/blueprints/seam_18d_polykey_derandomization/SEAM_REPORT.md). In the report on disk the chart condition is in **§7.2**, with labels in §6. Logs are binary. Charge fan-in-two gates, count wires with multiplicity, allow complements. In MC only AND is charged and all binary affine forms are free.

| Interface | Input | Required exclusion | Polynomial budget |
|---|---|---|---|
| Table | One cone $E(w,x)$, public length $\ell$, private length $s$ | $T\ne(E(w,x))_{x\in\{0,1\}^{\ell}}$ for every single $w$ | $\operatorname{poly}(2^\ell,\lvert E\rvert)$ |
| Ordinary | $C:\{0,1\}^n\to\{0,1\}^m$, $m>n$ | $y\ne C(x)$ for every seed $x$ | $\operatorname{poly}(S+n+m)$ |
| Matching | One uniform ordinary generator with $m=L$ and $n=L-1$ | A hole gives one common key on $N$ wires | $\operatorname{poly}(N)$ for a fixed budget exponent |
| Charts | Uniform choices depending on $N$ alone | Two groups must each hit every required affine flat | Generation, rank, unrank and both permutation directions in $\operatorname{poly}(N)$ |

For ordinary AVOID the question's $\ell$ is $n$. Even locality three at $m=n+1$ has $S=O(n)$ by direct truth tables. Enumerating $2^n$ seeds is exponential there. For context see [Range Avoidance and Remote Point, Theorems 1.4, 1.14 and Table 1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/html/LIPIcs.ITCS.2026.79/LIPIcs.ITCS.2026.79.html) for the implications at locality four and exponential algorithms at small stretch. Conversely, the $O(\ell+t)$ programmable interpolator of 18C outputs **one** bit per row. Unrolling it on all rows changes the length, description and size. One cannot use its obstruction to dismiss an algorithm on ordinary generators.

### 1.1 Global separation through the table barrier

Use [the volume of list distinctness, Theorem 2.2](https://github.com/openai/math/blob/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/obstruction.tex#L40-L55), over $\mathbb F_2$, batch one. See also [Weis's Boolean transfer](https://github.com/danielweis/list-distinctness-circuits). Let $w_0$ be largest with $b=2w_0\,2^{w_0}\le\ell$. Set the row value to the distinctness indicator on the first $b$ bits interpreted as $2^{w_0}$ records, each of width $2w_0$. Compute it by pairwise comparisons. Then $b=\Theta(\ell)$, $w_0=\Theta(\log\ell)$, and table generation is uniform in $2^\ell\operatorname{poly}(\ell)$ time.

If a single description works, fix it and the padding. Pin the output to one. Replace gates by ternary consistency indicators and multiple uses by binary equality trees. There are $O(S+\ell)$ tables and wires since uses are counted at receiving ports. Include one unary all-ones table on each unused exterior bit. Each accepted input has exactly one valid internal assignment. Summing products over internal bits computes the required tensor. Its volume must exceed $b w_0^\sigma$ for an absolute $\sigma>0$. This proves avoidance even for all $S<c\ell(\log\ell)^\sigma$ with a sufficiently small constant $c$, and in particular for $S=O(\ell\log\log\ell)$. No effective estimate of $\sigma$ is needed for the latter. The same threshold applies to any certified upper bound on the **specialized** cone size, with private-only logic arbitrarily large. This counts all the XORs.

For a stronger input one can take the two-mode language of [17D §4.4](/home/futurepaul/dev/bitcoinmath-wt-seam17d/rhofloor/sketches/blueprints/seam_17d_cross_track_locksmith/SEAM_REPORT.md#L287) with the [18A §2 audit](/home/futurepaul/dev/bitcoinmath-wt-seam18a/rhofloor/sketches/blueprints/seam_18a_ports_clockgap_and_matrices/SEAM_REPORT.md). Its claimed all-length charged lower bound $\Omega(\ell\sqrt{\log\ell})$ and time $2^{O(\sqrt\ell)}$ plug into exactly the same specialization. This version inherits the clock adaptation including its private-job bound. The first proof is independent of it. The ports-only MC consequence of 18A is conditional. An unrestricted MC conclusion cannot drop the affine wiring charge.

The global table is also safe against any attempted programming of polynomially many rows by the **same** small evaluator if those rows include a sufficiently hard whole subcube. The volume proof needs that subcube's full table. The arbitrary-row saturation witness of 18C has $2^t$ possibilities on $t$ rows and can coexist with the exclusion of our complete table.

### 1.2 Full basis and low-degree tests

The actual Andreev target of 18C has an upper bound over the full basis. With $a$ address bits, $M=2^a$ data bits and address block width $b$, take the balanced data multiplexer. Each data leaf occurs once, each of the $M-1$ internal nodes uses two fresh parity formulas of $b$ leaves to implement its control. This is
$$
 M+2b(M-1)=O(\ell^2/\log\ell)
$$
for the parameters there. In a DAG one parity per block suffices, giving $O(\ell)$ gates. A fixed number of such tests combined by a binary tree on comparable parameters still fits the formula order. The explicit upper bound kills **that proposed target**, even with all data slices tested simultaneously. The programmable single-flat tree says nothing comparable about all other global targets. Disjoint-block log-subfunction accounting gives at most $\sum_B\min(2^{|B|},\ell-|B|)=O(\ell^2/\log\ell)$ by splitting at $|B|=\lfloor\log\ell\rfloor$. I obtain no unrestricted improvement for full-basis formulas. For a certified bound on XOR depth or weighted unrolling the 18C De Morgan transfer still applies.

Other tests need their quantifiers too.

* For an evaluator of specialized Boolean degree below $\ell$, the top monomial avoids it. The same is true if every $w$-specialization has fewer than $\ell-1$ ANDs. Expanding a term backwards adds at most one factor per AND by idempotence. A single AND tree of $\ell-1$ gates attains full degree.
* On the table problem the directional proof in §5 also works for all specialized MC $<1.5\ell-O(\ell^{4/5})$, at arbitrary charged size. A quadratic phase $\sum x_{2i}x_{2i+1}$ on even $\ell$ has every normalized Walsh coefficient of magnitude $2^{-\ell/2}$ by the product of the two-bit sums. Small Walsh coefficients alone are compatible with $\ell/2$ products.
* For ordinary outputs of bounded degree $d$, expand the compositions of all squarefree output monomials through fixed degree $j$. More than $\sum_{i\le dj}\binom ni$ such columns guarantee an annihilator by binary elimination, if the ANFs are supplied or can be computed at polynomial cost. Under a semantic degree promise, evaluations on weight $\le dj$ and subset inversion suffice. A nonzero multilinear annihilator is one somewhere on the weight-$\le j$ ball. For $m=O(n)$ and $d\ge2$ the displayed dimension comparison fails asymptotically at every fixed $j>0$. Approximate polynomial representations (including probabilistic polynomials) require a separate all-seeds error bound. One bad seed can hit the proposed output. The maps $x\mapsto(x,0)$ and $x\mapsto(x,[x=0])$ differ on just that one seed, and $(0,1)$ changes status. No approximate-degree impossibility in other regimes follows.

## 2. Ordinary AVOID and the exact frontier bill

### 2.1 Valiant cuts

Suppose the depth is $\le c\log S$. The [Valiant graph lemma and application in Lokam, Lemma 2.2](https://www.cs.toronto.edu/~toni/Courses/CommComplexity/Papers/lokam-book.pdf#page=16) give, for fixed $\epsilon>0$, $k=O_{c,\epsilon}(S/\log\log S)$ wire deletions leaving depth $\le\epsilon\log S$ (rounding can be absorbed). One direct construction labels vertices by longest-path height in binary. Assign each edge to the most significant bit where the height increases in lexicographic comparison. Remove a least populated class. Deleting that bit from every label leaves labels strictly increasing along remaining edges. Iterate a constant number of times to reduce the height range by the desired factor, recomputing heights or compressing the bit strings. Use the $O(S)$ incoming gate wires, and read output nodes directly. This is constructive for arbitrary Boolean gates. It implies locality at most $2^{\epsilon\log S}=S^\epsilon$ in the remaining sources. It does not give linear combinations unless the gates are linear.

Merge repeated cut tails. Let $k$ now count the distinct exposed values $z$. Cutting a wire means replacing its use by its named bit. Include a residual circuit for each cut **tail**, with earlier cut values substituted, whenever consistency is required. Write $F(x,z)$ for the residual outputs. The following are different algorithms.

| Operation | Correct bound | When it buys anything |
|---|---|---|
| List every $F(x,z)$ with $a$ live raw sources | $2^{a+k}$ trials | Guaranteed hole by counting iff $a+k<m$. Trial exponent improves on $n$ iff $a+k<n$. Polynomial trials iff $a+k=O(\log(S+n+m))$ |
| For each $z$ list an affine flat of image dimension $r_z$ implicitly | $\sum_z2^{r_z}$ total mass, $2^k$ rank computations per prefix | Sufficient mass $<2^m$. Polynomial if $k=O(\log(S+n+m))$ and the charts are available |
| Consistency and residual prefix constraints of elimination width $b_*$ after pinning | $2^{k+b_*+O(1)}\operatorname{poly}(S+n+m)$ | No extra stretch. Improved exponent at $k+b_*<n$, polynomial when the sum is logarithmic |

In the second line the flat must contain all relevant outputs of its branch. Count multiplicities. For each candidate next output bit, evaluate the mass of the corresponding prefix by elimination in each flat. Take the lighter child. Integer mass below one at the end is zero. This works even for overlapping supersets. If all branches have the same linear part, project away that part and work in its quotient. For entirely affine $F$ a single rank test on the combined matrix is enough. Conversely $m\le a+k$ permits an onto free superset by projecting independent inputs. For $m=n+1$ one cut already ruins the guarantee when $a=n$. Copy the parity of all $n$ inputs to the last output while passing the inputs through. Its cut bit, treated as free, fills the entire cube. A hole per branch does not imply that any chosen hole works for the union.

For the third line, use the primal graph on raw inputs with one clique per support of a cut check or residual output. For a supplied variable elimination order, $b_*$ is the maximum remaining neighbor count when those neighbors are joined on removal. Use factors imposing the checks and the requested prefix. Multiply all incident factors, sum over the removed bit and retain the resulting table over its remaining neighbors. Counts have polynomial bit length. Consistent assignments have total mass $2^n$ because every input has one correct trace. Prefix minimization now works at **every** positive stretch. For independent residual pieces of size at most $b$, use $b_*\le b-1$. For affine checks and residuals, count by rank with no width restriction. For adaptive disjoint branches use the sum of their individual costs, counting the search tree as well.

A useful explicit comparison follows even without a width finder. For maximum support $q_0$ the graph has at most $(m+k)\binom{q_0}2$ edges. Retain an independent set of at least
$$
 u=\left\lceil\frac{n^2}{n+(m+k)q_0(q_0-1)}\right\rceil
$$
vertices, by the random ordering bound $\sum_i1/(1+\deg i)$ and conditional expectations (select vertices earlier than all their neighbors). Enumerate the other bits and pins. Every check is now constant or unary. Prefix minimization costs $\operatorname{poly}(S+n+m)\,2^{n-u+k}$. The exact saving in this exponent is $u-k$, or more if a larger independent set is found. At $m=\Theta(n)$, constant locality and $k=o(n)$ give an exponential improvement, still generally exponential time. At $q_0=S^\epsilon$, even $S=\Theta(n)$ only guarantees $u$ of order $1+n^{1-2\epsilon}$ from this estimate, much smaller than the cut allowance.

Consequently the Valiant bound guarantees $k=o(n)$ for $S=o(n\log\log n)$ in the usual polynomial range. With all $n$ inputs live, the free count needs $k<m-n$. At doubling $k<n$ is enough for that count, at stretch one it requires zero. At $m=n^c$ with $c>1$, $S=o(m\log\log m)$ suffices for the free count. None of these inequalities alone makes a listing polynomial. The Valiant upper bound by itself gives a polynomial number of pin branches only at $S/\log\log S=O(\log(S+n+m))$. Actual cuts can be much better. If the **free** residual is constant-local, standard local AVOID algorithms can replace listing, e.g. locality two at $m>a+k$, or for fixed locality $q_0\ge3$ the large-stretch ranges in [ITCS 2026, Table 1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/html/LIPIcs.ITCS.2026.79.html). These algorithms cannot be invoked with growing locality by hiding a parameter-dependent exponent.

Locality does not force small width. In $n$ supports include $i$ and 32 independent uniform coordinates for each $i$. For disjoint sets $A,B$ of size at least $n/4$ the probability of no edge between them is at most $\exp(-32n/16)$, so a union bound over $3^n$ choices gives simultaneous edges. A sublinear-width elimination order would give a tree decomposition with sublinear bags (attach each eliminated bag to the bag of its earliest later neighbor). A weighted centroid bag separates components of size at most $n/2$, by assigning each vertex to one bag containing it. With the bag deleted and $n$ large one can group components into two sets of size at least $n/4$. If one component already has that size use it, otherwise accumulate until reaching it. This contradicts the edge property. Arbitrary functions depending on all the indicated positions give constant depth and $O(n)$ gates, with one more output allowed. This witness concerns width, independent of whether another method finds an easy hole.

For **tables** the same cut has a different bill. A private-dependent tail that depends on public inputs need not have a single value across rows. A free replay on rows $X$ pays one bit per distinct argument per tail, $\sum_i|\pi_{U_i}X|$ for original support $U_i$. On the entire cube that is $\sum_i2^{|U_i|}$, and $O(\ell)$ suffices for enumeration when below the row count. Depth reduction bounds supports **between** cuts, not original supports. A cut on the parity of all public inputs already forbids replacing a whole table by one guessed bit. Correlations can be used with exact replay.

### 2.2 Adaptive global linear measurements at stretch one

Here is a sufficient algorithm which also handles non-affine tails. Maintain an affine set $V$ of possible seeds, and independent linear conditions on the target $y$ chosen so far. Maintain $d=\dim V$ and $p$ remaining target dimensions. Initially $(d,p)=(n,m)$. An output mask independent of previous masks can be set either way. On $V$ suppose its value is one of the following.

1. A constant. Set it the opposite way and finish.
2. A nonconstant affine form. Choose a bit, restrict to the corresponding hyperplane and change $(d,p)$ to $(d-1,p-1)$.
3. A function of two independent affine forms with exactly one exceptional input pair. Force the exceptional value and restrict to that pair. This changes $(d,p)$ to $(d-2,p-1)$.

The fiber is exact in each step. At dependent operands reduce the two-input truth table first. The slack $p-d$ never decreases. At $d=O(\log(S+n+m))$, enumerate the residual seeds, solve the target equations for an affine parametrization and take a missing completion. Thus any supplied sequence exposing enough such masks suffices. No bound on the other output logic is needed. For genuinely free frontier pins start with $d=n+k$ instead, or $a+k$ with only $a$ live raw sources. After $j$ steps including $e$ exceptional ones the bill is exactly
$$
 d=a+k-j-e,\qquad p=m-j,\qquad p-d=m-a-k+e.
$$
A contradiction always wins. Otherwise $e\ge a+k-m+1$ restores positive counting slack, and $d=O(\log(S+n+m))$ gives polynomial work. At stretch one with $a=n$, $k$ exceptional hits suffice to pay for $k$ arbitrary pins. This can tolerate a **linear** frontier without ever branching on its values.

There is a polynomial white-box discovery rule. Normalize to an AND history with affine wires. Under the current affine restriction propagate constants and affine functions. Mark each unresolved product by a separate formal bit, sharing all its uses. For the first unresolved product with two independent affine operands, solve linear equations on the output masks to cancel all other unresolved bits, set this coefficient to one and require the raw linear part to be in the span of its two operands. The four choices for the latter produce a product plus an affine offset in the same two variables, always exceptional on one pair. Test independence of the mask by elimination on the affine solution set. Also test for any independent mask killing all unresolved bits. One may test every eligible gate. Recompute after each step. This certifies all successes without solving semantic equivalence. A failed search is inconclusive.

In particular this works after an arbitrary invertible linear output mixing of successive products whose operands are arbitrary affine forms of inputs and earlier revealed products, with affine offsets using only earlier revealed outputs and the current two forms. Allow the remaining outputs to be completely arbitrary if the first part reduces the dimension enough. For the simple independent-pair case on $n=2r$ inputs, $r$ masked products of disjoint pairs already force a singleton. The remaining $r+1$ outputs can contain a polynomial-size shared DAG, even a scalar of superlinear MC chosen by counting on $O(\log n)$ bits and implemented by a polynomial table. The proof is insensitive to the size of this part. The sufficient property without a supplied mask order is success of the syntactic procedure, with no claim that arbitrary mixing is recognizable if the mixing is hidden behind nonlinear identities.

**Separation from row enumeration.** With input $(a,b)$ of $r$ bits each, output an invertible mixing of $(b,(a_i b_i)_i,v)$ with $v$ arbitrary vanishing at $a=0$. The image contains an $r$-space. Choose it with dual distance $\Omega(r)$ by a random generator and the union bound $\sum_{i\le\delta(2r+1)}\binom{2r+1}i2^{-r}<1-o(1)$ for small $\delta$ (also require full row rank). Extend its basis to the mixing matrix. Every projection to fewer than the dual distance positions is full, and every larger projection has exponentially many words. The global masks still work. The finite probe uses $r=6$ and a distance-four witness. A scalar output $ab+c$ on three independent forms defeats the exceptional-pair step, since both fibers have size four. There is no blanket conclusion from MC $O(n)$ here.

A separate useful MC test writes $C(x)=Ax+Bz(x)+c$ where $z$ lists $t$ ANDs. If $b=\operatorname{rank}B<m-n$, the combined matrix has a missing affine coordinate. Otherwise quotient by $\operatorname{im}B$. Either there is already a missing quotient value or one quotient fiber has dimension $n-m+b$. Fix it, leaving $b$ target dimensions. Enumeration works whenever $b\le m-n+O(\log(S+n+m))$. In particular at doubling this allows $t\le n+O(\log n)$ for polynomial size. At polynomial stretch it permits superlinear $t$. At stretch one this argument alone only guarantees logarithmic $t$.

**Ledger.** The free case enlarges the domain and pays in slack. Consistent pins preserve the input count and pay in time. The force-and-replay algorithm pays by the actual drop in seed dimension. All operate on the supplied outputs and return a single word. Neither separate branch holes, a depth estimate alone, nor one specialized truth table solves general ordinary AVOID.

## 3. What is inside the matching decoder

Use 18D's parameters
$$
 b_N(s)=s(2N+s+1)+N+s+1,\quad A=b_N(s)+b_N(N)+1,\quad
 d=\lceil\log(32A)\rceil,\quad l=\max(128A,4096N^2)
$$
for $s\ge N$ a fixed polynomial. Here $A=\Theta(s^2)$. Write $Q$ for the binary field width used per coefficient, $Q=\Theta(N)$. The free length of 18D §3.1 is $L=(2A+3)lQ=\Theta(A^2N)$. The all-swapping involution is $P=W^{-1}G^{-1}F^{-1}\tau FGW$, where $G$ updates the right, $F$ updates the left and $\tau$ toggles a fixed right bit $e$. The notation uses the same letter for the polynomial and its shear.

### 3.1 A lower bound on the number of genuinely failing keys

**Claim.** Even the exact requirement of high MC for one scalar on one fixed $d$-flat forces any covering decoder with these output coordinates to have additive stretch $\le 2^d+1$. For the actual 18D list guarantee, the bound is $\le16A+1$.

Use $T=2^d$ or $T=16A$ fixed distinct marks on this flat, and the first output bit as mask. We count keys for which this bit is identically zero there. All probabilities below refer to independent uniform coefficient bits in the actual restricted family. All errors $O(T^2 2^{-\lfloor N/2\rfloor})$ tend to zero.

1. Condition on $W$ up to its last left update. For each pair of marks, equal right halves imply distinct resulting left halves. Distinct controls give two independent left pads. Hence the updated left halves $a_i$ are distinct except with probability $O(T^2 2^{-\lfloor N/2\rfloor})$. Fix such a $W$ and write $(a_i,t_i)=W(x_i)$.
2. Expose $r_i=t_i+G(a_i)$. They are independent uniforms. With probability $1-O(T^2 2^{-\lfloor N/2\rfloor})$ all $r_i,r_i+e$ are distinct. Then $u_i=a_i+F(r_i)+F(r_i+e)$ are independent uniforms. For distinct $u_i$ outside $\{a_j\}$, the unseen values $G(u_i)$ are independent uniforms given the previous transcript. The $u_i$ depend only on $F$ and the exposed $G$ values. Vandermonde works since $2T\le l$.
3. Thus for each eligible ordered tuple of pairs $(u_i,v_i)$, $v_i=r_i+e+G(u_i)$, the conditional mass given $W,r$ is exactly $2^{-NT}$. Before eligibility, imagine independent uniform pairs. The membership $W^{-1}(u_i,v_i)_1=0$ for all $i$ has probability $2^{-T}$. **Condition on this rare event first.** The pairs now independently sample a half set, where each specified left half has probability at most $2^{1-\lfloor N/2\rfloor}$. Eligibility still holds with probability $1-O(T^2 2^{-\lfloor N/2\rfloor})$. Subtracting the unconditional collision probability from $2^{-T}$ would have been invalid.

This gives at least $(1-o(1))2^{L-T}$ failing keys. The zero predictor costs no ANDs. Since a generator of input length $L-r$ has at most $2^{L-r}$ outputs the claim follows. Together with 18D's lossless decoder the optimum **order** for the stated list guarantee is $\Theta(A)$. In particular no change to Gaussian elimination, pair ranking, checks on malformed descriptions or handling unused input bits can achieve $\Omega(L)$ additive savings at this interface. The same count applies to any subfamily retaining the distinct-left property with constant probability and the stated fresh $G,F$ randomness. Local failure alone need not violate global separation.

### 3.2 Shorten the output of a single call

There is no reason to charge a guessed AND program on an early-collision branch. Here is a concrete change to the allowed 17A subfamily. Write $H=\lceil64(d+1)\rceil$, and use just the next odd number $\ge H$ of alternating preliminary shears, starting and ending left. Use degree below $2H$ in each preliminary shear. Keep $G,F$ as before. Set all discarded coefficients and layers to zero in 17A, choosing the required left/right updates from distinct triples. The new free length is
$$
 L'=Q(2l+O(H^2))=\Theta(AN).
$$

Use the 18D mark rules on $16A$ marks. Until the first entirely successful update, record one colliding pair at each unsuccessful update. Its controls differ. After success, track the distinct-control representatives and record every loss against its representative. Stop this record branch as soon as $H$ preliminary records have accrued, including in the middle of a layer.

* On that branch transmit just the type of list, its one or two embeddings and the $H$ records, plus unpivoted bits. The descriptions cost $\le 2N(d+1)+O(H\log A)$ bits. Each record saves $\ge\lfloor N/2\rfloor$ bits before this cost. In a layer with distinct controls the recorded edges are stars, with every victim fresh, so the difference equations are independent. At most $2H$ evaluations in that layer are needed. Decode previous keys first. The mark indices themselves specify which equations to use. No missing suffix of records needs to be inferred. The net saving is $\Omega(N\log A)$.
* Otherwise some update succeeded and at most $H-1$ marks were lost afterwards. Send $W$ literally and recompute the surviving marks. At $G$ retain the first representative modulo $e$ and at $F$ remove old left halves and repeated new ones as in 18D. If there are $\lceil16A/N\rceil$ or more **additional** records, compress those records in layer order, costing $O((A/N+1)\log A)$ bits in addition to the embeddings. Each still saves at least $\lfloor N/2\rfloor$ bits. At $G$ one case bit accounts for the possible difference $e$. At $F$ one case bit distinguishes an old left half from an earlier new one. Decode $G$ completely before this $F$ record step.
* Otherwise send the header including the AND program, $G(a_i)$ and the surviving $F(r_i)$ as in 18D §3.3. Send the list of fewer than $\lceil16A/N\rceil$ losses at $F$ and the ranked error list of at most $\lfloor A/4\rfloor$ tests. The former costs $o(A)$, the latter $<2A$ bits up to rounding. The header is $<2A$. The total number lost is $O(\log A+A/N)=o(A)$. In the opposite-label test store each surviving correct pair unordered for $\ge7A$ pairs, ordered by evaluating the supplied predictor after $W^{-1}$. For the mask test omit one bit of each correct surviving image, recovering it from the predictor on the input. Other images are raw. These descriptions replace an equal number of raw evaluation bits before the savings, since each surviving pair $(u_i,v_i)$ specifies one new evaluation each of $F,G$. Complete their keys by the unpivoted bits after recovering the controls. This saves $\Omega(A)$ overall.

All branches have polynomial syntax, deterministic forward reconstruction and spare bits for padding. Return a fixed word on invalid input. One ordinary instance thus suffices with additive stretch $\Omega(N\log A)$ at length $L'$, including stretch one by ignoring further inputs. This is a reduction in free length by order $A$, with a weaker minimum additive saving. It retains 18D's two conclusions, including $T_{\rm clean}\ge s+2N-1-d$. It does not change the algorithmic class of the selector.

### 3.3 What the white box buys and what the oracle buys

18D specifies a family of unrollings, without a canonical Boolean netlist. Several distinctions are consequential.

* At **fixed** controls, shear evaluations and completion from a fixed full-rank coordinate chart are affine. Across the circuit the controls are values computed from earlier keys. Gaussian pivots, eligibility, errors, variable-length parsing and the unordered rank $\binom y2+x$ (integer order $x<y$) all respond to the description. The rank fits in $2N-1$ bits and is inverted by integer comparisons. The $W$ key on the late branch passes through literally, leaving a natural fiber on $G,F$, but the early branches may change $W$. Passing an easy prefix does not avoid the decoder.
* Even a single free field term $c x^j$ at variable controls has Boolean degree at most $1+\mathrm{wt}(j)$ by Frobenius linearity. That estimate composes multiplicatively through layers, and it says nothing about the control tests. A naive evaluation of $W$ on $16A$ marks already loops over $\Theta(A^3)$ field terms for the original widths. A schoolbook variable multiplication uses $O(N^2)$ binary products, and Gaussian completion on $O(AN)$ unknowns has a cubic elementary elimination implementation. These are implementation costs. They prove neither low semantic MC relative to $L$ nor a lower bound on optimal implementation.
* The late branch executes a supplied $s$-product program. Before output validation its interpreter can evaluate any such circuit on supplied words, including polynomial-time computations with sufficient padding. It cannot by this observation alone force a hole finder to output a preimage or a hole of an unrelated circuit. Even a constant-output function can contain an arbitrary internal computation. In particular the syntactic tests of §2 have no guaranteed success on this decoder.

For the precise reverse reduction, take **any** hole algorithm for the specified family, or a selector with the local guarantee for one mask. Restrict to the first $d$ input coordinates, the rest zero. This gives in the same class a table of length $2^d=\operatorname{poly}(N)$ requiring $>s$ charged gates, because each binary gate costs at most one AND and the flat has an affine left inverse. For a general input circuit of description size $M_0$, iterate its stretch-one map on the first $u$ bits $u$ times, retaining emitted suffixes, to get doubling. Prescribe a complete depth-$d$ leaf array of $u$-bit strings with first bits equal to that table, other bits zero. A generating root would compute the table by following one address path with $O(d(M_0^2+M_0))$ gates. Take $N$ a sufficiently large polynomial in $M_0$. Now work backwards, finding preimages for child pairs by NP prefix searches. Some step must fail, giving a doubling hole. Resolve that hole back through the stretch-one iterations by the same searches. All calls and array sizes are polynomial.

The **inversion steps** are the oracle use. Even asking if a specified target is attained by an arbitrary stretch-one circuit includes satisfiability by outputting a formula value and zeros. The argument gives the $\mathrm{FP}^{\mathrm{NP}}$ equivalence, also for the shortened family, without an oracle-free equivalence. A P selector would still give exponential circuit hardness in E by taking $N=2^{\lfloor m_0/(3a)\rfloor}$ at length $m_0$, $s=N^a$, and padding the $d$-bit table. None of this needs a claim of exact universality of the decoder output map.

**Ledger.** The count is on the original free bits and uses a genuine local failure. The new reduction shrinks the specified key space by fixing legal coefficients. It covers every failure of both lists and retains one key for all inputs. The unrolled decoder is polynomial, and the reverse reduction has polynomially many NP searches. There is no deterministic solution of either family here.

## 4. The joint chart problem

Use 18D's actual notation
$$
 b=\lceil\log(64N^2)\rceil,\quad q=2^b,\quad M=N-b,\quad
 B_M(w)=\sum_{j=0}^w\binom Mj,\quad D=65536.
$$
Let $w$ be least with $B_M(w)\ge 2^{N-w}$, $r=w+bD$, $d_*=r+1$, and $p_*=N-d_*$. The standard entropy estimate gives $w=\rho_0N+O(\log N)$, where $h_2(\rho_0)=1-\rho_0$, $\rho_0\simeq.2270922$. Here and in the chart obstructions the asymptotic statements allow any fixed $D$ with the indicated balance. Its large numerical value matters for crossover.

On $(u,y)$ use label $\lambda=y+f(u)$ with $f$ the explicit degree-$D$ map of 18D §6. It suffices to import its balance promise on flats of dimension $\ge.21N$, namely $q^{-1}\pm2^{-\Omega(N)}$ per label. For label $\lambda$ take raw map $L_{\alpha,\beta}(u)=\alpha u+\beta u^2$ in a specified polynomial basis of $\mathbb F_{2^M}$. Repair a one-dimensional kernel by adding $u_i e_j$ where the kernel generator has bit $i$ and $e_j$ is outside the image. Use the first possible choices. This makes the kernel zero, by projecting modulo the old image. Keep invertible maps and replace the zero map by identity. Write $A_\lambda$ for the result. Split labels into groups $H,S,E$ of sizes $q/4,q/2,q/4$.

**Exact condition for the two global hitting groups.** For $G=H,E$, for every full-row-rank $[C\ D']$ of $p_*$ rows and all $s$ of length $p_*$, require
$$
 \exists \lambda\in G,\ z\in\mathbb F_2^M:\quad
 \operatorname{wt}(z)\le w,\qquad
 C A_\lambda^{-1}z + D'(\lambda+f(A_\lambda^{-1}z))=s. \tag{J}
$$
Indeed the equation before substitution defines an arbitrary $d_*$-flat. Larger flats contain one. This is necessary and sufficient for the stated hitting contract. Some variants of the downstream chain require less.

To see sufficiency, retain the graph over each inverse ball. Rank and unrank by label and ordered support (binomial counts), then invert the chart and put $y=\lambda+f(u)$. The degree-$w$ monomial evaluation matrix on the ball is triangular in subset order. Multiply the interpolants by the degree-$\le bD$ label indicators. This interpolates the union at degree $r$. List $H=(y_0,\ldots,y_{h-1})$, reserve distinct $x_i\in S$ for $1\le i<h$, and cycle the remaining elements of $S\cup E$ in order followed by $y_0,x_1,y_1,\ldots,x_{h-1},y_{h-1}$. Split off the last pair if the list length is even. This gives even sign, and fixes all outside words.

A scalar with at most $k=N-r-2$ products has degree at most $k+1$ and a constant affine flat of dimension $\ge d_*$ through each point by fixing one affine operand per product and the final affine output. If $g=h_0\circ P$ with both costs $\le k$, every degree-$r$ moment of $g+h_0$ vanishes over the binary cube by degree. Using the interpolants forces $h_0$ constant along every outgoing edge of $S\cup E$. The unreserved list and $y_0$ have one value. Constant flats through the reserved centers hit $E$, so each $y_i$ has that value. Hitting by $H$ finishes. In a clean circuit the span of one and all historical wires has dimension at most $N+1+T$ and is generated in both directions by the endpoint and product history. Drop dependent products by affine substitution. The first $k$ independent products with each endpoint span spaces meeting only in constants. Neither can have run out earlier since the other contains its endpoint. Thus $T\ge N+2k=3N-2r-4$. This uses arbitrary restored scratch. The proof is the 18D specialization of [17A §1](/home/futurepaul/dev/bitcoinmath-wt-seam17a/rhofloor/sketches/blueprints/seam_17a_blind_perm_3n/SEAM_REPORT.md).

The random proof uses independence of raw images at two distinct nonzero points by the determinant $uv(u+v)$. Test at radius $w-1$ for repair. With $Z$ the projected points of a fixed label on the flat, $\lvert Z\rvert\ge2^{d_*-1}/q$ and the nonzero-point mean is polynomially large (zero hits automatically). Variance is at most the mean. Independent choices over each group beat the $2^{O(N^2)}$ flat count. This fixes the target for the following attacks.

### 4.1 Why transplanting the second moment fails on a short list

Consider any probability law on raw coefficient pairs for a given label. On each flat count that label's raw hits at $w-1$ by $X_F$. Suppose one seeks the same estimates, even relaxed to
$$
 \mathbb E X_F\le 2^{o(N)},\qquad \mathbb E X_F^2\le 2^{o(N)}
$$
uniformly over flats. Then every atom has probability at most $2^{-2d_*+o(N)}$. For a given atom choose a binary $d_*$-space $U$ whose image lies in the first $d_*$ coordinates. The preimage has dimension at least $d_*$. Take $F=U\times\{0\}$. Only $2^{O(\log^2 N)}$ words in those coordinates have weight greater than $w-1$, since $d_*-w=O(\log N)$. A nonzero chart has kernel of dimension at most one, so at most twice as many preimages are lost. The zero chart loses none. Balance gives $X_F\ge 2^{d_*}/(2q)$ eventually. This proves the atom bound by taking its term in the second moment. The same argument works with repaired charts. Even the first moment upper bound needs exponential support.

This spike is on a **successful** chart. Clipping counts or attacking zero hits directly can bypass this test. In particular these inequalities are far stronger than (J). They reject a uniform small-support moment substitute from codes, curves or walks, independently of computation time. Exact two-point uniformity on even one specified pair of distinct nonzero arguments already forces the uniform law on all $2^{2M}$ coefficient pairs, by the same determinant.

### 4.2 A common missed flat despite tiny coefficient bias

Here is a stronger obstruction. Bias means the maximum absolute expectation of a nontrivial binary additive character on the **pair** of field coefficients. It is independent of the choice of binary coordinates. Ball weights do depend on coordinates.

**Claim.** Infinitely often in the stated parameters there is a coefficient law of bias $2^{-\Omega(\log^2 M)}$ such that for each individual point of a fixed $d_*$-flat its raw image is exactly uniform. Nevertheless with probability $1-\exp(-M^{\Omega(1)})$ the repaired chart misses the **whole unlabelled flat**. There are lists of length $q$ missing it, with empirical bias $O(\sqrt{M/q})$ in each group. This holds for any label polynomial, including the exact one in 18D. These are counterexamples to sufficiency of the statistic. They do not assert that every explicit small-bias construction fails.

**Field and flat.** Let $h=2\cdot3^j$, $M=3h$, and take
$$
 \mathbb L=\mathbb F_2[\theta]/(\theta^M+\theta^{M/2}+1),
 \qquad X=\theta^3,\qquad K=\mathbb F_2[X]\cong\mathbb F_{2^h}.
$$
The polynomials of both degrees are cyclotomic for powers of three. Indeed $2$ has order $2\cdot3^{a-1}$ modulo $3^a$, since $4-1$ has 3-adic valuation one and cubing adds exactly one by the binomial expansion. Thus primitive roots form one Frobenius orbit, proving irreducibility. The ordinary polynomial basis of $\mathbb L$ interleaves three polynomial bases of $K$. Every sufficiently large such $M$ is attained since $N-b(N)$ grows by zero or one at each step and is unbounded. Let $U$ be any binary $d_*$-space in $K$, possible since $d_*/M\to\rho_0<1/3$. Take the flat $(\theta+U)\times\{0\}$.

**Coefficient law.** Put $k=\lfloor(\log M)/8\rfloor$. Choose $z$ uniformly among sums of $k$ different powers $X^i$, $0\le i<\lfloor h/8\rfloor$. Independently sample the two coefficients uniformly in the same $K$-plane
$$
 H_z=\{a+\theta za+\theta^2 c:\ a,c\in K\}.
$$
For $z\ne z'$ the planes sum to $\mathbb L$. Hence a nonzero binary character can annihilate at most one plane. The expectation of a pair character conditioned on $z$ is zero unless both components annihilate the plane. This proves bias at most $\binom{\lfloor h/8\rfloor}k^{-1}$. For each $x\in\theta+U$ the map $(\alpha,\beta)\mapsto\alpha x+\beta x^2$ is onto even at fixed $z$. Indeed $x\notin K$, and $H_z=xH_z$ would make this proper nonzero space invariant under $K[x]=\mathbb L$, impossible. The distinct planes $xH_z,x^2H_z$ sum to the whole space.

**Common checks.** Write $y=y_0+\theta y_1+\theta^2 y_2$. The $K$-syndrome $y_1+zy_0$ is constant on the raw image of the flat, since $L_{\alpha,\beta}(U)\subset H_z$. It is uniform from the marginal at $\theta$. If $I$ is the exponent set of $z$, for each integer $h/4\le s<h/2$ its bit is
$$
 (y_1)_s+\sum_{i\in I}(y_0)_{s-i}.
$$
Indeed overflow at exponents $h+j$ reduces to $X^j+X^{h/2+j}$ with $0\le j<h/8$, outside this interval. Select a disjoint subfamily greedily. Each selected row excludes at most $1+k^2$ indices by the differences $I-I$, leaving $J=\Omega(M/k^2)$ disjoint parity checks of weight $k+1$.

**Atypical syndromes for light words.** Let $\pi=(w+1)/M$ and $\tau=(1-2\pi)^{k+1}\ge 2^{-k-1}$ eventually. Call a syndrome typical if at least $J(1/2-\tau/4)$ of the selected bits are one. Uniform syndromes fail this with probability $\le\exp(-J\tau^2/8)$ by the binary Hoeffding bound. Under independent Bernoulli-$\pi$ word bits, disjointness makes the checks independent with one-probability $(1-\tau)/2$. Thus typicality then costs at most that same exponential. Each word of weight $\le w+1$ has Bernoulli mass at least $2^{-Mh_2(\pi)}$. The count of light words with typical syndrome is therefore at most
$$
 2^{Mh_2(\pi)}\exp(-J\tau^2/8).
$$
Union over the $2^{d_*}$ flat points using **unconditional uniform marginals at fixed $z$**, and add the atypical probability once. The result is bounded by
$$
 (1+2^{d_*+Mh_2(\pi)-M})\exp(-J\tau^2/8)
 =\exp(-M^{\Omega(1)}),
$$
since the exponent of two is $O(\log N)$ and $J\tau^2=\Omega(M^{3/4}/\log^2 M)$. A raw weight greater than $w+1$ survives rank repair, and the zero coefficient pair has already been counted as a raw hit.

Finally take independent samples for all $q$ labels. No sample hits with high probability. Applying Hoeffding to every character in every group and union bounding over fewer than $3\cdot2^{2M}$ tests gives the claimed empirical bias with a sufficiently large absolute constant. For a different polynomial list length $Q\gg M$ the same proof gives $O(\sqrt{M/Q})$. For example arbitrarily high fixed inverse-polynomial accuracy is possible with polynomially many samples. The exact single-point uniformity is for the underlying law. A short empirical distribution cannot have that property.

The bias scale of the empirical example is close to the general support barrier up to logarithms. For a uniform multiset of $Q$ points in $2M$ bits and bias $\epsilon$, form the $2^{2M}$ unit vectors of normalized character evaluations in $\mathbb R^Q$. Distinct inner products have magnitude $\le\epsilon$. Their $j$th symmetric tensor powers have Gram rank at least $2^{2M}/(1+2^{2M}\epsilon^{2j})$ by squared trace over squared Frobenius norm, and at most $\binom{Q+j-1}j$. For $Q=\Theta(M^2)$ take $j=\lceil c M/\log M\rceil$ for a small fixed $c$. The binomial bound is $<2^{M}$ eventually. Rearranging yields $\epsilon=\Omega(\sqrt{j/Q})=\Omega(\sqrt{M/(Q\log M)})$.

**Finite variant.** Over the same cubic tower take coefficients in the line $\gamma K$ where $\gamma=1+\theta X^i+\theta^2 X^j$. Each raw translate of $K$ has fixed discrepancies between the first block at $s$ and the second and third at $s+i,s+j$. Avoid wrap by taking the first $h/2-\max(i,j)$ positions in each half of the first block. A nonzero discrepancy pair forces one unit of weight in that disjoint triple. On $h=18$ the probe solves the discrepancy equations for nine charts and checks the entire dimension-13 flat after rank repair. This finite line example illustrates the common-syndrome mechanism. The asymptotic small-bias proof uses planes.

### 4.3 Exact conditional expectations have a counting bottleneck

Even for **one specified flat**, decide whether a single fixed invertible chart hits at its label. For the 18D dimensions this includes SAT, and exact counting includes counting satisfying assignments. This holds independently of the circuit for $f$.

Here is a parsimonious reduction. For a 3-CNF take one block per clause with one bit for every satisfying local assignment, and a two-bit block per variable for its two values. Require odd parity in each block. Equate the sum of bits giving value one for a clause variable to the corresponding value-one variable bit. At weight at most the number $c$ of blocks, every block is one-hot. These words are bijective with satisfying assignments, including free variables. Empty clauses can be dealt with directly. Inconsistent linear systems give answer zero immediately. Let the original length and affine dimension be $a,e$.

Take $N$ a sufficiently large polynomial in the instance length. In **chart coordinates** append $w-c$ fixed ones, $d_*-b-e$ free bits and then zeros up to $M$. These counts are nonnegative and fit because $2\rho_0<1$. The free bits must all vanish for a hit. Pull the affine space back by the given inverse chart and take its Cartesian product with all $b$ label bits. This is a $d_*$-flat. For each data word exactly one $y$ realizes the requested label. Thus the exact count is preserved. An inconsistent instance can instead use $w+1$ fixed ones and the requisite free bits. Taking the same chart throughout a group proves the analogous group decision obstruction. The width constants are asymptotic, so this reduction can have a very large fixed padding constant.

Consequently an exact conditional-expectation routine for the individual flat hit count, allowing fully fixed coefficients, would perform this counting. Exact failure at completion already decides the zero case. Even if the final conditional expectation is required **before** the last choice, one can let the final choice be between two copies of the same chart in a sampler allowing duplicates. This does not show hardness of generating a successful universal list. A different pessimistic estimator could avoid individual counts. Affine labels simplify some fibers but a nonconstant affine label bit is fixed on a hyperplane, contradicting balance. Taking the data-label graph to be an affine flat has the same problem.

### 4.4 What remains of the other weapons

* With a uniform full field coefficient pair, all two-point character sums are exact. On a sparse coefficient set an individual additive character estimate $\epsilon$ enters Fourier inversion against the normalized ball indicator. The absolute coefficient sum is at least one by evaluating at zero, whereas density is $2^{-\rho_0 M+O(\log M)}$. A black-box $\epsilon\|\widehat{1_B}\|_1$ bound alone needs exponentially small $\epsilon$ for relative error. The common-flat construction gives an actual failure despite good additive tests. It permits cancellation specific to a chosen algebraic set, beyond termwise Weil or Deligne bounds.
* A Reed–Solomon or curve construction that guarantees full independence of all coefficient **bits on small subsets**, or a bound for single characters, still owes a joint test. The spike bound applies to any polynomial support purporting to simulate both moments on every flat. A full multiplicative orbit has exponential length. Short shifts and low-support invariant subspaces also face 18D §7.4. No general rejection of all algebraic evaluation sets follows.
* Expander walks can amplify after obtaining a correct marginal bound, with a starting state still to choose. If a proposed walk stays on the missed list in §4.2, every starting state fails. A regular walk on the entire pair space from a uniform start still pays $2M$ initial bits. A worst-case union over flats cannot fix the start from stationarity alone.
* A sharper sufficient alternative to preserving moments is to sample **blocks of labels**, and guarantee that for each flat some block has a strictly positive clipped sum of correct-label hits. On a fixed flat this is a hitting problem for the events $\{(\alpha,\beta):\exists u\in Z_\lambda,\ \operatorname{wt}(\alpha u+\beta u^2)\le w-1\}$ with $(0,0)$ omitted. The same chosen list must work for all flats. Controlling the zero event, or cancellations between the correlated light-word tests in its union, survives the objections above.

**Ledger.** (J) uses the actual label and the same chart for ball membership and inverse ranking. The missed flat works for both groups at once and before labeling. The moment obstruction uses balance, the conditional-count obstruction uses the graph property, and the small-bias counterexample works regardless of both. The latter is in specified polynomial bases on infinitely many widths. None is a computational lower bound for constructing lists satisfying (J).

## 5. A directional polynomial with explicit finite parameters

This section supplies the requested uniform even permutation above $7N/3$ independently of (J). Its purpose is a concrete finite certificate and a direct polynomial. For the stronger asymptotic loss already available use the [Braulov et al. directional lower bound](https://arxiv.org/pdf/2612.22834#page=5) with the Li–Zhong construction as in 17D. The block method here is inspired by [Ben-Sasson–Kopparty §7](https://www.math.toronto.edu/swastik/affine-disperser.pdf#page=32) and 18D's mixed differences. A new feature in the argument is a spare linear factor selected by the sum of the powered block indices. It can detect a direction even when every rich block has zero component in that direction.

### 5.1 Parameters, indexing and computation

Given $m$ bits let $R$ be the largest prime with $(2R)^5\le m^2$, and $p$ the least prime $\ge\lceil m/R\rceil$. Define
$$
 t=\lceil\sqrt{2R}\rceil,\quad H=t+\lceil(R-1)/t\rceil,\quad
 B=\lceil p/t\rceil+4R,\quad k=Hp+(R-H)B+1.
$$
We require $H<R$, $B<p$, $k<m$, $p$ odd, and $t\ge2$. Use an arbitrary constant predicate at smaller lengths failing the checks. Bertrand's postulate gives $R=\Theta(m^{2/5})$, $p=\Theta(m^{3/5})$, $t,H=\Theta(m^{1/5})$, $B=O(m^{2/5})$ and $k=O(m^{4/5})$. Prime search by trial division is polynomial in $m$. Use $K=\mathbb F_{2^p}$, with a deterministic polynomial basis from [Shoup's fixed-characteristic construction](https://www.shoup.net/papers/detirred.pdf). Only the field operations and trace are needed. Append zeros to $Rp$ bits and read blocks $x_0,\ldots,x_{R-1}$ in $K$.

For $0\le i<R$ let $D_i=4R-2-2i$, decreasing from $4R-2$ to $2R$. For $J\subseteq\{0,\ldots,R-1\}$ let $a(J)=\sum_{j\in J}j\bmod R$. Use
$$
 D_m(x)=\operatorname{Tr}_{K/\mathbb F_2}\left(
 \sum_{|J|=t} x_{a(J)} \prod_{j\in J} x_j^{\,2^{D_j}-1}\right).
 \tag{1}
$$
There is no enumeration of exponentially many sets. Compute powers by repeated squaring and multiplication. Start with the array $C[0,0]=1$, other entries zero. For each block $j$ in order, process $s=t,\ldots,1$ downwards, and add $x_j^{2^{D_j}-1}C[s-1,a-j]$ into $C[s,a]$ for each residue $a$. Finish with $\operatorname{Tr}\sum_a x_a C[t,a]$. This costs $O(tR^2+R^2+p)$ field operations by the elementary trace formula. All arithmetic is uniform, independent of a circuit adversary. Boolean degree is at most $1+t(4R-2)$ by Frobenius linearity.

Two algebraic facts used below admit short proofs.

1. **Restricted sums.** Every set of $H$ block indices has all residues as sums of $t$ distinct members, since $t(H-t)\ge R-1$. This is the [Dias da Silva–Hamidoune bound via the polynomial method](https://web.math.princeton.edu/~nalon/PDFS/annr3.pdf). For completeness, if residue $a$ is absent, the product of the Vandermonde in $t$ variables and $\prod_{b\ne a}(\sum_i X_i-b)$ vanishes on the Cartesian power of the set over $\mathbb F_R$. Choose distinct increasing exponents $e_i=i+u_i$ for $0\le i<t$ with $0\le u_i\le H-t$ nondecreasing and $\sum u_i=R-1$, by evenly distributing the latter sum. The coefficient of $\prod X_i^{e_i}$ in top degree is up to sign
$$
 (R-1)!\,\frac{\prod_{i<j}(e_j-e_i)}{\prod_i e_i!}\ne0
 \quad\bmod R .
$$
Expand the Vandermonde determinant and use that falling factorials are monic in their respective degrees. Interpolating on arbitrary subsets of size $e_i+1$ in each variable recovers this coefficient from the grid values. Indeed any monomial of no larger total degree other than the target has a deficient exponent somewhere. Vanishing is impossible.
2. **Product span.** For nonzero binary subspaces $A,B'$ in $K$, the span of their products has dimension at least $\min(p,\dim A+\dim B'-1)$. This is the prime-degree case of [linear Kneser](https://arxiv.org/pdf/0802.3523#page=2). Here is a direct proof by induction on $\dim B'$. If $\dim B'=1$ or $A=K$, it is immediate. Otherwise fix $b_0\in B'$ nonzero. Some $c=a/b_0$ for nonzero $a\in A$ satisfies $cB'\not\subseteq A$. If not, $A$ would be stable under multiplication by some $b/b_0\notin\mathbb F_2$, hence by the whole field it generates since $p$ is prime. Replace the two spaces by $A+cB'$ and $B'\cap c^{-1}A$. Their dimensions sum to the old sum, the second dimension is positive and smaller, and the product span can only shrink. Apply induction.

### 5.2 Every derivative survives every large flat

In fact for every affine input flat of dimension at least $k$ and every nonzero shift $h$ (even external to its direction space), $\Delta_h D_m$ is nonconstant on the flat. Here $\Delta_h f(x)=f(x+h)+f(x)$. The shift is padded identically to the input.

Pick any index $a$ with $h_a\ne0$. Restrict the **base points** of the flat to a nonempty fiber of $x_a$, losing at most $p$ dimensions. The two evaluations in the derivative still differ at $a$. Split the remaining direction space successively by block projections. Thus we have independent parameter spaces $Y_i\subset K$ whose dimensions sum to at least $k-p$, with $Y_a=0$. An increment from $Y_i$ changes block $i$ by that increment, earlier blocks by zero, and later blocks by linear functions of it. All these increments leave $x_a$ unchanged. This is ordinary elimination on the padded flat.

At least $H$ spaces have dimension $\ge B$. Otherwise their total is at most $(H-1)p+(R-H)B<k-p$. Pick $t$ of these rich indices $I$ with $a(I)=a$ by restricted sums. In particular $a\notin I$. For each $i\in I$ take $D_i$ differences in the parameter $Y_i$ using increments $v_{i,j}$. Apply them to $\Delta_h D_m$.

**Isolation with one extra factor.** Within the summand $J$ write every power as $D_j$ Frobenius-linear factors, plus its one spare $x_{a(J)}$. Introduce a Boolean switch for each increment and for $h$. The mixed difference extracts terms containing all switches. For each demanded parameter switch in block $i$ choose one of its occurrences in such a term. The chosen factors are distinct, since each factor is affine in the switches. A powered block $j$ can supply an $i$-switch only if $i\le j$. Give that switch weight $1/D_i$ and the $h$-switch weight zero. Total demand is $t$. The powered factors have total capacity $t$, the spare at most $1/(2R)$.

If $i\in I\setminus J$, at least $D_i-1$ of its switches must come from later powered blocks. Each such assignment wastes at least $1/(D_i-2)-1/D_i$ relative to the factor's capacity. The total waste is at least
$$
 (D_i-1)\left(\frac1{D_i-2}-\frac1{D_i}\right)
 >\frac2{D_i}>\frac1{2R}.
$$
If no later block is available, supply is impossible outright. Hence $J=I$. Now the spare is $x_a$, unchanged by all parameter increments. Powered capacity must be exactly met. Every powered factor supplies a switch of its own block, once each. The spare supplies precisely $h_a$. This argument also handles repeated occurrences of switches before Boolean reduction, since there are no leftover factors at equality.

Thus the result equals the binary trace of
$$
 h_a\prod_{i\in I}
 \det\left(v_{i,j}^{\,2^b}\right)_{1\le j\le D_i,\ 0\le b<D_i}.
 \tag{2}
$$
The permanent equals the determinant in characteristic two. For each $i$ fix the first $D_i-1$ increments independently in the linear-algebra sense. The last increment maps linearly to the determinant, with kernel exactly the span of the first increments. Indeed a Moore matrix of binary independent elements is nonsingular, or a nonzero linearized polynomial of degree at most $2^{D_i-1}$ would vanish on their whole binary span of size $2^{D_i}$. The image dimension is at least $B-D_i+1\ge\lceil p/t\rceil+1$. Iterating the product-span bound shows that products of these images span all $K$, since the sum of their dimensions minus $t-1$ is at least $p$. The trace against $h_a$ is nonzero as a functional, for example at $1/h_a$ since $p$ is odd. Some product therefore gives value one in (2). A constant derivative would give zero under every such mixed difference. This proves the claim.

### 5.3 From the polynomial to the clean bound

The following is the [two-point argument of Braulov et al.](https://arxiv.org/pdf/2612.22834#page=5). Through any two points, linearize the first $m-k$ products with at most $m-k$ affine equations. At each step fix an unchanged operand or, if both change, fix their XOR. The product becomes affine there. A shorter program would already make the derivative constant. If $u$ products remain, strip earlier suffix-product coefficients from their $2u$ operands and keep only the $2u$ contributions from inputs, constants and prefix products. These are functions on the entire cube defined **before** picking the two points. For $2u<m$ two distinct points collide on all contributions. On the flat just constructed through them the contributions are affine, hence invariant along their difference. Induction gives invariance of all suffix products there. The affine prefix readout has constant derivative, contradicting §5.2. It follows that
$$
 \mathrm{MC}(D_m)\ge m-k+\lceil m/2\rceil.
$$

Use the header idea of 17D. On $N$ bits put $r_0=3\lceil\log N\rceil$, $m=N-r_0-2$. For each index $i$ starting at zero use the tripled binary code of $i$ in the first $r_0$ bits. Require equality except at the target itself if it lies in the header. Radius-one balls are disjoint by distance three. Read the first $m$ nonheader bits excluding $i$ as $z$, leaving at least one additional nonheader bit unused. Toggle just $i$ by $D_m(z)$, and fix all unguarded words. On lengths with invalid parameters use identity.

The guard and predicate are unchanged by the toggle. Each transposition has a different mate obtained by flipping the unused bit. This is a deterministic polynomial-time even involution. For every nonzero output mask choose $i$ on its support, fix the header to the code of $i$, the target when necessary and all unused bits. After subtracting the input parity the restricted bit is (1). Killing the coefficients of the last $N-1$ ANDs by a nonzero homogeneous mask leaves a prefix costing at least the scalar bound. If fewer products were present the mask could kill all. Every clean Toffoli history gives a vector AND program by recording toggles. Thus
$$
 \boxed{ T_{\rm clean}\ \ge\ \mathrm{MC}(P_N)\ \ge
 N-1+m-k+\lceil m/2\rceil
 =5N/2-O(N^{4/5}). }
$$

For $N=33,358,410$, the deterministic rule gives
$$
 (r_0,m,R,p,t,H,B,k)=(75,33358333,509,65537,32,48,4085,5028962).
$$
The resulting lower bound is $78,366,947$, with $3T-7N\ge1,591,971$. No hidden asymptotic constant is used in this instance. At that width the probe executes the involution on inputs with field blocks in the prime subfield, where the modular subset recurrence is bit arithmetic and trace is identity. The proof covers all inputs. The smaller full-field derivative test is a separate check of the algebra.

**Ledger.** This uses the same polynomial across guards and one permutation for all masks. Reversibility holds on the entire domain and the lower bound counts arbitrary cleaned scratch. Powers and restricted-sum indexing are computed by a polynomial recurrence even as $t$ grows. The directional dimension loss is sublinear, and the argument adds one gate per eliminated output direction. The predicate need not have constant degree. Nothing here asserts (J), two-end separation or superlinear MC. For example the indicator of an unused header word is a cheap common nonlinear signal. Once $2u\ge m$ the scalar interface may contain the entire input, so this argument has no further forced collision. The $5/2$ coefficient remains below the chart target.

## 6. A sharper separation for arbitrary invertible bases

There is a way to keep **the original $w,r,b,D$**, both unlabelled covering requirements and constant-degree balanced labels, yet fail (J). This strengthens the parameter and degree aspects of 18D §7.3. It changes the label polynomial by a degree-$12$ correction and uses arbitrary invertible binary charts as allowed in 18D §7.1. It is **not** a counterexample for fixed unmodified labels with two-coefficient charts. The change from §4.2 is that here even the strong unlabelled projection test passes.

Write $d=d_*=r+1$, $j=d-b$. Fix a binary $d$-space $U$ of data words and a word $v\notin U$. Put $F=v+U$. We construct each group $H,E$ with $q/8$ bases of each of two kinds. Together each group hits **all** affine $j$-flats of data words. Every hit on $F$ lies in one of polynomially many explicitly interpolable point sets. The other labels can have arbitrary charts.

### 6.1 Cover outside without hitting the special flat

Set $B_0=b(D+1)$ and $l=\lceil 5B_0/4\rceil$. On this asymptotic scale $D$ is fixed and $l=O(\log N)$. Choose the first $l$ rows independently and uniformly from the affine set of linear forms zero on $U$ and one at $v$. Take the remaining rows completely uniform and independent. The first rows are independent except with probability $o(1)$ by counting on a complement of $U+\langle v\rangle$, so the chance of invertibility is at least $1/4-o(1)$ by completing a random binary matrix.

The useful estimates are
$$
 2^d B_M(w)/2^M=\Theta(2^{B_0}),\qquad
 \frac{B_{M-l}(w-i)/2^{M-l}}{B_M(w)/2^M}
 =\Theta\big((2\rho_0)^i(2(1-\rho_0))^{l-i}\big),\quad 0\le i\le l .
$$
The first follows by minimality of $w$ and a bounded successive ratio. For the second, the largest layer and the whole ball are within a constant factor uniformly here. The binomial ratio is $(w)_i(M-w)_{l-i}/(M)_l$ in falling factorials. Replacing the individual fractions by their limiting values costs $\exp(O(\log^2 N/N))$. Thus at $i=l$ the ratio is $O(.46^l)$, and at $i\le .6l$ it is $\Omega(.70^l)$ using $.227<\rho_0<.228$.

Every point of $F$ gets first bits all one, so the expected number of hits there is $O(2^{B_0}.46^l)=o(1)$. Now fix any affine $j$-flat $V$ **not contained** in $F$. If it contains zero we have a hit. Otherwise at least half of it lies outside $F$. Those outside points either belong to $U$ and get first bits zero, or have independent fair first bits for each individual point. By the binomial tail and Markov, with probability $1-o(1)$ at least a quarter of $V$ gets weight $\le.6l$ in these rows. No independence between points is needed for this step. Conditional on the first rows, the remaining images of distinct nonzero points are pairwise independent. The conditional mean of hits among these good points is at least
$$
 \Omega(2^{B_0-b}.70^l)=\omega(1)
$$
since $1+(5/4)\log_2(.70)>0.35$ and $D=65536$. The conditional variance is at most the mean. Thus for each such $V$, the joint event of invertibility, missing $F$ and hitting $V$ has probability at least $1/5$ eventually, by subtraction. Draw each basis conditioned on invertibility and missing $F$. For every fixed eligible $V$ its hit probability is still at least $1/5$. The union bound over $\le 2^{M(M+1)}$ flats with $q/8\ge8N^2$ independent bases succeeds in both groups.

### 6.2 Cover the remaining flats with low-degree interpolation on their union

For the second kind choose a random linear isomorphism of $U$ onto the first $d$ coordinates and send $v$ to a uniform first $d$ bits followed by a fixed pattern of weight $w-4$ outside. This specifies an injection on $U+\langle v\rangle$ and extends to an invertible binary map by basis completion. On $F$ its hit set $T_i$ is the inverse of the radius-four ball in $d$ bits under a uniform affine bijection. Every $j$-flat contained in $F$ has expected intersection $B_d(4)/2^b=\Omega(N^2)$ with this set. Pair covariance is nonpositive since two distinct points go to a uniform distinct pair. The miss probability is $O(N^{-2})$. The same union bound succeeds.

We need simultaneous interpolation of $T=\bigcup_iT_i$ at **constant** degree. There are $O(N^2)$ charts of this kind and $|T|=O(N^6)$. On $F$ in fixed affine coordinates let $\phi$ be the evaluation vector of monomials through degree eight. For every fixed set $S$ of size $O(N^6)$ define
$$
 Z(S)=\{x\in F:\phi(x)\in\operatorname{span}\phi(S)\}.
$$
This set has size at most $2^{o(N)}$. Indeed if it realizes every assignment on $a$ specified coordinates the restricted monomials on those coordinates are independent by subset inversion, so $\binom a8\le |S|$ and $a=O(N^{3/4})$. The number of realized words is at most the number of shattered coordinate sets. To see this by induction, split on the last coordinate. Shattered sets of the union of the two projections are shattered without that coordinate, and shattered sets of their intersection extend by it. Add the two inductive bounds. Thus $|Z(S)|\le\sum_{i\le O(N^{3/4})}\binom di=2^{o(N)}$.

For each $i$ condition on all other sets, with union $S$. Every individual inverse-ball position for $i$ is uniform in $F$. A union bound over all positions and charts shows that with probability $1-o(1)$ no such position lies in $Z(S)$ for any $i$. In particular there are no cross-chart coincidences. For each $x\in T_i$ some degree-eight polynomial is one there and zero on all other charts' sets by linear separation. Multiply by its own degree-four ball isolant in the chart coordinates. The resulting degree-$\le12$ polynomial isolates $x$ on all of $T$. Extend the affine coordinates of $F$ to affine forms on the ambient data space to obtain ambient polynomials. This argument avoids assuming independence between the positions of one chart.

### 6.3 Keep the full balance estimate and break (J)

Fix simultaneous good choices in the two steps. Start with 18D's $f_0$ and choose one label $\lambda_*$ in $S$ (the label group). Interpolate a degree-$\le12$ vector $g$ so that $f=f_0+g$ equals $\lambda_*$ on $T$. The degree stays at most $D$, and the proof of balance in 18D §§6.2–6.3 is unchanged. After affine parametrization, the new phase for each character has an extra summand of degree at most 12. The same mixed difference in the 64 selected blocks has order at least 64 and kills this summand identically. Thus the entire bias estimate, including affine offsets and arbitrary label characters, survives. There are only polynomially many bits of coefficients for the correction, with no uniformity claim for finding them.

Both $H,E$ cover every $j$-flat before checking labels. Yet on $F\times\{0\}$ every possible hit from either group must be a second-kind hit and therefore has actual label $\lambda_*$. This fails (J) for both groups on one $d$-flat. The construction explicitly pays for the $b$ dimensions lost under projection. Covering just the $d$-flats of data words would be a weaker statement.

**Ledger.** This separation is existential, at the same radius, degree and label count as the sampler. It retains the full exponential balance guarantee. It rules out proving the joint step solely from those inequalities plus unlabelled coverage for general bases. An argument exploiting the exact low-order terms of $f_0$, the two-coefficient form, or correlations between label and basis choices remains possible.

## 7. Finite audit and exit ledger

Run from this directory with assertions enabled.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 7 python3 -W error -B probe_seam19b.py)
~~~

The [probe](probe_seam19b.py) is deterministic and uses standard-library integers and rational arithmetic. It asserts the requested CPU affinity.

| Check | Observed |
|---|---|
| Table | 43,680 distinct lists among 65,536 inputs and all 4,096 multiplexed parity examples |
| Ordinary | Nine parity cut sizes. All 286 triples full in a 13-output example with affine rank 13, image size 918, rare fiber size one, hole 0x18b5 |
| Matching | 23,040 eligible constant-mask transcripts out of 262,144 normalized paths, 70 full-rank Vandermonde coordinate systems, 15 width budgets |
| Coefficients | 1,024 onto single-point maps in the plane experiment and 4,032 disjoint nonzero dual characters. In the shifted-triple variant 73,728 raw and repaired point comparisons on nine charts, minimum weights 16 and 15 at radius 12 |
| One-hot padding | Satisfying assignment counts 5, 0 and 6 agree with the minimum layer |
| Joint | At $N=10$, $b=2$, $M=8$, $w=3$, label degree two, $r=7$, all 697,004 affine eight-flats per required group, minimum hit counts 5 and 6, interpolation rank 372 on 372 points, cycle lengths 370 and 2 |
| Directional | 2,068 small rich-set color checks, 85 mixed derivative identities over $\mathbb F_{128}$ including 37 nonzero, and 30 prime-subfield permutation calls at the certified $N=33,358,410$ |

The matching check conditions on a fixed two-mark prefix and normalizes unused evaluations. The joint test uses two quadratic bits from an inner product and its field-multiplied variant. It exercises (J) at toy parameters, without the asymptotic entropy claim. The large-width check uses actual bit positions and the prime-subfield specialization of (1), including data and header targets, inversion and transposition mates. It does not enumerate the large field or prove a minimum gate count computationally. The asymptotic inequalities and the existential simultaneous choice in §6 use the paper arguments.

| Attack | Upstream | Downstream | Budget and adversary |
|---|---|---|---|
| 1, global table | Specialized fan-in-two DAG, all rows at once | Direct distinctness table via imported volume bound | Superlinear in public width, polynomial in table length. No affine-mask discount |
| 1, ordinary | Supplied cut, linear constraints or accessible product masks | One common missing word | Count slack or pay exact consistency. An onto relaxation kills guessing even one free bit at unit stretch |
| 1, matching | Free 17A coefficients in 18D and a shorter subfamily | Local mask hardness and two-end separation from any decoder hole | $\Theta(A)$ maximum savings in the original local contract. Selection still requires solving the instance |
| 2, charts | Repaired coefficient pairs and, separately, arbitrary invertible bases | (J) for both groups | A shared syndrome defeats small bias. Low-degree corrections defeat separate hypotheses. The original joint selection remains open |
| 2, uniform fallback | Explicit directional polynomial and disjoint toggle guards | Every nonzero mask, even sign, arbitrary clean ancillas | $5N/2-O(N^{4/5})$ and a finite certificate. The older $5N/2-O(\log N)$ bound remains stronger |
