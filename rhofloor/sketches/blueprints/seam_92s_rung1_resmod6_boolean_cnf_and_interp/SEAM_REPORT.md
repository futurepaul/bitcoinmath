# Seam 92S — Mixed affine falsification

Logs are binary. Citations `000174`, `000175`, `000170` refer to the external proof-complexity corpus (`SHOPPING_R91`); the walk (§1) is proved internally, while the game solver (§5) and filtered rank theorem (§6) enter as cited hypotheses.

**PROVED.** Some bounded-width, linear-size Boolean CNFs on N bits require unrestricted DAGs of disjunctions of mod-six inequations with
$$
  2^{\Omega((N/\log^2(2N))^{1/10})}
$$
lines even for bounded-fan-in semantic inference on bits. On six-valued CSPs the denominator drops out. Both ranks, depth and switches are unrestricted. The Boolean extension uses constant blocks and logarithmic closure. No mixed-line approximation or common locator is used. Conjunctions inside hits are outside this theorem.

## 1. PROVED — Product-lattice criterion with truncated premises

Use $\mathcal L=\mathcal L_2\times\mathcal L_3$ on scalar linear forms on N coordinates. A point gives one functional on each factor, by reduction of the same coordinates. Points are either bits or arbitrary residues mod six, as specified. A line disjoins inequations $L\ne a$ mod six. A miss requires both projected equations, and either prime equation alone can be required by multiplying by 3 or 4. Thus arbitrary mixed prime inequations are allowed. An attainable miss specifies one assignment on the product of the two row spans. Ignore unattainable misses in the walk. A derivation starts from given lines and ends empty. At each inference at most $b_0$ earlier lines jointly imply the conclusion on the point domain, for fixed $b_0\ge1$. A Boolean clause can use the corresponding coordinate inequations. Extra coordinates may first be fixed to zero.

Write $d$ for the sum of dimensions, $d(P|U)=d(P)-d(P\cap U)$. The modular identity holds componentwise. A closure maps every $d(X)\le L$ to $\bar X\supseteq X$, $d(\bar X)\le\beta d(X)$, and $X\subseteq\bar Y$ implies $\bar X\subseteq\bar Y$. Call its images closed. Good assignments have closed domains and restrict to good assignments on closed subdomains. The empty assignment is good and none falsifies an axiom (contains its spans and prescribes its miss). For each good $\rho$ on U and closed $W\supseteq U$ require a random good extension to W satisfying, for every prescription on $Q\subseteq W$,
$$
 \Pr[\text{agreement}]\le4\cdot2^{-\mu d(Q|U)},\qquad 0<\mu\le1.
$$
For semantic inferences require good answers to be point-realizable. In an optional formal-split variant without realizability, keep all functionally consistent misses, require validity on those formal answers, and apply axiom consistency to them (default: all-premise batch).

Adapt the 000174 criterion. Let size $\le2^w$, depth $\le2^h$, integers $2\le h\le w$. Use
$$
 \delta=\lceil(h+2)w/\mu\rceil,\quad r=4hw\delta,\quad R=2\beta r,\quad
 \nu=\delta/(3hR),\quad K=r/(\nu\delta)=96\beta h^3w^2 .
$$
We show $L< r(2h(K+1)+b_0)$, giving $h^6w^4=\Omega_{b_0}(L\mu/\beta)$ and $S=2^{\Omega_{b_0}((L\mu/\beta)^{1/10})}$. For $b_0\le 6$ this gives $h^6w^4>2^{-11}L\mu/\beta$ since $r\le9h^2w^2/\mu$. Suppose there is that much room.

For each attainable line C remember its full span $H_C$ if rank below r. Otherwise call it a target and take $H_C$ to be a fixed product subspace of rank r in its span. In either case use the restricted miss. Targets loop. Other steps go to premises. **Only a target may be remembered without falsifying its full line.** A piece $(B,Q)$ is a target with $Q\le H_B$. It matches if Q is answered as in its miss. A batch extending U to W can avoid every match on $Q\cap W$ with $d(Q\cap W|U)>\delta$ for any predetermined $\le2^{(h+1)w}$ pieces, by a strict union bound.

Give targets weights $p_B\ge0$ of sum $|p|$. Set $c(X)=d(X)/r-d(\bar X)/R$, so $d(X)\le2rc(X)$. Adding a space of rank at most r raises cost by at most 1 minus the closure increment divided by R. From $c(X)\le(h-1)(K+1)$ prepare $Y\ge X$ at cost at most $c(X)+K$ so, writing $W=\bar Y$, $W_C=\overline{Y+H_C}$, for every C
$$
 d(W_C|W)\le R,\qquad \sum_{B:d(H_B\cap W_C|W)\ge\delta}p_B\le\nu|p|.
$$
Start at X and add $H_C$ for a violation. A size violation costs nothing extra. Each weight violation raises $\sum p_Bd(H_B\cap W)$ by more than $\nu\delta|p|$, hence occurs at most K times. Every change strictly enlarges W. The room inequality licenses every call.

Put $u=2^{1/(4h)},\lambda=u^{1/\delta},\phi(g)=(\lambda^g-u^2)_+,\eta_j=(u^{4j}-1)/(6hR)$. For a piece list and assignment let $g_B(P|U)$ be the maximum $d(Q|U)$ over matched pieces of B inside P, or zero.

**Walk.** Start at A matching its remembered assignment in a good answer on $U=\bar X$, $c(X)\le(h-j)(K+1)$. For any $\le2^{(h-j+1)w}$ pieces and weights, after $2^j$ steps we can end at C with a good extension on $\overline{X+H_C}$ matching C, such that simultaneously for all intermediate spaces $U\le P\le\overline{X+H_C}$,
$$
 \sum p_B\phi(g_B(P|U))\le\eta_j|p|d(P|U).
$$
Base $j=0$. Loop at a target. At any other A, consistency excludes axioms. Batch to the closure of X plus **all premise remembered spans** (at most $b_0r$ extra before closure, omitting unattainable lines). A point realizing this answer falsifies A, hence some premise C. Restrict to $\overline{X+H_C}$. Every gain is at most $\delta$ by the batch bound. For an explicit split one can instead batch its queries if they and the conclusion span the selected premise and add rank within the room budget ($\le b_0r$; one score adds $\le2$).

For $j>0$ prepare Y and batch to W. Run the first half there with all pieces intersected with all $W_D$ (one intersection per line, list factor at most $2^w$). Write E for its endpoint, $W_1=W_E$, and $a_B$ for its gains on $W_1$ over W. Set $p'_B=p_B\lambda^{a_B}$. For $\eta=\eta_{j-1}$,
$$
 |p'|\le(u^2+\eta R)|p|\le u^3|p|,
$$
since $u-1\ge(\ln 2)/(4h)>1/(6h)$. Run the second half from $Y+H_E$ with the original list and weights $p'$. Both starts respect the inductive cost bound. Restrict at the endpoint C to $\overline{X+H_C}$.

Fix P and $D=d(P|U)$. The two test spaces $(P+W)\cap W_1,P+W_1$ have relative dimensions $D_1,D_2$ over $W,W_1$ summing by modularity to $d(P|W)\le D$. Let their gains be $g_1,g_2$ for each B. For $g=g_B(P|U)>2\delta$ split a maximizing Q along $Q\cap U,Q\cap W,Q\cap W_1,Q$. Batch and the two lists give $g\le\delta+g_1+g_2$. Also $Q\le W_C\cap H_B$ and $d(Q|W)>\delta$, so the contributing mass is at most $\nu|p|\le D|p|/(6hR)$. Since $g_1\le a_B$,
$$
 p_B\phi(g)\le(u^5-u^2)p_B+u^3p_B\phi(g_1)+up'_B\phi(g_2).
$$
Sum using $u^5-u^2\le u^4-1$ (factor the difference as $(u-1)(u+1-u^4)$), the two inductive bounds and $D_1+D_2\le D$. The rate is at most $(u^4-1)/(6hR)+u^4\eta=\eta_j$.

At the empty conclusion start from zero, $j=h$, full remembered target pieces, unit weights. If the endpoint were a nontarget, no target was visited (targets absorb), so every step followed proof edges and at depth $2^h$ the endpoint would be a matched axiom, contradicting consistency. At the reached target C take $P=H_C$: $2^w-u^2\le\eta_h2^wr\le2^w/(12h)$, impossible.

## 2. PROVED — Closure, instances and six-valued pivots

Use m blocks of b coordinates, $V_J$ both full coordinate spaces on J. Let a nonempty restriction-closed family of partial assignments to outer symbols extend to any next block up to M assigned blocks. Replace each symbol by a block gadget. For each disallowed outer pattern exclude every full block string producing it by a disjunction of coordinate inequations. The family avoids these patterns.

For an integer $T\ge1$ take the largest maximizer A of
$$
 T d(X\cap V_A)-|A| .
$$
Unions of maximizers maximize by supermodularity. Put $\bar X=X+V_A$, $L=M/T$, $\beta=2bT$. Indeed $|A|\le T d(X)$ and $d(\bar X)\le d(X)+(2b-1/T)|A|$. If $X\le\bar Y$ and B maximizes for Y (largest), adding $A\setminus B$ to B gains at least as much as adding it to $A\cap B$ for X. This follows by writing the objective divided by T as $(2b-1/T)|A|-d(V_A|X)$ and comparing conditional dimensions. Thus $A\subseteq B$. Outside A the residual row pair Z of $\bar X=V_A\oplus Z$ satisfies
$$
 d(Z\cap V_J)<|J|/T\quad(\emptyset\ne J\subseteq [m]\setminus A).
$$
This is comparison with strict supersets. Good means actual coordinate answers on A encoding a family member, with arbitrary functional answers on Z. Restriction holds by nesting, consistency by the singleton inequality. For extension to $\bar Y\supseteq\bar X$ choose extending outer symbols on $B\setminus A$. We will sample full points obeying these symbols and the old answers. No outer check elsewhere is needed.

**Concrete family.** Take a connected bounded-degree $n$-vertex graph with $\ge i$ crossing edges for every $i$-set ($i\le n/2$). Such multigraphs exist for all large $n$: take 16 uniform permutations, make each arc undirected, delete loops. If a fixed $i$-set has $<i$ exits, $\ge 15i$ of its $16i$ arcs stay inside; without replacement this has probability $\le\binom{16i}i(i/n)^{15i}$, and a union bound costs $\le[16e^2(i/n)^{14}]^i$ per $i$, summably $<1$ for $i/n\le1/2$. Take the first valid tuple. On the $m=\Theta(n)$ edges require binary incidence parity 1 at one vertex and 0 elsewhere (unsatisfiable by summation). Up to $M=\lfloor n/8\rfloor$ edge pins allow assignments extendible after toggling a vertex in the unpinned graph's giant component (size $>n/2$, else summing exits needs $\ge n/2$ deletions). A spanning tree gives a completion for the empty pin (leaves first); path-flipping moves the toggle, so restriction and single-edge extension hold (moving to the smaller graph's giant). Pinning all incident edges isolates a vertex, preventing axiom falsification. Constant degree and gadget size give linear size and bounded width.

**Six-valued case.** Use $T=1,b=5$, majority of five indicators $[x_i\in\{3,4,5\}]$. In each prime separately pick a column basis for Z using distinct blocks. For H blocks and row rank d, the column span of any I has rank at least $d-H+|I|$ by deletion. Add $H-d$ common independent dummy directions as choices in every block. All nonempty I now span rank at least $|I|$. Independent representatives follow by induction. For a proper nonempty tight I solve it first and quotient by its span, retaining the condition. If none exists, pick a nonzero representative in one block and quotient it out. The singleton case is immediate. Removing dummies leaves d independent original columns.

Mark both primes' pivot positions (at most two per block). For blocks with prescribed new output draw each unmarked residue independently uniformly from the corresponding triple, forcing the majority. Elsewhere use full uniform residues. At marked positions draw every nonpivot component independently uniformly, then solve both pivot systems by elimination and combine by CRT. This is a positive law on points. For any prescription of relative rank k, at least $k/2$ independent equations in one prime remain on its free coordinates since elimination has kernel precisely the old span on forms. Each such coordinate is independent in that prime with maximum atom $2/3$. Pivoting again gives at most $(2/3)^{k/2}$. Thus $\mu=1/4$ works, yielding the six-valued bound.

## 3. PROVED — Positive Boolean extension by averaging bases

Take $b=3$, majority of the three bits. On every residual block independently draw uniformly from the fiber of the chosen output, using an arbitrary output where none was prescribed. The fibers are $\{0,e_1,e_2,e_3\}$ and its complement under bitwise negation. They affinely span in both fields. A joint character is the product of the binary sign and a ternary cube root with the corresponding linear exponents. Distinct residue pairs have distinct phases. A nonzero local symbol gives two distinct phases among four, at squared distance at least one. The squared modulus of the average is at most $1-1/16$ by summing pairwise squared distances. Thus for any row pair v, with block weight $s(v)$,
$$
 |\mathbb E\chi_v|\le c^{s(v)},\qquad c=31/32 .
$$
Take $T=1024\lceil\log(96m)\rceil$, $a=c^{1/12}$. Condition this product law on the two old syndromes of Z.

**Basis averaging.** In each prime there is a law on column bases of its residual matrix with every column selected with probability at most $1/T$. For any nonnegative column prices, a cheapest basis found greedily takes, above each price threshold, exactly the rank lost on deleting the expensive columns. Rows supported there use only the blocks touched, hence that loss is at most the expensive count divided by T. Integrating shows minimum price at most total price divided by T. This proves the marginal claim by finite-dimensional separation of the convex hull of basis indicators from the box $[0,1/T]^n$ (here n is the column count). A separating lower price bound could be made nonnegative by replacing negative prices by zero, which cannot decrease the minimum or change the box maximum. This argument also works for rank zero.

Project a test Q away from the pinned blocks and add its rows to Z to obtain F. Write $d_p=\dim Z_p$, $k_p=\dim F_p-d_p$, $k=k_2+k_3=d(Q|\bar X)$. Use bases of rows of F starting with bases of Z. Extend each random column basis of Z to a column basis of F in the same field. For $v\in F$ let $n_0,n_1$ count its nonzero scalar positions on the original and additional basis columns respectively, adding the two fields' counts. Then
$$
 T\mathbb E n_0+\mathbb E n_1\le12s(v).
$$
Each touched block has six typed scalar positions, and the additional basis needs no marginal estimate. By convexity of the exponential and the independent coordinate parametrization of F on **each fixed** resulting pair of bases,
$$
 \sum_{v\in F}|\mathbb E_{x}\chi_v(x)|
 \le \sum_{v\in F}\mathbb E_{\rm bases}\,a^{T n_0+n_1}
 =\prod_{p=2,3}(1+(p-1)a^T)^{d_p}(1+(p-1)a)^{k_p}.
$$
No probabilistic independence of chosen columns is needed. The old factor $D_0=\prod_p(1+(p-1)a^T)^{d_p}$ is at most $\exp(12m a^T)\le\exp(1/8)<3/2$ since $a^T\le\exp(-T/384)\le1/(96m)$.

By character orthogonality (sum a geometric progression for each equation), the old syndrome probability is at least $(2-D_0)/\prod p^{d_p}$, subtracting the nonidentity terms. Every consistent joint prescription has probability at most the displayed Fourier bound divided by $\prod p^{d_p+k_p}$, and an inconsistent one has probability zero. After conditioning this gives
$$
 \Pr[Q\text{ prescribed}]\le3((1+a)/2)^k\le4\cdot 2^{-k/768}.
$$
Indeed $1-a\ge(1-c)/12$. Restrict the point to the new closed domain. This proves Extension with fixed $\mu$, yielding §1's Boolean bound using $L/\beta=M/(6T^2)$. The same proof handles fixed b and any finite fibers spanning both fields, replacing 12 by $4b$ and adjusting constants. T can be constant for bounded-rank groups of constraints on disjoint blocks.

## 4. EXACT OBSTRUCTIONS — What constant cost needs

For the bounded-rank group claim, make each old factor sufficiently close to one that $D_0(1+a)/(2(2-D_0))<1$ per group. Sample the conditioned groups independently. Put the test equations modulo old rows into echelon form by last group in each field. In each group the ending equations have independent local parts modulo its old rows, so conditioned on preceding groups their success costs at most a fixed constant below one to the number ending there. Multiply. This includes unconstrained blocks as rank-zero groups.

**Sharp local size.** Both fibers of a two-output gadget must affinely span in each field to support the general extension assertion for arbitrary prescribed outputs. Otherwise repeat a failing fiber and test the deterministic row on each copy at old rank zero. Thus $2(b+1)\le2^b$ is necessary. Majority at three attains this minimum. A local nonnegative law cannot always kill even one prescribed character. On a single bit the ternary character averages on the segment from 1 to a primitive cube root, of minimum modulus $1/2$. Signed steering alone does not supply the measure.

**Logarithmic obstruction to conditioning independent blocks.** For a fixed safety parameter T use d ternary rows $x+\sum_{j=1}^t y_{ij}$ with a common bit x and disjoint private bits, $t>T$. Each bit reads its own block. Every l-dimensional subspace touches at least tl private blocks since at least l row indices occur. Under fair bits the private sum has law
$$
 p_r=(1+2^{1-t}\cos((t-2r)\pi/3))/3.
$$
This follows from $(1+e^{2\pi i/3})/2=e^{\pi i/3}/2$. The two levels differ by $2^{-t}$, so choose r with $p_r-p_{r-1}=2^{-t}$. Condition all rows to r. Then
$$
 \Pr[x=0]=(1+(p_{r-1}/p_r)^d)^{-1}\to1
$$
whenever $d2^{-t}\to\infty$. The row x is independent modulo the old rows. Repeat a fixed number $k>2/\mu$ of disjoint stars and the all-zero probability tends to one, violating Extension. This gives the logarithmic threshold in order for this sampler on free bits (the upper bound follows from the same averaging proof). In fact **any** independent block priors fixed before the syndrome, including arbitrary gadget fibers, fail in this regime. Each private sum distribution has Fourier modulus at least $2^{-t}$ at frequency one by the single-bit segment bound. Its range is at least $2^{-t}/3$ by subtracting the minimum before transforming. In either cyclic direction some adjacent drop is at least half this range. Favor the more likely x value and choose each row target separately to give such a drop against the other value. The conditional odds against the favored bit are at most $(1-2^{-t}/6)^d$. Test these favored bits on the copies.

The star is harmless to a different sampler. Choose x first fairly and then independent private strings conditioned on the residual sums, for fixed sufficiently large t. With one old row per group the preceding constant-cost estimate applies, and tests supported modulo old rows just on x are charged to x first. Also two ternary basis columns need not be parallel, so solving a ternary scalar by a pair does not follow from two disjoint bases. For example $(1,0),(0,1),(1,1),(1,2)$ give two bases with no parallel pair. **OPEN** for constant T are a general extension or a counterexample against all laws.

## 5. PROVED — Interpolation. EXACT OBSTRUCTIONS at the boundary

Let $A(x,y)\wedge B(x,z)$ have a syntactic proof over all residues. Enforce Boolean private variables by the four units $v\ne2,\ldots,v\ne5$ on the corresponding side and take Boolean shared inputs. Use weakening and splits by a single residue score with a designated premise for each answer, false whenever the conclusion is false with that answer. This includes prime splits. It also covers every binary inference sound on the **full** residue domain. Within the nonempty affine miss product V, the two premise misses are affine products or empty. Unless one contains V, both must have exactly half its points and be disjoint. Hence both cut by complementary parallel binary hyperplanes with ternary projection unchanged. Elimination finds the split, or take a constant in the containment case. More generally a bounded list of queried scores with an explicit branch table costs a constant factor. All consistency and containment checks use elimination in the two factors and CRT.

Here is the full oracle reduction of 000175. Substitute the shared input. Write each miss as $f_C(y)=g_C(z)$ by separating terms. Its rectangles are $Y_w\times Z_w$ for equal fibers w of these affine maps with both sides nonempty. They share neither rows nor columns. Use positions $(C,w)$ named by line occurrence and vector, rooted at the final empty vector. Axioms of A give terminals 0, axioms of B give 1 (fix ownership of duplicates). At every other position Alice (1) chooses an attainable value i on $Y_w$ of the y part of the split, including the constant. Then Bob (0) chooses an attainable value j of its z part on $Z_w$. Move to the premise D for $i+j$. The narrowed rectangle is nonempty and D is false throughout it. Fixing one argument at a time shows both sides of its miss equation have a single common vector $w'$ there. Thus the child $(D,w')$ is unique. Compute a representative of each side by elimination to find it. Binary decision trees of constant size for each choice give a binary acyclic game, with polynomial-length names including local tree positions and polynomial-time oracle.

Given a satisfying y, retain only $w=f_C(y)$ when present and follow its Alice choices, retaining all Bob options. Each resulting child still has its prescribed w because the narrowed rectangle meets this row. No A terminal occurs. This is a winning strategy of $O(S)$ positions. Symmetrically a satisfying z retains $w=g_C(z)$, all Alice options and its own Bob choices, avoiding B terminals, also $O(S)$. Apply **000175 Thm 1.2** (cited hypothesis: for any oracle-given finite acyclic 2-player game, naming a player lacking a positional winning strategy of size $\le s$ takes $2^{O(\log^8(2s))}\ell^{O(1)}$ time for oracle/name cost $\ell$). With $s=O(S)$ on a normalized proof (or after poly-time preprocessing in raw proof encoding length), naming Alice certifies $A$ unsatisfiable and naming Bob certifies $B$ unsatisfiable; output the opposite bit. No assumption is needed when neither side has a witness. Compressing each nonempty miss to bases (empty misses need only a contradiction) preserves annotations and gives polynomial dependence on variable count plus quasipolynomial dependence on $S$; unrolling yields the circuit bound.

**Boolean semantics.** Even on bits rectangle disjointness persists for these lines. But fiber feasibility can encode 3-SAT. Make a Boolean selector for each literal occurrence with exactly one per clause (sum one mod three), and force each selector at most its literal truth bit by a Boolean slack difference mod three. These are equations of a single miss. Moreover there is no universal bounded score split. Require in the conclusion miss $t_{ij}=x_i+y_j$ mod three on bits. This is exactly the union of the two cases all x zero or all y zero, with the indicated auxiliaries. Take premise misses all x zero and all y zero respectively. Along the branch taken by the all-zero point of any $k$ affine residue queries (comparing replies to those at the origin), the effective column profiles on either axis, including the $t$ contributions, have at most $6^k$ types. With more than $5\cdot6^k$ bits per axis, six equal columns can be turned on with no answer change on either axis separately. The two points require opposite premises. Thus the bounded split fails even adaptively.

**Rung 2.** A relation decomposes into rectangles disjoint on both axes exactly when any two row neighborhoods are identical or disjoint, by grouping equal nonempty neighborhoods. One hit $[y\ne0\bmod2][z\ne0\bmod3]$ on two bits has miss neighborhoods $\{0,1\},\{0\}$. For k disjoined such hits, the miss is set disjointness. The $2^k$ complementary pairs $(A,\bar A)$ need distinct all-miss rectangles since for unequal A one cross pair fails. These failures concern only this reduction.

## 6. PROVED — A switch reduction for Frege. OPEN — The numerical board bound

Here OPHP means the rectangular perfect-matching clauses (exactly one incident edge at each vertex). Use sides $n,n+g$, $g=a6^s>0$. Consider fixed depth D Frege with bounded rule templates as in 000170. Each inference including its premises uses one prime, with unrestricted reuse and switching. Thus a shared line is syntactically ordinary $AC^0$ (take AND, OR, literal negations after pushing negations for the tree analysis). Size S counts symbols, padded to at least n. This interface condition matters. An inference containing both primes is not covered.

Put $t=\lceil\log(2S)\rceil$, $n_0=n$, $n_{i+1}=\lfloor n_i^{1/8}\rfloor$ for D rounds. Assume $g\le n_D$, $t\le n_D^{1/8}$ and n sufficiently large for D. Then **some** single-prime system has a depth $D+O(1)$ refutation on sides $v,v+g$ with $n_D-t\le v\le n_D$ of size $S'=S^{O(1)}n^{O_D(t)}$. The overhead is independent of switch count.

**Common restriction.** A query at an unmatched vertex chooses an unmatched partner, recording the edge and setting competitors to zero. A tree path is therefore a partial matching. Literals cost one query. Simplify shared formulas bottom up. An OR of children with trees of depth at most t is witnessed by any accepting child path, a term of at most t matching edges. For AND use the rejecting paths and interchange truth values. A canonical decision tree takes the first compatible term in fixed order. If none remains, reject the OR. If it is already present, accept. Otherwise query both endpoints of every fresh edge, skipping already answered vertices, then accept if realized and repeat if not. At every leaf one term is present or every term conflicts.

Keep the term list fixed before each restriction, including indices of already pinned edges. On sides $N,N+g$ choose a uniform partial matching of size $r=N-u$, $u=\lfloor N^{1/8}\rfloor$, $g\le u$. A depth at least t gives a deterministic choice of bad path prefix ending after the first batch reaching t queries. Let j count the total fresh **term** edges in these batches. Then $t/2\le j\le2t$ since each batch costs between its fresh count and twice that count. Plant those edges in the original restriction. They form a matching disjoint from the restriction and later batches avoid all earlier path vertices because both endpoints were queried. Record batch sizes, fresh indices inside each term and the actual path partner choices by indices among at most $2u$ remaining vertices. There are at most $(32tu^2)^j$ such records by compositions, at most $t^j$ index lists and at most $2j$ choices of partners.

Decode by finding the first present term, removing its recorded fresh edges and installing the recorded path answers, then iterating. Indeed all earlier terms conflicted already before planting, and the selected term is now present. To index path partners when future planted edges are still hidden, use the ordered sets of vertices **unmatched in the planted matching**, augmented by already removed planted endpoints, excluding vertices used by the decoded path. No path partner from this batch is on a future planted edge. Use this same convention in encoding. Finally erase the decoded path to recover the restriction. The ratio of counts of matchings of sizes $r+j$ and r is at most $(2u^2/(r+1))^j$ by consecutive ratios. Thus failure probability per gate is bounded by
$$
 \sum_{t/2\le j\le2t}(64tu^4/(r+1))^j .
$$
It is below $1/(2DS)$ for large n since $t\le N^{1/64}$ and the base is $O(N^{-31/64})$. Choose successful restrictions round by round for all shared gates, skipping predetermined queries in earlier trees. Each restriction leaves the same gap g.

**Replaying proofs.** On the final board each leaf implication from its path conjunction to the gate value has a small ordinary bounded-depth Frege proof from the board. For literals use incident exclusions. Induct by gates. A present term supplies a child implication. If no term survives, branch through each child's tree separately. An incompatible path contradicts an incident exclusion, and every compatible leaf gives the required child value by induction. Combine those values by the gate truth table (restore the original parentheses and polarities). The same reasoning applies after further matching pins. To spell out branching, at a prefix P and queried vertex use the incident totality clause and the implications $P\wedge x_e\to H$ for possible partners. Excluded partners give these implications by conflict. Combine by binary cases along the totality disjunction, deriving $P\to H$. Prefixes are single conjunctions, and the auxiliary lines only place a constant number of connective layers around subformulas, path conjunctions and subdisjunctions. This uses the usual fixed Frege proofs of binary tautologies by substitution. No deduction theorem nested down a tree is required. Pinned original board axioms specialize to current axioms with constants or truths, removable by binary identities. With at most $(2n)^{O(t)}$ paths per gate, even pairs of paths and all such replays cost $S^{O(1)}n^{O_D(t)}$ using DAG reuse.

Take the earliest exported line with a false leaf, counting the final false constant as an export. Pin its path. Earlier imports have only true leaves and are now derivable by the preceding argument. Replay the producing prime's proof up to that line, replacing imports with these derivations. Its false leaf gives the contradiction. This proves the reduction.

**Rank test.** Apply **000170's rank theorem** (cited hypothesis: for any prime-$p$ depth-$d$ Frege system with bounded rule templates, filtered spaces $Q_i$, degree-$c$ interpretation, and survivor rank $\rho$) to the replay:
$$
 \rho(k,k+H)\le 2(S')^2p^{-l}\max_{k\le i\le k+H}\dim Q_i,
 \quad H\ge Cc((p-1)l)^{d+1},\quad l\ge1.
$$
Indeed disjoint error indicators factor their direct sum through the middle degree by summing and then multiplying by each indicator. The hash choices for a fixed child are disjoint. Prefix conjunctions telescope separately per inference, so no extra degree is charged per line. Violating the display on every survivor for both primes suffices. For example, suppose for some $\epsilon>0$ every such v in both primes has parameters at $l=\lfloor v^\epsilon\rfloor$ with rank ratio at least $2^{-l/2}$ for the replay depth. Then $\log S=\Omega_D(\min\{n_D^{1/8},n_D^\epsilon/\log n\})$ by the display and the bound on $S'$ (constants may depend on $\epsilon$). The staged excerpt gives no such lower estimate. Divisibility of g alone is no rank estimate. Steering on Boolean gadget fibers does not preserve raw matching pins (a row sum is forced to one in both fields). The common restriction replaces steering here. A numerical survivor estimate, general mixed gate transfers and unrestricted $AC^0[6]$-Frege remain **OPEN**.
