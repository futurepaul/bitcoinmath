# Seam 63N · Private carriers, common rows and width-four replay

Stage 1 · Lane N · base `1ced93af6` · [exact probe](probe_seam63n.py). Logs are binary. The LP example and finite replay examples have separate inputs. The path construction uses the original pointer–color inputs.

* **Stored SP.** There is a uniform linear feasibility test for a fixed pattern of cancellations, even on a DAG. Private carriers in a width-four tree give a sharp counterexample to universal low queried rank. Even arbitrary internal domination costs at least $2^n$ cells without proactive address tests. With $k-1$ distinct address tests available the exact optimum is $(k+(n\bmod k))2^{\lfloor n/k\rfloor}$. Minimum rank over all proof-test strategies is $n$.
* **Semantic DAG.** A linear number of additional binary inferences on top of **any** closed proof creates genuinely routed, strictly shrinking high-price intervals. Almost every column admits a common row surviving every public patch along the path. Every subset of the steps on such a row has joint mass at least $q^{-3k-5}$. This refutes a pathwise inference from collision-only closure, including one using the sink transfer without a product estimate. Proof minimization and an existential choice of useful paths remain possible.
* **Replay.** The ten-name proof closes under every proper signed identification. A counting argument raises the lower endpoint to nine for a class of guard proofs with the same antipodal ending. The unrestricted interval remains **$[7,10]$**. At width four, a single extra quaternary per query suffices with failed quadruples. With only triple seeds, even all quaternaries can fail. Above a full quartic base the exact next window in a chain family is **$4h$**.

## Loop 1 · Use the rank rule as a linear feasibility test

Use the scalar coverage model of [59N, Loop 3](../seam_59n_superpoly_fresh_slots_and_uncapped_arb_width_sp/SEAM_REPORT.md), and the sufficient rule and rank convention in [62L-C](../../lean_round62l/REPORT_62L_C_LANE_60N.md). The input domain $D$ is finite, with rational slacks. At every reached vertex the scalar is nonnegative on the true store. Search must cover its **entire nonnegative slice** in the current cell $C$, including points outside the store. Each LP leaf starts with actual store and input/box multipliers witnessing a negative constant on the original real space. No cell equations go into this LP.

**Convention.** Give every retained occurrence its own coordinate, even for equal affine functions. Inherited means the exact vector obtained from the specified dual, transfer, zero extension, deletion or normalized sum. A linear identity of evaluated forms never licenses changing an inherited zero. A separate recoding names the old vector, new nonnegative vector on available occurrences, and its comparison. In particular a zero bypass after a recoding uses the **new** answer coordinate. The check below allows separate edge recodings of a common child scalar. They preserve access to that one child's search.

Let $S_v$ denote the list of retained slacks and $E_v=p_v S_v$ the scalar computed at $v$. Enumerate a preliminary set of proof tests, partition by their outcomes and restrict from the root. Track origins when dropping marked true answers. Enumerate a common span $W$ of test differences on $D$ including the preliminary tests. On each surviving cell, enumerate which child is used at bypasses, and otherwise keep both. For each used incoming edge to child $u$ choose $z\ge0$ on $S_u$ and $\alpha>0$ with
\[
 zS_u\le\alpha E_u\quad\text{on }C.                                 \tag{1}
\]
Kernel recoding uses equality on the ambient affine space. For the linear test set $\alpha=1$ and leave positive rescaling of the whole child's computation to the variables below. On a tree any positive edge scale can be absorbed this way by scaling the entire child subtree. On a shared DAG this restriction can lose solutions. Alternatively fix independent positive rational scales in advance and enumerate them. One must not treat $\alpha p_u$ as jointly linear.

At a true answer remove its term from $z$ and pass up the remaining coordinates. At a zero answer transfer the other coordinates unchanged. Both transfers extend by zero where needed. At an ordinary merge impose the **same** answer weight $c_v>0$ on the two edge vectors, write their forms as
\[
 H_0+c_v t,\quad H_1+c_v(-1-t),\qquad
 E_v=H_0+H_1.                                                       \tag{2}
\]
Here $p_v$ is the actual sum of the two old-coordinate vectors after deleting the answers. This is $c_v$ times the normalized sum in 60N. The parent needs no prescribed scale. If only one fixed scale is allowed at a child with several parents, include the chosen edge scales when checking feasibility. The two edges may be divided by their respective positive answer weights in a normalized solution, adjusting the edge scales as well.

For every point $x\in C$, guess either a common weak sign for $H_0,H_1$ there or two integers $j_0,j_1$ and impose
\[
 j_i c_v\le H_i(x)<(j_i+1)c_v,\qquad
 H_0(x)+H_1(x)<(j_0+j_1+1)c_v .                                   \tag{3}
\]
These are linear rows for fixed guesses. A finite search caps the integer guesses, then increases the cap if desired. A useful unconditional subroutine is to enumerate subsets of occurrence coordinates allowed at each transfer and require all allowed old slacks at each merge to have a common weak sign pointwise. This removes the floor guesses altogether. It is valid to drop an unwanted positive contribution only after verifying (1), for example by subtracting true terms or moving along a kernel. A support restriction is an LP constraint, never a free change of divisor.

At a pivot outside $W$ impose this disjunction at every point. At one inside $W$ one can just branch and restart, or allow the exact cover test. Indeed for $e_i$ the forms in (2) divided by $c_v$, the only obstruction is
\[
                 e_0<0,\qquad e_1<0,\qquad 1+e_0+e_1\ge0 .          \tag{4}
\]
Its negation is another finite union of linear conditions. At (4) the two old parts divided by $c_v$ have opposite strict signs and their fractional parts sum to at least one, by integrality of $t$. Thus (3) or the sign alternative suffices. The new child slice maps into the old one by (1). Induction gives the new parent cover, without asserting preservation of any previously prescribed parent slice. If that is wanted, impose it separately. At the empty root the scalar is zero.

All strict homogeneous inequalities of a fixed finite system can be made weak with unit margin by common scaling, taking the leaf contradictions to be at most $-1$. Rational elimination now decides the fixed pattern. One finite version tries all preliminary sets, prunes, and requires (3) or the sign alternative on every remaining merge. A second version enumerates adaptive trees of proof tests inside $W$, testing all terminal cells with the same shared $W$. Taking all tests is a fallback. There is no complexity guarantee for the enumeration. A proof with $M$ different queried tests and $\dim W=d$ uses at most $\sum_{j\le d}\binom Mj$ nonempty cells by 62L-C, regardless of the rank of unused proof pivots. The sweep and column-rank conditions of [60N, Loop 2](../seam_60n_lp_branch_cost_and_collision_closure_rcp/SEAM_REPORT.md) still apply for the pointer–color consequence.

**Control.** For the shared $s$ example of 60N, mark $s\ge0$ and delete the true term before merging. The nonnegative side has normalized old parts $-g,-s/2-g$, the other side only the first repair. This gives two cells of rank one for arbitrary $n$. The different internal strategy changes $(1,0)$ to $(3,2)$ or $(0,1)$ to $(5,6)$ on $(s,-s)$ **after** fixing the first main test. Both preserve the affine scalar and change support. Its extra gap has children $-1/2,-1/2$ and parent zero. The checker must keep the boundary in (4). Neither example certifies a uniform small $W$.

## Loop 2 · Exact cost even with arbitrary internal recoding

Replace $a,b$ of 60N by **private** bits $a_i,b_i$ at every gadget. Set $s_i=a_i+b_i-1$, $g_i=1-y_{i-1}+y_i$, $y_0=1,y_n=0$. The domain is the full Boolean cube. Use the box and, suppressing $i$, the six nonnegative input slacks
\[
 1-2t-s+2g,\quad 2t-1+s+2g,\quad
 z+2w+g,\quad z+2(1-w)+g\quad ((z,w)=(s,u),(-s,v)).                \tag{5}
\]
Query the $y$'s until a zero, keeping the last one on continuation. At $i$ retain $y_{i-1}-1,-y_i$ when present. Their sum is $-g_i$. Test $s\ge0$, then $-s\ge0$ on success. On either failure keep just the guards and $-1-z$, and split on $w$. On double success split on $t$, retaining only the guards and $(s,t-1)$ or $(-s,-t)$ at the respective leaves. The tree has $12n-1$ vertices and maximum width four for $n\ge3$.

At main leaves take $z+2d-2g$ for these two pairs $(z,d)$. At repairs take $2(-1-z-g+d)$ for $d=w-1,-w$. Add the matching input in (5) and, at a repair, the box sum $1+z+g$, to get $-1$. The width-three input-clause expansion in 60N, Loop 1 works separately per index. For the first pair use the two row clauses separately on $a,b$ with common $t$ and guard literals. For the repairs duplicate $w$ by an equality-constrained copy. Long clauses split using fresh bits. All witnesses below use $a=b=(1+s)/2$ when the first pair matters, and extend through the equality and private split bits. This construction is independent of pointer–color.

Allow any new dual on each restart, any (1) at every transfer including after a merge, any successful zero or true-answer pruning, and any proactive tests **from the proof**. Recompute on entire current cells. Count address tests by the number of distinct $y_j$ queried across the whole outer tree. All other proof tests are local. The next lemma even allows replacing a scalar by any nonnegative store combination whose nonnegative slice is covered by the same child search.

**Demand lemma.** Write $Y_i$ for the staircase $y_j=[j<i]$. A successful cell meeting $Y_i$ must query $t_i$ or one of $s_i,-s_i$ along its defining path. Merely querying repair bits does not suffice.

Suppose otherwise. On $Y_i$ every other gadget is inactive, $g_j=1$. At any of its leaves all retained values agree with an LP-feasible point. Use the given inactive coordinates and fill the active gadget by $s_i=0,t_i=1/2,u_i=v_i=1/2$. Every inactive input holds on the box. Thus the original leaf scalar is strictly negative, by the dual. This conclusion also holds for expanded clauses since the inactive pairwise clauses hold with a whole guard unit. At $i$ choose Boolean $s_i=0$. The repair leaves there also have matching LP projections, using $t_i=1/2$ with the tested repair bit as given. LP extensions need agree only on the retained slacks, even when the Boolean cell fixes other coordinates.

A successful root must therefore use a main leaf of gadget $i$. Indeed its cover at that point descends to a nonnegative original leaf scalar, and every other possibility was excluded. In particular one cannot bypass the gadget at an ancestor by assigning a zero coefficient. At its main split, both projections
\[
            (s_i,t_i)=(-1,1),(1,0),\qquad y=Y_i                     \tag{6}
\]
belong to this same cell, since all tests elsewhere or on private repair bits allow both. Both main leaf scalars are strictly negative at both projections. Take the indicated $s_i,t_i$ with $u_i=v_i=1/2$ in the LP. The two leaf stores read neither repair bit. The strict negativity persists under arbitrary (1). At the main vertex the only available slacks are the guards, $s_i,-s_i$. **Every** candidate scalar there is $\lambda s_i$ at (6), hence nonnegative somewhere. This rules out even a one-child bypass or a differently weighted parent. The contradiction proves the lemma. Geometrically the two store-evaluation vectors average to zero. In general, for a nonempty finite set of bad store-evaluation vectors, a nonnegative combination strictly negative on all of them exists exactly when their convex hull misses the nonnegative orthant. Necessity follows by averaging. For sufficiency strictly separate the compact hull from the closed orthant. The separating functional bounded below on the orthant must be nonnegative and its infimum there is zero. This is a local obstruction independent of all dual choices.

**Price the escapes.** Let $k-1$ be the actual number of distinct address queries, $1\le k\le n$. They partition the staircases into consecutive classes of lengths $d_1,\ldots,d_k$. Hold all nonaddress bits fixed. Staircases of one class necessarily reach the same leaf, including under adaptive query orders. For counting, independently choose fair $t_i$ and fair $a_i=b_i$ for each gadget, fixing all other nonaddress bits. This restriction is only a counting measure. The demand lemma used the whole cell.

For each outer leaf let $J$ index the staircase classes it meets. Its path fixes a fair bit in every gadget of those classes. The set of sampled nonaddress strings sending any of these classes to it has mass at most $2^{-\sum_{j\in J}d_j}$. Charge $2^{d_j}$ times that mass for each class using it. The leaf receives at most one since $\sum_{j\in J}2^{d_j}\le2^{\sum_{j\in J}d_j}$ for positive lengths. Each class pays its full charge. The differences of the address tests and one queried local direction per gadget are independent on the original cube. Therefore
\[
 N\ge \sum_j2^{d_j}\ge(k+r)2^f,\quad n=kf+r,\quad 0\le r<k,
 \qquad \operatorname{rank}\ge n+k-1.                              \tag{7}
\]

Both minima are achieved together. Balance the lengths. Locate a bracket with endpoints one and zero by binary search on the selected address boundaries, keeping the left subinterval on zero and the right on one. This works even on nonmonotone strings. It has $k$ outcomes. Compile only that bracket, querying all its $t$ bits. At a fixed right zero the continuation is pruned. At a fixed left one the suffix uses only its left guard, which is deleted at that true answer, so every earlier address can be bypassed with coefficient zero. At each fixed main split the matching repair and main forms cancel to $-3g$, the unused sign has inherited weight zero. Address merges have nonpositive old parts. This gives exactly the sum in (7) and just the stated directions. Balancing follows by moving a unit from a longer part to one shorter by at least two. More allowed cuts cannot hurt since splitting a part never increases the sum.

Without proactive address tests, address merges cannot exhibit (4) even after recoding, since their old slacks are nonpositive. Thus the minimum is $2^n$, including unrestricted internal domination. With unrestricted proactive proof tests the minimum is $2n$, yet the shared rank must be at least $n$. More precisely, under a total queried-rank budget $d\ge n$ use $k=\min(n,d-n+1)$ in (7) to obtain the exact minimum over these policies. Every additional address direction spends one rank beyond the unavoidable private directions. This proves neither an exponential optimum for proactive replay nor a lower bound against arbitrary external affine partitions, new stores, or proof rewriting.

## Loop 3 · Collision-only paths with a large common atom

Return to [60N, Loops 3–4](../seam_60n_lp_branch_cost_and_collision_closure_rcp/SEAM_REPORT.md). Take $q$ a large power of two, $k=q+1$, $m=q^a$ with fixed integer $a\ge16$, rows $X=[m]^k$, uniform columns $Y=[q]^{km}$ and $U=|X|$. Use the one-hot crossing with prefix gates evaluated. Only collision inputs can fail there. Let
\[
       T=q^{3k},\qquad h=k\log q,\qquad M=q^{3k+5},\qquad
       b=\lceil(a+2)/3\rceil.                                      \tag{8}
\]
A semantic vertex is described by its falsity ambient, an intersection of at most two oriented affine tests. Its two earlier premises must cover that **whole** ambient on Boolean assignments. A demand arrives from a parent slice under fixed priority. Price is the maximum number of demands with both crossed pairs outside the ambient for every two. This construction uses root arrivals.

Code a row value $R\in[0,M-1]$ by $3k+5$ base-$q$ digits of the first $\lceil(3k+5)/a\rceil$ addresses. Each digit is a linear combination of the corresponding selector indicators. Code $D$ of the same range by the colors at $3k+5$ distinct cells in the last position, using linear combinations of their indicators. Each row value is attainable while avoiding all these cells in the selected row. $D$ is uniform. Off the crossing the same affine forms are still integral, which is all the semantic check requires.

Set $\Delta=R-D$. Start with the interval $[-\lfloor h/2\rfloor,\lfloor(h-1)/2\rfloor]$ and delete the left endpoint, then the right endpoint, alternating until $[0,0]$. Use the $h$ ambients
\[
              A_j=\{L_j\le\Delta\le H_j\},\qquad
              H_j-L_j+1=h-j,\quad 0\le j<h .                       \tag{9}
\]
A full root splits off $\Delta<L_0$. The remaining ray splits off $\Delta>H_0$, entering $A_0$. Each subsequent split covers $A_j$ by its deleted singleton score and $A_{j+1}$. All these partitions are exact on every Boolean point and both sides occur on the crossing. There is a unique route into the nested intervals.

**Close every exit.** Take any closed binary width-two semantic refutation of the original inputs. Use its full root's two premises as the premises of each exit (including $A_{h-1}$), reusing their subproofs. Their union covers the Boolean cube, so every new inference is legal. Discard the old root. This adds only $O(h)$ vertices and no input. For unconditional existence, an exhaustive Boolean decision tree is such a base proof. Encode a partial assignment by the single test that its sum of literal mismatches is zero, split on the next bit, and use an actually failed input at a full assignment. A unary inference may repeat a premise. The construction also works conditionally over **any** short proof. It makes no unconditional assertion that such a short proof exists.

**Price and public patches.** At each $A_j$ take $R=D=0,h,2h,\ldots<M$. Both crossed differences of distinct witnesses have absolute value at least $h$. Thus every price is at least $\lceil M/h\rceil>T$. The two coordinate orders are by increasing and decreasing $R$, breaking ties in fixed blocks. Write $d_i(x)$ for one-based rank and $c_i(y)$ for cut length. With $T$ quantile landmarks $F_i$ of the cuts, set
\[
 R_{ji}(x)=\{d_i(x)\le c_i(y),\ [d_i(x),c_i(y)]\cap F_i=\varnothing\}.
                                                                    \tag{10}
\]
As in 60N, each event has probability at most $1/T$ for fixed $x$. Indeed the segment of the ordered cut sample from the given rank to just before the next landmark contains no marked sample position. At each high-price vertex allow both sets of landmark orders and $T$ arbitrary further public orders. A maximal prefix in the ambient is nonempty only if its first row belongs. For one fixed first row this can happen on at most $h-j$ values of $D$. Even allowing all $3T$ orders, at most $3T(h-j)$ codes are touched. Count (10) separately. Any landmark in $[d_i(x),c_i(y)]$ gives a landmark-order prefix covering $x$ when both signs pass, by putting the indicated initial segment first in the other order. Thus avoiding all nonempty prefixes suffices for both events.

Consequently for any public choices at least $M-3Th(h+1)/2$ column codes have **no** public arrival on the path. For each such code $u$, fix one row $x$ with $R(x)=u$ avoiding all reserved cells. Every column with $D=u$ routes at $x$ along the whole path, and every such arrival is residual. Even for the full path
\[
 \Pr_Y\!\left[\bigcap_{j=0}^{h-1}(R_{j1}(x)\cap R_{j2}(x))\right]
                         =1/M>T^{-2}\ge T^{-b}.                   \tag{11}
\]
The equality uses both cuts at the final singleton. Any subset has at least that mass. The fraction of good columns tends to one. Conditional on $D=u$ the selected colors can still be varied freely. No particular collision input, or label on at most $q$ selected cells at this row, works throughout the atom.

This example uses strict shrinking, real exits at every step and full-product columns. The affine directions are reused. Closure allows **all** the exits to have the same two earlier premises, so an unrestricted maximum over paths also prices avoidable work. The example does not force the first rainbow proposal in 60N to use these vertices. It refutes the uniform path estimate, leaving open whether some suitably chosen paths in a small proof must obey it.

## Loop 4 · The sink estimate after paying its coefficients

Fix one row and a list of $s$ steps. Use the success indicators $I_i$ of the two-cut events in (11), or just one necessary cut per step, and take **misses** $F_i=1-I_i$. Compare the actual law to the independent product law with the same one-coordinate marginals. Let $\rho_i=\Pr[I_i=1]\le1/T$. We need a lower bound for the union of misses. Following [60X, Loop 1](../seam_60x_syntax_past_table_log_and_uncapped_depth2_ac0p/SEAM_REPORT.md), order the steps and orient any graph forward, maximum forward degree $w$. Let
\[
 Z=\sum_i F_i\prod_{j\in N^+(i)}(1-F_j),\qquad
 P=1-\prod_{\ell=1}^B(1-Z/\ell)^2 .                               \tag{12}
\]
Here $B$ bounds the number of induced sinks on **the reference support**. The last miss is a sink, so $P\le{\bf1}_{\cup F_i}$ everywhere, with equality on the reference law. The bound $B=s$ always works. A complete graph gives $B=1$ on both laws. The polynomial above uses exact interpolation instead of an approximation error. Multilinearize using $F_i^2=F_i$. The degree is at most $d=\min(s,2B(w+1))$ and the absolute coefficient sum is at most
\[
 L=1+\prod_{\ell=1}^B(1+s2^w/\ell)^2 .
\]
Indeed the norm of $Z$ is at most $s2^w$, and multiplying, collecting and multilinearizing cannot cost more than the product of norms. If every nonempty product of misses up to degree $d$ differs from its reference expectation by at most $\eta$, comparison term by term gives
\[
 \Pr[\text{all successes}]\le\prod_i\rho_i+L\eta .
 \quad\text{Require}\quad L\eta\le T^{-b}-\prod_i\rho_i .           \tag{13}
\]
With $s=b$ the right side may be zero. With $s=b+1$ there is slack $(1-1/T)T^{-b}$ or more. For a clique one can use $Z$ itself since both laws have at most one sink. Its collected expansion has exact norm $2^s-1$, one term per nonempty subset, with its least index as center. For the path in (11) with $s\ge b$, even this exact test has some product error at least $(1/M-T^{-s})/(2^s-1)$. The full signed difference is too large regardless of the bound used on individual products. Zero marginal error and one sink do not supply the needed estimate.

**What would suffice.** On a graph with $V$ vertices one may replace the two children of any vertex by any two strictly earlier premises whose ambients cover it on the whole Boolean cube. Fix the choices before the sweep and recompute demands, prices and patches. The hypotheses and descent in 60N then hold for the replacement graph with at most the same $V$. This removes the entire example of Loop 3 by taking its two common exit premises at the new root. A sufficient invariant is a choice of such covers and public orders for which, outside exceptional column mass $\delta$, the residual-path witnesses from the descent are covered by row/path events with the **sum** of the bounds (13) below $1-2^{-p/2}-\delta$, where $p$ is the 60N spread exponent. That contradicts 60N (12) under its size hypothesis. Concretely, if every needed event costs at most $T^{-b}$ then, writing $M_*$ for the number of high-price vertices, one needs
\[
            M_*\,2^{h-1}U T^{-b}\ge 1-2^{-p/2}-\delta .             \tag{14}
\]
For $\delta=0$ this gives at least $q^k$ high-price vertices for large $q$. This follows by counting the first vertex, edge choices and common row. No pointwise bound is required on wholly discarded paths. What is missing is control of the joint errors **for paths still needed after choosing covers**, or another bound on the total mass of those witnesses. The raw path length and collision-only validity do not give that control. In particular the high-price vertices here cannot be dismissed for occurring only on off-root demands, but they can be dismissed for having a common earlier cover.

## Loop 5 · Count witnesses in the ternary search

Use the width-three rules of [58N, Loop 5](../seam_58n_global_closure_past_branch_count_and_width3_replay_rcp/SEAM_REPORT.md). Words name true signed letters. Ban a conclusion's falsity together with one true witness per premise, including zero premises for axioms. Add all impossible or individually input-failing words of size at most five **before** erasing permanent facts. Propagate units, simplify and close the binary consequences and their allowed directed substitutions. On each eligible seed through size two, solve all surviving residual words of length at most three together, import every backbone literal, and repeat. Permanently learn failed seeds and restart. Call this $W_0$. The $W_1$ control adds each single residual quaternary separately, pooling imports, with emptiness before clash. Live names are counted before identifications.

**A lower bound for an entire ending.** Use $g$ guard names and three separate payload names. Suppose there is an internal system of guard bans of length at most four whose models make four signed guard triples $B_i$ true as ORs. Assign the eight payload corners $Z$ to four antipodal pairs. Require the terminal bans
\[
                  (v,Z)\quad\text{for each }v\in B_{i(Z)} .         \tag{15}
\]
Allow further constraints, provided all mixed guard/payload pairs are eligible. Then an initial stall requires **$g\ge6$**. This includes arbitrary internal networks of guarded transitions with the stated implication, with no path-length bound.

Fix one payload bit positive and in turn pin each signed guard. For each trial take the final visible models projected to the guard coordinates. Every terminal word is visible or discarded, so each such assignment falsifies one of the four $B_i$. If $g\le5$, a second fixed guard would expose the entire internal system. That would be inconsistent with (15). Thus in a stall no further guard is fixed. Each of the $2g$ projected sets has size at least two, since $g\ge3$ and every remaining guard takes both values.

The projected sets are disjoint. Opposite pins are incompatible. For distinct names, an assignment in both sets would satisfy every internal word. Each word of length four meets one of the two names when $g\le5$, and shorter words are always tested. A simplified or discarded word is still satisfied by an extending model. But the assignment falsifies one of the four triples, impossible. Counting the union gives
\[
                       4g\le 4\,2^{g-3},                           \tag{16}
\]
false for $3\le g\le5$. With six guards a single word can avoid both names. This is precisely where the disjointness proof stops.

**One-step predecessor test.** Suppose further that every $B_i$ follows directly from an initially visible OR $A_i$ by the bans $(u,-B_i)$ for $u\in A_i\setminus B_i$. Assume no sign of $A_i$ opposes one of $B_i$, and all payload pairs are eligible. Then $g\ge7$ is necessary. Any two classes meet along a payload edge, since among two non-antipodal triples one can choose representatives at distance one. A shared signed letter between two $B_i$'s would be forced false by those two payload pins. This exposes the incoming transitions to both triples, making both true, a failure. Thus the twelve signed letters are distinct. With $g=6$ each name belongs to two classes with opposite signs. Pinning it either way makes both of those triples true by exposing their transitions. Any literal in $A_i\setminus B_i$ pinned true therefore makes **three** classes true, since its name is absent from $B_i$. With a payload pin only one corner remains, so all payload bits are imported. This forces the remaining block false and exposes its incoming transition, a failure. If there is no such literal, all $B_i$ are already entailed by visible ORs and any payload pin fails. This excludes nine in the one-step class. It does not assume that a longer path behaves as a single visible transition.

**All contractions of the 60N witness.** The probe reconstructs [60N (14)–(15)](../seam_60n_lp_branch_cost_and_collision_closure_rcp/SEAM_REPORT.md) in a fixed chain order. For $i<j$ replace $j$ by either sign of $i$, respecting negation. Delete inconsistent words, repeated letters and redundant supersets. The full scan is
\[
 \begin{array}{c|r}
 \text{signed identifications}&90\\
 \text{eligible seeds in first batches}&14667\\
 \text{failed seeds learned}&7818\\
 \text{empty-seed unsatisfiable checks after learning}&90
 \end{array}                                                       \tag{17}
\]
The last test is immediate for every quotient. Thus even the unsaturated substituted **word system** closes. Additional constraints, simplification and the binary rules cannot rescue it. A failed seed that now contains a ban can be skipped because its effect is already present. More generally any further signed identification preserves this refutation. Pull a model back through the map at each pass. An applicable visible word still has a visible image unless it becomes inconsistent, when it could not be violated by the pulled-back model. Forces descend until they clash or stabilize. A seed whose image is inconsistent gives a vacuous learned ban. This argument concerns syntactic quotients retaining the images of the displayed restrictions. It says nothing about a redesigned proof omitting some steps.

The independent implementations use incidence masks and explicit lists of assignments in opposite bit orders. They compare the entire list of passes, maps of query indices to imports or emptiness, merged imports and termination reasons. For the original instance all 201 seeds stabilize at $W_0$, with 139, 61, 1 ending after one, two, three passes. At $W_1$ there are 112 stable, 14 clash, 75 empty-query outcomes. In particular $(3,9)$ first imports $\{5,-10,-8,-4,-2\}$ and fails only on the next pass. Cross-checking these records with [Peel v3](../../meta/round51_b_mining_past_rl_crust/V3_UPGRADE_REPORT.md) used plain and cover for `ternary_full`, additionally transpose for `ternary_quat` at one, then cover for the 90 contractions including their post-learning empty seeds. All $5\cdot201+14667+90=15762$ traces agreed. The $W_1$ cover reused 2,078 of 3,339 query answers.

I also varied intermediate triples, shared sources and the choice of the third payload coordinate in branches. Those heuristic searches found no smaller certificate and provide no exclusion. The general seven-name lower bound from 58N and ten-name upper bound from 60N still give $[7,10]$. The count (16) narrows this to $[9,10]$ **only** for the specified ending, which includes the ten-name witness.

## Loop 6 · Width four requires distinguishing two windows

At width four use pre-erasure saturation through six, with the same witness selection, binary outer rules and full imports. Denote by $W_b$ the original ternary base with up to $b$ extra residual quaternaries per query. Denote by $V_b$ the full **quartic** base with up to $b$ extra residual quinaries. All maximal subsets are tried, queries are independent within a pass, and failed seeds are learned permanently. This distinction matters because a whole untouched link can now have length five.

**Completeness with failed quadruples.** For either $V_0$ or $W_1$, process any binary width-four proof in order. Try a line's residual falsity of size at most four, skipping already banned or inconsistent cases. Earlier nontrivial premise bans are now available. Falsifying the conclusion exposes all witness selections as bans through size two. At $V_0$ both premise clauses are visible, and choosing true witnesses gives immediate contradiction. At $W_1$, if both are quaternary, include the first. Every possible true witness of the second is then excluded, because some true witness of the first must exist. Those exclusions either conflict or are imported together, making the second empty at the next pass. If at most one is quaternary, one query sees both. A permanent true witness is erased in the selections and complementary tautologies always have a witness. Input failures are immediate. This learns at most one ban per proof line and ends at empty. With zero extras the same **local argument** fails on disjoint four-literal positive clauses and every cross-pair of witnesses forbidden. The binary part alone has both values of every variable. This control is a residual system, without a claim about global incompleteness for failed quadruples at $W_0$.

**Triple seeds.** For $h\ge1$ take eight disjoint chains of fresh positive four-bit ORs $G_{i,0},\ldots,G_{i,h}$ and four payload bits. Color the sixteen corners by their eight antipodal pairs. Require the eight sources, and use
\[
 G_{i,l-1}\longrightarrow G_{i,l}\quad(1\le l\le h),\qquad
 G_{i(Z),h}\longrightarrow -Z.                                     \tag{18}
\]
A link $G\to D$ supplies the four individual bans $(u,-D)$ for $u\in G$. The live count is $32h+36$. On any formal model, the sources force all final blocks true, excluding every payload corner.

Here are details ensuring these are genuine closed saturated proofs. Use two switch flags $\neg s,s\vee\bigvee G_{i,0}$ on a private switch per source. For every link use four flags $\neg u\vee\bigvee D$. Realize a flag as a single clause-sum sign derived from two private inputs, splitting after two literals or all if shorter, adjoining $p$ and $\neg p$ to opposite parts. These inputs have length one through four. A single input extends freely and both project to the flag. For each link conjoin the first $j$ flags successively for $j=2,3,4$ by the single sign
\[
                    j\sum_{d\in D}[d]\ge\sum_{i=1}^j[u_i].         \tag{19}
\]
This is exact on Boolean points. Infer $D$ from the full joint and $G$. Resolve the sixteen terminal clauses on successive last coordinates to empty. There are $80+32h$ flags with twice as many inputs, $3(8h+16)$ joints, eight source lines, $8h+16$ link conclusions and fifteen resolutions, or $327+128h$ lines. Private bits distinguish the inputs. Flags and joints have essential dependence on the indicated independent supports. Terminal corner polarities distinguish common supports, and complementing a joint would require every target false, unlike a flag or joint. Distinct switch bits separate the sources. All paid names are forced positive in order by the extracted words. Resolving complementary neighbors adds no consistent selection. Erasure leaves the source bans and the links.

**Saturation attack.** Charge at most one resource per named positive paid fact. Strengthen any touched private pair to its flag and any partial conjunction to its full link, costing one. An additional specified input tested for failure extends freely if untouched, and is covered by the strengthening otherwise. One switch flag can be met freely. Both cost two and require their source. This only strengthens the feasibility test on pins missing every displayed ban.

Activate blocks with positive pins or charged sources, propagating along charged internal links. A fully pinned negative source is excluded already. Four negative block pins leave at most two units. Activation would require the incoming link and a positive pin in its predecessor, already a displayed ban, or more units. Hence all active blocks can be made true, with inactive blocks false. With $j$ free payload bits, guard pins and charged resources cost at most $j+2$. For $j\ge3$ the terminal links alone cannot exclude $2^j$ corners. At $j=2$ four links leave no activation. At $j=1$ two different chains need two activations in addition to two terminal links, exceeding three. At $j=0$ the matching terminal joint leaves only one unit, so activation needs a positive pin in its last block, already banned. Thus the strengthened test has a completion. The binary theory is empty, and visible supersets or extra supersets can always be replaced by visible subwords or at most one extra apiece.

**Sharp thresholds.** With seeds through size three,
\[
 \boxed{\text{every } W_b\text{ stalls},\qquad
           \min\{b:V_b\text{ closes}\}=4h.}                         \tag{20}
\]
For a seed with $j\ge1$ payload bits free, at most $j-1$ chains contain a guard pin. Strengthen the guard pins by the remaining positive bit of any block with three negative pins. These reservations occur only on touched chains. Consider a $V_b$ query with $b<4h$, including after any subset of the reservations was imported. Choose a payload completion in an untouched class. All $4h$ internal words of that class are still quinary before extras, so one is missing. Keep its earlier blocks active, in the predecessor of the missing link using only the omitted guard, and turn the destination and later blocks off. Make every other chain active throughout respecting the strengthened pins. This works even with all terminal constraints imposed.

At $j=1$ both endpoints are available. At $j=2,3$ at most $j-1$ distinct corners are removed, fewer than half the face. At $j=4$ at most three antipodal pairs disappear. Thus every free payload bit varies. One can avoid any one additional class and still have some completion. Use that choice to vary any unreserved free guard in an active block. These separate witnesses prevent any other import on any pass. This proves stalling at $V_0$, hence even with all possible quaternaries at $W_b$.

Conversely pin three payload bits. All terminal bans are visible at $V_b$. For each remaining corner use one query with its $4h$ internal words. Its source forces the last block active, excluding that corner. The two queries clash or fail. The resulting triple bans cover the cube. Even at $V_0$ promoting **one** final block's falsity after a failed quadruple suffices. With that block pinned false, backward propagation contradicts its source. After learning, triple payload pins on any edge touching its class exclude that endpoint, then force the opposite corner whose own predecessor chain fails. This rules out the radius-one neighborhoods of two antipodes, ten corners. The learned bans are on payload triples and hence visible in the next round. Every remaining corner has distance two from the class, so a second batch of edge trials excludes all six by the same argument. Zero promotions stall by (20).

## Reproduction and hostile controls

The [standalone probe](probe_seam63n.py) uses integer masks, exact fractions and explicit errors. It checks 729 affine grid points, the active and inactive LP projections, 132 signed gap hits with 11 ties, 59,048 class-subset charges through $n=10$, and all ordered graphs on four indexed vertices. The interval sample has 256 codes, five levels and $T=4$. It leaves 175 unpatched diagonal codes and prices at least $52,64,86,128,256$. The first survivor has event sizes $3,3,3,2,1$. The probe compares the entire clique expansion under actual and independent laws. The width-four checks cover 504 face exclusions, 4,368 local link subsets and the complete two-premise local traces. The asymptotic arguments and arbitrary-proof generalizations are mathematical proofs, outside these finite checks.

Separately, on Core 7 I ran `tools/peel lp` with `trace=true` and round-tripped each certificate through its own calculus for $n=2,\ldots,8$. These are the **shared** carriers of 60N. The generated and rechecked certificates, cells, verdicts and branches agree. The checker performs two extra normalized-form identity checks per merge on input certificates. At $n=8$ the respective counts of domain tests are 9,219, 46 and 93, with 256, 2 and 4 leaves. The independent private-carrier calculation is in Loops 1–2. The [v3 engine](../../meta/round51_b_mining_past_rl_crust/windows.py) comparisons are described in Loop 5. The standalone replay needs no project imports.

From the repository root on Core 7,

~~~sh
P=rhofloor/sketches/blueprints/seam_63n_reexpression_past_lp2n_and_collision_paths_rcp/probe_seam63n.py
taskset -c 7 python3 "$P"
taskset -c 7 python3 -O "$P"
taskset -c 7 ./tools/mutate "$P" --seed 63 --limit 10 --check-opt --data-checks
taskset -c 7 ./tools/mutate "$P" --seed 63 --limit 10 --check-opt
~~~

The data option selects a separate mode. The first audit targeted **13/13** named obligations in both modes, including an early failure, a missing last-pass query, dropped imports, incorrect termination, occurrence replacement and norm cost. The final code sample killed **10/10** by exception in both modes. During development a weakened support predicate passed the positive examples. Negative support controls now reject it. A duplicated half-grid point and a truthy non-bit graph mask now fail exact alphabet checks. A strict-to-weak comparison on a product of nonzero signed letters was equivalent on its domain. The fixture now compares the actual signed products with their negative magnitudes. Normal and optimized stdout have SHA-256 `d2b6095787716ce409d738bd0898d49c2d7a3ca155abf2d348e50eab4f1ba12e`.
