# Seam 60N · Forced LP branches, collision paths and ten live signs

Stage 1 · Lane N · base `3c654bfbd` · [Exact probe](probe_seam60n.py). Logs are binary.

* A width-four stored SP tree with **$12n-1$ vertices** on separate clause inputs forces **exactly $2^n$** leaves in the scalar cancellation procedure of [59N, loops 3–4](../seam_59n_superpoly_fresh_slots_and_uncapped_arb_width_sp/SEAM_REPORT.md), even optimizing the LP certificates after every restriction. Splits have unit coefficients. One explicit certificate policy has only **one common nonzero residue function**. On pointer–color itself, low affine rank of the **queried pivots** gives an exponential proof lower bound with no cancellation depth hypothesis.
* For the original width-two semantic DAG, almost every column in any large test family requires a long path of high-price vertices **at one common row**. At every vertex both cuts lie in prescribed gaps of conditional probability at most $1/T$ for that row. This survives extra public orders chosen separately at every vertex. A joint probability bound on just a constant number of these events per path would force exponentially many distinct high-price vertices. The result excludes the two modes of 59N as a sufficient explanation of closure. Correlations still obstruct the unconditional count.
* The minimum for the full ternary oracle is in **$[7,10]$**. The new saturated proof has **170 lines**. In a separate linear-size family the exact extra-quaternary threshold is **$3h$** for every $h\ge1$, while one permanently learned triple suffices. Full failed-triple learning always closes at width three.

The LP example and the replay proofs use their own inputs. Neither unrestricted pointer–color lower bound nor a separation of complexity classes follows.

## Loop 1 · A shared fractional direction forces an independent pivot cube

### Procedure being lower-bounded

Use integer split slacks $t,-1-t$. A child stores its answer and a subset of the previous real inequalities. At a leaf require a nonnegative combination of the actual store slacks and input and box slacks equal to a negative constant. Its store part $E$ is the scalar passed up. No new restriction equations are available to the LP. On a domain where an answer is constant true, keep that child and delete the answer term. At a nonconstant split with zero answer coefficient on a side, use that side. Otherwise write the two normalized child forms as $e_0=F_0+t$, $e_1=F_1-1-t$, dividing each by its positive answer coefficient. Each $F_i$ uses only parent slacks. The proposed parent and the precise obstruction are
\[
 E=F_0+F_1=1+e_0+e_1,\qquad
 e_0<0,\quad e_1<0,\quad e_0+e_1\ge-1 .                         \tag{1}
\]
Test the whole current domain, including points outside the store. On obstruction query that split on the domain and start over on both answers. Any obstruction order, ties and new certificates are allowed. The procedure can even omit unused subproofs under the constant and zero rules. This is specifically the calculus above. Arbitrary extra queries, substituting fixed coordinates into the LP, changing the proof or proving a different scalar cover could give other costs.

### The stored proof

Work on the full Boolean cube. Take $n\ge2$, $y_0=1,y_n=0$ as constants and independent bits $y_1,\ldots,y_{n-1},a,b,t_i,u_i,v_i$ with $1\le i\le n$ on the last three families. Put
\[
 s=a+b-1,\qquad g_i=1-y_{i-1}+y_i .
\]
With indices suppressed, require all the following input slacks to be nonnegative at each $i$ in addition to the box constraints.
\[
 \begin{array}{ll}
 1-2t-s+2g,&2t-1+s+2g,\\
 z+2w+g,&z+2(1-w)+g\qquad ((z,w)=(s,u),(-s,v)).
 \end{array}                                                       \tag{2}
\]
A drop from one to zero activates a gadget. Then $s=1-2t$ and on Boolean points both $s$ and $-s$ must be nonnegative. Every assignment has a drop.

Query successive $y_i$ until the first zero, retaining only the most recent one on continuation. Enter gadget $i$ with $y_{i-1}-1,-y_i$ omitting constant terms, automatically entering the last gadget if necessary. These guard slacks sum to $-g_i$. Retain them throughout the gadget.

1. Test $s\ge0$, then on success $-s\ge0$, retaining $s$. On a failure of $z\ge0$ keep $-1-z$ and drop any earlier nonguard answer. Split on its $w$, closing at both leaves.
2. On double success split on $t$. The one leaf keeps $s,t-1$, the zero leaf keeps $-s,-t$, besides the guards. Thus the largest store has four signs. With five splits and six leaves per gadget this gives $12n-1$ vertices.

For the main leaves use $z+2d-2g$ where $(z,d)=(s,t-1),(-s,-t)$. Adding the corresponding first-row input gives $-1$. For a repair leaf use $-1-z+2d-g$ where $d=w-1$ or $-w$, adding the input with $2(1-w)$ or $2w$ respectively. To keep all repair cancellations integral, **add** $-1-z-g$ to that store part and $1+z+g$ to the input part. The latter is a sum of box slacks. The padded repair passes $2(-1-z-g)$ upward at its $w$ split. When $t$ is fixed, the active main leaf passes $z-2g$. At the corresponding $z$ split this cancels with the repair to $-3g$. The other old-sign split has a zero coefficient and is bypassed. Address cancellation is integral after normalization. At an unfixed $t$ the two old parts are
\[
           s/2-g,\qquad -s/2-g .                                  \tag{3}
\]
Their residues modulo one on the cube coincide and are the same across all gadgets. In this policy all nonintegral normalized old parts use this single residue. All Boolean answer slacks have absolute value at most two, with positive part at most one.

**Clause implementation.** Replace the first slack of (2) by the two clauses with literal sums $1-a+1-t+g$, $1-b+1-t+g$ at least one. Use $a+t+g,b+t+g$ for the second. Their respective slacks add to (2). For $1+z$ use the two positive or the two negative literals of $a,b$. Replace the second copy of $w$ in the repair clauses by a fresh $w'$ constrained equal to $w$ by two binary clauses. Add the appropriate equality direction to recover the old slack. Delete constant zero literals. Recursively split a long clause of literal sums $A+B$ after two literals into sums $A+p,B+1-p$ on a private bit. Slacks add, and $p=\max(0,1-A)$ extends a feasible box point. Thus all actual inputs have at most three literals. The first pairwise replacements can strengthen the LP, but **every LP witness below has $a=b=(1+s)/2$**, where the two individual slacks are equal. All witnesses extend to this version.

### Why dual rebalancing and pruning fail

For every leaf every retained coefficient is strictly positive in **every** certificate. Here are LP witnesses for deleting a single slack. Initially set $y$ to ones before $i$ and zeros thereafter. Only gadget $i$ is active. On the diagonal $a=b$ take all repair bits half and $t_j=(1-s)/2$ before setting any required leaf bit.

* Dropping the tested answer at a main leaf, take $s=0$. Dropping its old sign, take $s=1-2t_i$ for its prescribed answer.
* Dropping the tested answer at a repair leaf take $z=-1$. Dropping the old failure take $s=0$ and set the tested $w$ as prescribed.
* Dropping an actual guard, flip that endpoint, moving the unique drop one place. Keep $s=0$ at a main leaf or $z=-1$ at a repair leaf, and set the tested bit at $i$ as prescribed. At $g\ge1$ all of (2) hold throughout the box. The new active gadget uses the default values.

These witnesses concern the original LP even after domain restrictions. A zero weight would leave a real contradiction on the indicated feasible substore. Positive weights on guards survive every used cancellation or deletion up to their own pivot.

At any still free $t_i$, set $g_i=0$. Both $(s,t_i)=(-1,1),(1,0)$ have feasible LP extensions on the coordinates read by the two leaf forms, taking repair bits half. Hence **both** leaf forms are strictly negative at **both** projected points, independent of the multipliers. The parent there is a linear multiple of $s$, so at least one of its two values is nonnegative. Both projections occur on the Boolean domain even after fixing any other $t_j$. The fractional LP witnesses need only agree on the store coordinates. This forces (1), even for a reweighted nonnegative combination of the two old signs at that pivot.

No other pivot needs to be queried or can be used as an escape. The address and repair cancellations have only nonpositive old slacks, so $E\ge0$ forces both old parts zero. After $t_i$ is fixed, the branch retaining $s$ bypasses the $-s$ split, while the branch retaining $-s$ cancels there with only guards left and bypasses the $s$ split. The matching repair coefficient is positive. At every address split both children necessarily use their respective answer, since even the next gadget needs its left endpoint. Thus even with pruning a successful root requires solving every gadget. By induction the only domain restrictions are independent $t$ bits, and
\[
                   \boxed{N_{\min}=N_{\max}=2^n.}                  \tag{4}
\]
The displayed certificate policy in (3) witnesses the small residue description. The lower bound does not assume that policy. Querying the common $s$ proactively would be a different procedure. This obstruction applies to general short SP proofs, including trees. The existence of a short pointer–color proof is open.

## Loop 2 · Rank of the obstructing tests, without a depth cap

### Crossing and imported estimate

Use the original model of [58N, loop 1](../seam_58n_global_closure_past_branch_count_and_width3_replay_rcp/SEAM_REPORT.md). For a large power of two $q$, put $k=q+1$, $m=q^a$ for fixed integer $a\ge16$, $H=1+\log q$, $U=m^k$, $A=akH$. Require a selection among $m$ cells at each position and a color among $q$ at each cell, using the three equivalence clauses of each prefix OR and a final unit. Forbid two selected cells at different positions indicating a common color. On the one-hot crossing $X=[m]^k$, $Y=[q]^{km}$, evaluate the gates on their own sides. Only collision inputs can fail. Use uniform columns, and write $K_x$ for the $k$ selected cells, including their positions. Affine tests separate into row and column scores, hence give prefixes in fixed row orders.

For integer budget $B\ge1$ set
\[
 r=2^{30}qH(A+B)<m,\qquad p=8192(A+B),\qquad c=1+1/(8H).
                                                                    \tag{5}
\]
A pool $(P,Q)$ has nonempty $P\subseteq X$, pins $Q\subseteq K_x$ throughout, $|Q|\le q$, and for every nonempty $J$ the fraction with $J\subseteq K_x\setminus Q$ is at most $r^{-|J|}$. Use [56N, loop 1](../seam_56n_multibranch_matching_trees_and_closed_entrance_vc_rcp/SEAM_REPORT.md) with (5) as in 58N. A fixed partial labeling of at least $1/(64H)$ of a pool by subsets of $K_x$ of size at most $q$ satisfies
\[
 \Pr_Y[Q\text{ rainbow and every issued label collides}]\le 2^{-p}.
                                                                    \tag{6}
\]
A map valid on its issued domain has every label colliding. The fixed-map condition will matter also in loop 4.

Two useful details of the sweep follow. Inside rows with old pins $Q$ and weight $w\ge1$, while the remainder $F$ has more than $w r^{k-|Q|}$ rows, maximize $r^{|J|}|F_J|$ over free cell extensions, with fixed ties. Take the **whole** slice, label it by $Q\cup J$ and remove it. The empty extension beats full pinning, comparison with the empty extension gives size $>w r^{k-|Q\cup J|}$, and comparison with further extensions gives spread. Within the class the new pins name the slice uniquely.

For a fixed row order, delete earlier marks. At each remaining $x$ propose pins inside $K_x$ extending the old pins if some pool with them in the available prefix through $x$ beats that weight. Fix witnesses before testing columns. Mark failures only after this order. More than $w r^{k-|Q|}$ failures would give a maximizing slice of failures whose last row qualified. On an active prefix every proposing pool is inside the prefix, whether or not it contains $x$.

### Two ranks and one partition

For a fixed deterministic run of (1) on a proof of $L$ vertices, let $M\le L$ count distinct queried pivot tests over its **whole** tree. Put $d$ equal to the dimension modulo constants of their affine forms on $X\times Y$, and $e$ that of their column parts on $Y$. The latter is well-defined modulo constants by separation. One can bound these ranks in advance using any superset of the possible obstructing tests. For example at each possible normalized merge one can discard a test if throughout the domain
\[
 \{F_0\}+\{F_1\}<1\qquad\text{or}\qquad F_0 F_1\ge0               \tag{7}
\]
pointwise, with braces denoting fractional part. Indeed in (1) both $e_i$ lie in $(-1,0)$ and their fractions sum to at least one. The true split side needs a strictly negative old part and the other old part must then be positive. This includes the integral-side case and admits, for example, two residues $1/3$. One must cover **all** recomputations to use a static superset. The common residue in (3) gives no control of $d$.

Let $S\le (L+1)\operatorname{poly}(q)$ bound scalar slots in a successful compilation. With $B=\lceil 8(e+1)A\rceil$ and (5),
\[
 N\le \sum_{j=0}^{\min(d,M)} {M\choose j},\qquad
                          2NS\ \ge\ (m/r)^k .                      \tag{8}
\]
There is **no depth limitation**. Every feasible complete outcome string determines a leaf, and each leaf has a feasible string. On the finite product slightly shift the thresholds to remove ties without changing outcomes. The $M$ hyperplanes on $d$ coordinates make at most the displayed number of open cells by induction, since a new hyperplane splits at most as many cells as its induced arrangement has regions in one dimension less. In particular $N\le (1+M)^d$.

Suppose the second bound fails. Then $S,N<U$ (take $S\ge L$). Simultaneously record all test outcomes on all $U$ rows as a function of the column. At most $MU$ affine hyperplanes on $e$ coordinates suffice. Their open cells, after the same tie convention, cost $\le e\log(1+MU)\le B$ bits. On a heaviest cell each row goes to a fixed leaf. Partition rows accordingly and take whole slices in each class at weight $cS$. Their pin labels together cover more than $1-c/2>1/(64H)$ of $X$. By (6) some slice has rainbow pins on each retained column outside mass $2^{-p}$. Select one such slice on common mass at least $2^{-B-1}/U$, since the slices are disjoint. This gives a fixed product inside a successful domain, with a pool of size $>cS r^{k-|Q|}$.

For completeness, the scalar slots at a successful leaf of the procedure cover their nonnegative slices on that domain by (1), deletion of constant true terms and the zero rule. At an SP leaf the input part is negative there, so bisect its collected sum down to a negative input, with boxes never negative. This costs polynomially many single comparisons per SP leaf. Sweep all scalar slots children first at unit weight on the chosen pool. A proposing pool in an active prefix has no earlier marks. It is covered by the first available union of the two child maps, or by the actual input pair at a direct collision. Inductively those maps are valid. Thus (6) forces the proposed pins to collide outside the union of exceptional events. The full root's **own** active proposals now cover more than $1-1/c$ of the pool after all marks, so apply (6) to this partial map. There is no assumption that earlier marks vanished on the whole pool. The slot, proposing row and two child cuts or terminal identities give fewer than $2^{40A}$ fixed tests including the final map, since the compilation and pool are fixed and $S<U$. This contradicts the retained mass. This is where the extra factor $c$ in the initial partition is used.

Consequently for $e\le q^{\beta+o(1)}$, $0\le\beta<a-2$, and fixed $0<\epsilon<a-2-\beta$,
\[
            (L+1)N>q^{(a-2-\beta-\epsilon)k},\qquad
            (L+1)^{d+1}>q^{(a-2-\beta-\epsilon)k}.                 \tag{9}
\]
Indeed $\log_q r\le 2+\beta+o(1)$. In particular bounded $d$ gives an exponential bound, and $d=o(k)$ excludes polynomial size. Unlike a rank bound on every store this only involves tests queried during failed compilation. A long chain of thresholds of one scalar can have linearly many outcomes. A rank bound alone does not imply small depth for the prescribed pivot order.

### Adversarial change of rule

The proof of (8) also works with a preliminary partition by any chosen split tests. Include their forms in $M,d,e$ (using at most the $L$ proof tests overall) and count the leaves of the **new** procedure. On each cell of their outcomes, prune the proof from the root at those splits. At surviving leaves drop all retained marked answers before compiling. They are true throughout the cell, so the original store form dominates the reduced one there. This proves leaf coverage on the reduced nonnegative slice, without modifying the LP certificates. Every retained marked answer really is true because it was introduced by a corresponding split on a surviving path. One can mark all occurrences of a given split, tracking the origin of stored slacks. Apply the same scalar operations to remaining unmarked splits. In particular if every reduced compilation passes (7), the rank bound applies to the preliminary tests alone, regardless of the number of original bad pivots.

This change matters even on loop 1. Ask **only** $s\ge0$ first. On the negative domain only the first repair remains in each gadget, with the known answer dropped. On the nonnegative domain delete $s$ at the main $t=1$ leaf. The normalized parts at $t$ become $-g,-s/2-g$. The merge passes $-s/2-2g$, which after normalization at the $-s$ split combines with $s-1-g$ to give $-5g$. That merge is integral and the address cancellations are safe. Thus two preliminary cells suffice where (4) forced the whole cube. This is a countercheck on extending (4) to more general algorithms. I do not know how to find a low-rank preliminary family that works on all short pointer–color proofs.

## Loop 3 · Protect parts of a vertex and localize both remaining cuts

Work with the original pointer–color formula and a fixed binary Boolean-semantic DAG of $V$ nonterminal vertices including its full root. A vertex ambient is its falsity set, an intersection of at most two affine tests. Edges go to earlier premises. Every point of the entire ambient routes to a containing child, with a fixed child priority. Inputs are terminals. Use **all** such parent-slice arrivals as demands, including points off the root run. A vertex has price equal to the largest number of demands such that both crossed pairs of every two miss the vertex ambient. Work conditionally on any nonempty column family $C$, with prices recomputed there. Repeat a single test if needed.

Fix an integer $T\ge1$. As in [56N, loop 3](../seam_56n_multibranch_matching_trees_and_closed_entrance_vc_rcp/SEAM_REPORT.md), if the price is at most $T$, there are at most $T$ fixed orders whose maximal prefixes inside the ambient cover all demands. This two-test order lemma applies to partial demands. Use these orders at every such vertex. The root has a full order. Treat an empty list of tests as two constant true tests. Now give **every** vertex, even one of arbitrarily high price, further partial covers.

In coordinate $i$, let $d_i(x)$ be the one-based row rank, and $b_i(y)$ the cut length. Write $N_C=|C|$. In the sorted multiset of cuts take the values at positions $\lceil j N_C/T\rceil$, $1\le j\le T$, as landmarks $D_i$. For each landmark $l$ put the first $l$ rows of that coordinate first, ordering them by the **other** coordinate, then append the rest. Use the maximal prefix in the ambient. If $d_i(x)\le l\le b_i(y)$ and the other sign passes, that prefix covers $x$. Take both orientations. Allow also $T$ arbitrary additional fixed orders per vertex. The union of these public prefixes is determined by the two exact cuts. For every fixed $x$ the events
\[
 R_{vi}(x)=\{y\in C:d_i(x)\le b_i(y),\ [d_i(x),b_i(y)]\cap D_i=\varnothing\},
 \qquad \Pr_C[R_{vi}(x)]\le 1/T                                  \tag{10}
\]
are small. The possible cuts form a consecutive segment of the sorted sample containing no chosen position. Its length is at most $N_C/T$, also for ties, zero cuts and repeated landmarks. A demand outside the prefix union is called residual. It requires **both** events at its vertex and price $>T$. No multiplication of the two marginal bounds is valid in general.

A path of $h$ residual vertices means $h$ successive nonterminal arrivals in the chosen routing, all residual at the **same** pair $(x,y)$. It may begin below a parent whose ambient contains this pair even though the root run does not visit it. The public prefixes used below are partial subsets of the original ambient. Replacing the entire vertex by their union would lose soundness.

## Loop 4 · What collision-only closure forces on one row

Let $1\le h\le A$, $B\ge128(h+1)A$ in (5), and suppose
\[
   4(4T+1)V(2c)^h<(m/r)^k,\qquad \Pr_Y(C)\ge 2^{-p/4}.             \tag{11}
\]
For **any** choices of the extra orders in loop 3,
\[
 \boxed{\Pr_C[\exists x\text{ with a path of }h\text{ residual vertices}]
                                 \ge 1-2^{-p/2}.}                   \tag{12}
\]
In particular the same price witnesses cannot be relegated to a disposable thin family while the rest of the crossing makes only shallow use of costly vertices.

### Sweep, then follow actual arrivals

Sweep the public orders of **all** vertices on $X$ in children-first order, weight $w=(2c)^h$. Each order has marks and fixed proposals as in loop 2. Use proposals only in its actual prefix. At most $(4T+1)Vwr^k<U/4$ rows receive a mark. The full root map thus gives a rainbow proposal off mass $2^{-p}$ by (6). Take the first active rainbow proposal in the sweep at this column. Its fixed pool $P$ has rainbow pins $Q$, lies inside its vertex $v$ and beats weight $w$. All earlier vertices have valid maps on their public prefix unions intersected with $P$. Indeed the pool avoids all earlier marks, and one takes the first available active proposal at each row. These maps are fixed by vertex and two cuts. Only strictly earlier vertices are used to exit from $v$.

Suppose no path as in (12) occurs. Follow the routing from $(v,P)$, stopping on **any** arrival inside a child's public prefix union or at a terminal. A residual arrival continues at the actual child. Each encountered row retains its own route. We give details because deleting public points from the ambient and then routing that smaller ambient by arbitrary new edges would invalidate the path conclusion.

At depth $j<h$ the current pool with pins $Q'$ beats weight $(2c)^{h-j}$ and all its rows have reached the current vertex by the same path, with $j$ residual arrivals. Label exits by their valid maps, using actual failed pairs at terminals. For each of the two continuing classes take whole slices of weight $(2c)^{h-j-1}$, proposing their updated pins. This gives a fixed labeling on more than $1-1/c$ of this pool once the current history and both child cut pairs are specified. For terminal children their actual failed slices are also determined by their identities and cuts, using one clause-sum comparison. All choices, including the priority on overlaps, are then determined on the entire pool. Since the pins are rainbow, (6) forces a rainbow continuation outside its exceptional set. At $j=h-1$ there can be no such continuation. This proves the contradiction by descent.

To count fixed tests, the first proposing order and row have fewer than $U^2$ possibilities. At each depth record the two cut pairs, a child index and the new pins when continuing. Child identities follow from the fixed graph. There are at most $(U+1)^4$ cut choices and $(m+1)^k\le 2^{2A}$ pin sets. The pins recover the entire chosen slice. Include every possible stopping depth and the root test. Fewer than $2^{32(h+1)A}$ tests suffice. For this **one** $C$ the landmarks, extra orders, marks and proposals are fixed in advance. Apply (6) on the original product to each test, then divide the exceptional mass by $\Pr_Y(C)$. This gives (12). Collision-only closure enters twice, at the root and in certifying that the exit labels in the descent are valid under (6).

### A joint bound would give an exponential count

For example, take $h=k\log q$, $T=q^{3k}$, $B=\lceil128(h+1)A\rceil$. Then $r=q^{3+o(1)}$ and (11) holds for $V\le q^{(a-8)k}$ and the indicated mass. Let $M_*$ count vertices of conditional price $>T$. For each directed path $\pi$ of $h$ such vertices and row $x$ consider
\[
             J(\pi,x)=\Pr_C\left[\bigcap_{v\in\pi}
                              (R_{v1}(x)\cap R_{v2}(x))\right].
\]
A path is specified by its first vertex and $h-1$ edge choices. Thus (12) gives
\[
  1-2^{-p/2}\le M_*\,2^{h-1} U\max_{\pi,x}J(\pi,x).
                                                                    \tag{13}
\]
If each path at each row has even a subset of $b=\lceil(a+2)/3\rceil$ vertices whose joint event has probability $\le T^{-b}$, then **$M_*\ge q^k$** for large $q$. It suffices that one chosen cut per such vertex use disjoint sets of independent column cells under the full product with $C=Y$. The subset can depend on the row and path. No such joint estimate is assumed in (12).

There is also unconditional iteration. Take $B=\lceil q^\theta\rceil$ with $2<\theta<a-5$, $h,T$ as above and polynomial $V$. Now (11) still holds. Start with $Y$. After (12), keep a most frequent choice of row, path and its $h$ exact first cuts on the successful columns. This costs at most $1+\log U+\log V+h+h\log(U+1)\le 8(h+1)A$ bits for large $q$. Each vertex on it has price at most one on that fiber, since the fixed first slice leaves only one moving order. Recompute all prices and landmarks. Repeating $\lfloor B/(8(h+1)A)\rfloor$ times gives that many **vertex-disjoint directed paths**, with all of their specified same-row arrivals persisting on the final fiber. Each had price $>T$ at selection. This is still polynomial.

**Counterchecks.** In 59N (2) at mode zero consecutive copies have disjoint intervals whatever the shift. From any parent slice a path there has length at most the tree height plus a constant before public exits. Its thin mode cannot repair this on the mode-zero half. The first failure of the proof above on those inputs is the use of (6) for auxiliary exits. The probe checks the predecessor rule on four tags, including the wrap and both outgoing choices. In the opposite direction, identical equality tests $R(x)=u(y)$ for a uniform integer $u$ with far more than $T$ values can have identical nonempty events (10) at arbitrarily many successive vertices. Take distinct integer row ranks covering all values and a non-landmark value in both orders. The intersection over all vertices then has probability exactly $1/|\operatorname{range}(u)|$, equal to the two-cut event at one vertex. Repeated tests alone do not supply collision closure. This prevents inferring the hypothesis of (13) merely from path length and the two marginal bounds. I have no unconditional superpolynomial vertex count or polynomial collision-only realization.

## Loop 5 · A single root and ten live signs

### Oracle and conventions

Use [59N, loops 5–6](../seam_59n_superpoly_fresh_slots_and_uncapped_arb_width_sp/SEAM_REPORT.md). A signed word specifies true letters. A ban forbids it. Extract each conclusion's falsity with one true letter of each of its at most two premises, including axiom failures. Before erasure saturate by every impossible or individually input-failing word through five letters on the actual sign names. Propagate units, erase true facts, discard false words, close the binary part and admit substitutions through arity five whose antecedent contradicts the binary theory or forces an existing ban. Live names are counted before identifications.

Try all consistent seeds through size two avoiding contained bans. At every pass restrict and solve all residual bans of size at most three together. In $W_b$ also try every subset of at most $b$ surviving residual quaternaries in separate queries with that visible theory. Full ternary import is $W_0$. Export all backbone literals on all names, fail on any unsatisfiable query or conflicting exports, otherwise restrict and repeat until stable. Learn a failed seed permanently and restart. Testing maximal subsets suffices since the queries extend all smaller ones. In the finite trace table on the minimal antichain, an empty model set has priority over clashes. Even a failed pass records every maximal query and the exports of the satisfiable ones.

Use the lower bound seven from [58N, loop 5](../seam_58n_global_closure_past_branch_count_and_width3_replay_rcp/SEAM_REPORT.md). In brief the first line lacking a fixed witness or complementary pair supplies a residual ban through width three by pre-erasure saturation. Seed all but one letter of a shortest ban, extending to two while avoiding the last name if possible. Values from a model of the current visible theory cannot create a contained ban with one further pin. Failure already rules out stalling. The last letter is forced opposite. With at most six names at most three remain free, so the next solve sees everything, impossible by proof induction. If there are too few names for the extension the whole residual is already visible after the force.

### The paths

Take the OR $A=(-7,4,3)$. Derive four paths from this **same** source. Blank entries skip a step.
\[
\begin{array}{c|r|r|r}
i&D_i&E_i&B_i\\\hline
0&(1,-7,3)& & (1,2,3)\\
1&(-1,4,-2)& &(-1,4,5)\\
2&(3,5,-7)&(-2,5,6)&(-2,-4,6)\\
3&(1,-2,-7)&(4,-7,-6)&(-3,-5,-6)
\end{array}                                                         \tag{14}
\]
Let $Z$ range over signed corners of $(8,9,10)$ and $j(Z)=2[Z_1Z_2<0]+[Z_1Z_3<0]$. Add all steps $B_{j(Z)}\to -Z$. Use termwise negation. For these eighteen steps the proposed residual antichain is
\[
          -A,\qquad (u,-D)\quad (G\to D,\ u\in G\setminus D).
                                                                    \tag{15}
\]
There are 15 nonterminal guards and 24 terminal guards. An assignment satisfying the root and all transitions satisfies every path OR, excluding every corner. It is important that the intermediate ORs are proof lines, without being visible bans in (15).

**Realization.** Use private switch $h$ and flags $\neg h$, $h\vee\bigvee A$ to infer the initial three-sign OR. At each step use flags $\neg u\vee\bigvee D$ for the nonshared guards in source order. Each flag $F$ is a single literal-sum sign inferred from two actual input clauses $F_L\vee p$, $F_R\vee\neg p$, splitting after two letters or all if shorter. Use a fresh private bit for each pair. These inputs have arity **one through three**. The two cofactors at $p=0,1$ are $(F_L,1)$ and $(1,F_R)$, with empty OR false. Thus each input alone extends freely and the pair projects to the flag.

For $l=2,\ldots,|G\setminus D|$ combine the previous joint (initially the first flag) with the next flag as the one sign
\[
                l\sum_{d\in D}[d]\ \ge\ \sum_{i=1}^l[u_i].
                                                                    \tag{16}
\]
This is their exact conjunction on the Boolean cube. Infer $D$ from the last sign and $G$. With one guard use its flag directly. Resolve adjacent payload clauses by eliminating the last coordinate each time. Shared witnesses and resolution add no consistent extra words. The counts are 82 inputs, 41 flags, 21 joints, one initial OR, 18 step conclusions and seven resolutions, totaling **170 lines**, 154 sign names and 52 raw bits. All lines are used. The probe checks distinct masks up to complement on the ten live bits and switch, with private inputs distinguished by their essential private dependence and exact cofactors. It checks every inference after eliminating those split bits and separately checks the affine joints on their full supports.

### Saturation and attempts to break the stall

The 184 consistent extracted words force exactly 144 paid names by units, leaving (15). A compatible pre-erasure candidate now consists of live pins and positive paid facts. To test whether it implies a specified input failure, require that extra input too. A touched split pair can be strengthened to its flag, using one named resource even when its other half is the specified input. An otherwise untouched specified input is free by its private bit. Strengthen a guard flag or partial joint to the full joint of the step. A lone switch flag is free, both together require the root at cost two. Thus an upper test for all new impossibilities uses only the root of cost two and eighteen step masks of cost one. Each step mask is $\bigvee D\vee\bigwedge_{u\in G}\neg u$.

Intersect the masks within the remaining budget for each signed word of $i$ live pins. The count and the numbers of empty intersections for $i=0,\ldots,5$ are
\[
 \sum_{i=0}^5 2^i {10\choose i}
       \sum_{2j+l\le5-i}{1\choose j}{18\choose l}
       =517248,\qquad (0,0,0,1,39,0).                             \tag{17}
\]
The probe compares the entire set of minimal projections with (15). All are already in (15). The binary theory is empty, so substitutions add only supersets or impossible antecedents. A visible superset has a visible subword. In an extra window one can replace each extra superset by at most one subword. Conversely the minimal words themselves are available. This justifies using the antichain even under $W_b$.

Two independent solvers compute the following table. Both the empty seed and all twenty singletons stabilize in one pass. For the 180 pairs each entry lists counts ending on passes one, two, three respectively.

| Extra bans | Stable | Clash | Unsatisfiable query |
|---|---|---|---|
| 0 | 118, 61, 1 | 0, 0, 0 | 0, 0, 0 |
| 1 | 64, 27, 0 | 6, 8, 0 | 0, 69, 6 |

One solver intersects bit masks of all 1,024 valuations. The other enumerates assignments in the opposite bit order, stores their violated-word indices and re-filters surviving visible models. Visibility is monotone on extensions of the pins for constraints still applicable. The two solvers agree on each query's extra indices, all imports, the unions and the termination reason, including failures. For example at $b=0$ seed $(1,2)$ imports $4$, then $6$, then stabilizes. At $b=1$ seed $(3,9)$ imports $\{5,-10,-8,-4,-2\}$ and only **then** fails on an empty model set. The 89 failed pairs leave zero Boolean assignments. Monotonicity permits learning them successively, or stopping earlier on contradiction.

Thus the full minimum is in **$[7,10]$** and the least $b$ here is one. Promoting any one $-B_i$ after its failed triple also closes. Falsifying the entire last block forces its predecessor false and so on to $A$. With two payload pins all terminal constraints are visible. Each projection of an antipode in that class either fails immediately or forces the third bit away from that corner. The remaining corner then forces its own block false and the path fails. The six projections cover the cube since every corner is within distance one of one of two antipodes. The probe tests all four choices. The discovery search varied the source and intermediate triples in short paths and scored failed pairs before checking saturation. A search with six guard names did not settle nine live signs. It gives no exclusion of other paths or proof graphs.

## Loop 6 · The exact extra window can grow linearly

Take four disjoint chains $G_{i,0},\ldots,G_{i,h}$, $0\le i<4$, $h\ge1$. Every block is an OR of three **fresh positive** bits. Use three further payload bits with the antipodal index from loop 5. Require the four initial ORs. Use the steps
\[
       G_{i,l-1}\to G_{i,l}\quad(1\le l\le h),\qquad
       G_{j(Z),h}\to -Z .                                           \tag{18}
\]
Use exactly the switch, split flags, joints and resolution construction of loop 5. Every step has three guards. This gives $12h+15$ live names and $48h+131$ lines, including $2(12h+32)$ inputs and $2(4h+8)$ joints. Different steps have different target triples or signed corners. The guard sets are disjoint from their target. The flags and cumulative joints depend essentially on their guards and target, with the indicated polarities, and have distinct supports or polarity patterns. In particular a joint's complement cannot be a flag or joint, since it requires all three target literals false. The private inputs separate as before. The residual words are the four negated sources and the $12h+24$ individual guarded bans. They give formal inconsistency by propagation along all four chains.

### No unintended short bans

Apply the same strengthened resource test, with sources of cost two and full joints of cost one. Take pins containing no displayed word. Activate blocks with positive pins or charged sources, propagating along charged internal steps only. A fully pinned negative block cannot be activated. If it is the source, three negative pins already give a displayed ban. Otherwise its three pins leave at most two resources or further pins. To reach it requires the incoming link and a positive pin in its immediate predecessor, already a displayed ban. Longer paths or a charged source cost more. Set inactive blocks false and respect the negative pins within active ones.

If $j$ payload bits are free, there are at most $j+2$ guard pins and resource units left. A corner can be excluded only by its own charged terminal joint and an active last block. For $j=3$ even the eight joints cost too much. For $j=2$ four joints leave no activation. For $j=1$ the two neighbors have different classes and require two activations in disjoint chains besides two joints. For $j=0$ only one further unit after the terminal joint remains, so activation requires a positive pin in that very last block, which already gives a displayed ban. Thus some completion always exists. This proves saturation including the extra-input test. There are no binary restrictions at the start.

### All windows below threshold stall

Fix any seed of size at most two. Let $I$ be the chains containing a guard pin and $j$ the number of free payload bits. Then $1\le j\le3$ and $|I|\le j-1$. For a stronger set of guard restrictions, include the third positive letter of any block with two negative pins. This only concerns a chain in $I$. We show inductively that actual imports can add at most these letters, with no payload imports.

Consider **any** query with $b<3h$. For every payload completion with class $i\notin I$, all internal bans of chain $i$ are still hidden before the extra window. At least one of its $3h$ individual guard bans is absent from the query. Keep all blocks before that link active, with just the omitted guard true in its source block. Turn off its destination and every subsequent block of that chain. All other chains can have every block active, respecting the strengthened pins. This satisfies the query even if all terminal bans are required. It also works when the current actual pins are only a subset of the strengthened pins. Replacing redundant supersets by subwords, as in loop 5, costs no extra slots.

On the payload face these available completions realize both values of every free coordinate. For $j=1$ both endpoints remain. For $j=2$ at most one corner is lost, since the face contains one of each class. For $j=3$ at least two antipodal pairs remain. Even avoiding **one more** class still leaves some completion in each case. Therefore to vary any unpinned guard outside the strengthened pins, avoid its chain's class too. Its block can be active with either value of that letter, since two negative pins would already have reserved the remaining positive letter. These witnesses work separately for every query and guarantee that the merged exports obey the inductive restriction. No eligible seed fails, and no outer learning starts.

Conversely pin any two payload letters. All terminal bans are visible. For either of the two corners include all $3h$ internal bans in its chain in one query. Its initial OR is visible and forces its last block active, ruling out that corner. The two queries give opposite imports or an immediate failure. All twelve payload pairs therefore fail, closing by binary inconsistency. In summary,
\[
 \boxed{\min\{b:W_b\text{ closes (18)}\}=3h,\qquad
        \min\{\text{permanent failed triples needed with }W_0\}=1.}  \tag{19}
\]
For the second equality promote the falsity ban of any one last block by the backward forces and six projections in loop 5. The probe checks the local break at every subset of links for heights one through three and all 42 maximal face exclusions. The universal claim uses the argument above.

**Why a stall against unrestricted triple promotion cannot work.** For any closed binary width-three proof, process lines in proof order. Assume their predecessors' falsity bans are available, simplified by permanent assignments. Try the current line's consistent residual falsity, of size at most three, unless already banned or tautologically impossible. Both predecessor clauses are visible. With the conclusion falsified, every extracted witness selection has at most two residual letters. A model of the visible theory would satisfy both predecessors, so choosing actual true witnesses violates a visible selection ban. Permanent true witnesses are just erased, and complementary tautologies always have a witness. An axiom is immediate. Learn the failed seed and proceed, ending at empty. This needs at most one retained ban per line. Thus the full rule with failed seeds through size three is complete here. The argument prices logical citations only. It supplies no small simulation of the global semantic search by scalar comparisons.

## Reproduction and audit

The discovery run used `gauge briefing N`, `recall lane N`, `join bridges N`, the 59N referee ledger and probe, `peel` on the partial-column control, `margins` on opposed distributions and exact `peak.seek` and `echelon.rank` checks on the incompatible two-row weighting. The exploratory path search used C++ outside the deliverables. The archived Python verifier uses only the standard library, integers and exact fractions.

~~~sh
taskset -c 7 python3 probe_seam60n.py
taskset -c 7 python3 -O probe_seam60n.py
taskset -c 7 python3 -OO probe_seam60n.py
~~~

All three runs exited zero, stderr empty, with identical 457-byte stdout. SHA-256 of stdout is `5d807f76c692e1b990f6638f28b49ee6a9a4663e572863b9bf5c4f2ba84d150a`. Probe SHA-256 is `2da7df26d6a26c9fc55ded88ccea77348e516307c9d16ffa9c29ff895b808246`.

* The four-gadget checks cover all 84 single deletions and the 81 partial pivot assignments. There are 1,092 clause split rows on the half grid, 756 cut-multiset and budget cases and 792 four-tag copy tests covering 22 edge and exit choices. The probe also checks both real certificate identities, padding, the two off-store projections, saturation (17), and every pass of 201 seeds in each of the two windows.
* From the repository root, `taskset -c 7 ./tools/mutate` on the probe with seeds 60, 160 and 260 killed 4/4 each at defaults. Replaying each with `--limit 8 --check-opt` killed **24/24 sampled cases by exception in each mode**, including the defaults. These counts include repeats across seeds. Separate hand edits killed **52/52 in each mode**. They include premature failure on $(3,9)$, missing per-query or merged imports, swapped failure reasons, the reversed predecessor index, accepting length four, tampered private clauses and joints, loss of an LP endpoint, incorrect padding, strict gap boundary and damaged chain links.
* During development an inverted progress test looped, and symmetric difference on disjoint sets was indistinguishable from union. A subsequent sign change shared by both sides of an identity also survived until the guard sum was checked independently. The final verifier requires progress explicitly, checks the guard sum and tests the projection with overlapping sets. All three edits now fail by exception. These are sampled implementation checks. The asymptotic proofs, the search outside the displayed families and the remaining correlation problem have no mechanical certification here.
