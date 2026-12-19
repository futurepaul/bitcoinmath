# Seam 66N · Refreshing partial orders and pricing store promises locally

Stage 1, Lane N, base `ceacfb5`. [Standalone replay](probe_seam66n.py). All logs are binary. The asymptotic results are paper arguments for review.

**Width two.** I get $V>q^{k/s}$ under a cut-law test with no reference to linear scores, and separately for three layers of dense integer scores on the **same** words with transverse directions. In particular, after learning a shared integer score one may have $q^{2k}$ arbitrary shifts per vertex, chosen with arbitrary dependence, or two further layers of much higher precision. No prediction of those first refinements under [65N (11)](../seam_65n_binform_7a_sp_and_unbounded_overlap_rcp/SEAM_REPORT.md) is required. The revised sweep pays to install **partial** covers that persist, with the next price determined by the previous charge. The remaining condition in the distributional version concerns only gaps whose conditional mass has become too high. I do not eliminate that condition for arbitrary lines.

**Stored SP.** A fractional cover by row orders, chosen anew at each callable boundary, replaces one nonnegative linear combination of its store. The resulting weighted functional is at least $(m/r)^k$ on pointer–color, even allowing nonlinear local and outer decisions with the agreement property below. On the **unchanged** stores of [65N, Loops 2–3](../seam_65n_binform_7a_sp_and_unbounded_overlap_rcp/SEAM_REPORT.md) it is polynomial with one outer leaf. This bypasses the compilation obstruction. It gives an SP size bound only with a cost bound on the compiler.

**Incoming transfer.** `65W.tuberem → 65N.tubecut` is a **PORT** in Loop 3. The decoder uses the conditional law of a vector of repair requests. The last part of that loop explains why a diffuse residual by itself gives no product estimate.

### Parameters and conventions for all six loops

Take $a\ge16$ a fixed integer, $q$ a sufficiently large power of two depending on $a$ and any fixed polynomial bounds below. Put
\[
\begin{gathered}
 k=q+1,\quad m=q^a,\quad X=[m]^k,\quad Y=[q]^{km},\quad
 G=q^k,\quad U=|X|=G^a,\quad H=1+\log q,\quad A=akH,\\
 B=A^2,\quad p=8192(A+B),\quad r=2^{30}qH(A+B),\quad c=1+1/(8H),\\
 s=\lfloor(a+3)/2\rfloor+1,\quad \nu=1/s,\quad K=\lfloor G^\nu\rfloor,\\
 (\lambda_1,\lambda_2,\lambda_3)=(4,2,1/2),\quad T_i=G^{\lambda_i},\quad
 t=\left\lceil\frac{a+1/8}{1/2-\nu}\right\rceil .
\end{gathered}                                                     \tag{1}
\]
The three $T_i$ are integral for $q\ge4$. In particular $\nu\le1/10$, $t=O_a(1)$ and $\log_q r=3+o(1)$. All small-o estimates are at fixed $a$. The finite probes below also use small rescaled fixtures. The separate family in Loop 6 uses height $h$, a sufficiently large power of two, and depth weight $c_h=1+1/(8(1+\log h))$. No $q$-parameter is needed on that family.

Use the pointer–color contradiction of [58N, Loop 1](../seam_58n_global_closure_past_branch_count_and_width3_replay_rcp/SEAM_REPORT.md). Require a cell per position and a color per cell by prefix OR equivalences and final units. Forbid simultaneous selections at different positions together with two indicators of the same color there. Restrict to one-hot choices and evaluated gates on the respective sides. Only collision clauses fail. Write $E_x$ for the $k$ position-address pairs of row $x$ and use the uniform product on columns $y$. The falsity set of a width-two line is the intersection of two prefixes of fixed row orders with column-dependent lengths, by affine separation across the two sides. Pad with truth. Each nonterminal has two earlier premises covering its **entire Boolean falsity set**, called its ambient. The root is full. $V$ counts nonterminals including the root, with inputs treated as terminals. The argument actually only uses this coverage on the crossing.

A pool $(P,Q)$ has nonempty rows $P$ all containing pins $Q$, $|Q|\le q$, and every $j\ge1$ additional cells occur together off the pins on at most $r^{-j}$ of its rows. The weight test at $w\ge1$ is $|P|>wr^{k-|Q|}$. Import [56N (2)](../seam_56n_multibranch_matching_trees_and_closed_entrance_vc_rcp/SEAM_REPORT.md) with [58N (1)–(2)](../seam_58n_global_closure_past_branch_count_and_width3_replay_rcp/SEAM_REPORT.md). A fixed map labeling at least $1/(64H)$ of a fixed pool by subsets of the corresponding $E_x$ of size at most $q$ has probability at most $2^{-p}$ of having rainbow pins and **all** issued labels colliding. The fragment parameter $r/(64H)$ satisfies $(4p+H)256/(r/(64H))\le 1/q$ and $p\ge H$. We apply this only to maps fixed on the original product.

## Loop 1 · Save partial covers and pay for the next sweep

Suppose $V\le G^\nu$. A policy at each stage installs lists of row orders for every strict descendant of the current start. Use at most the following number per vertex, according to the **preceding** charge. The extra full order at the start is always allowed.

| preceding charge | orders per descendant | price exponent including $V$ |
|---|---:|---:|
| none | $4T_1+4$ | $4+\nu$ |
| type 1 | $4T_2+4$ | $2+\nu$ |
| type 2 | $4T_3+4$ | $1/2+\nu$ |
| type 3 | $4K+4$ | $2\nu$ |

Restrict each order to the incoming pool. Its active part is its longest prefix inside the actual ambient. Keep every installed exit that was earlier than the first successful proposal described below. It remains usable on the nested subpools for strict descendants of that proposal. Never enlarge the old prefix using the smaller pool. The orders can be chosen by a decoder using past records and at most $B$ bits total of further column messages, with fixed lengths or prefix codes. Allow abort probability at most $1/4$. A charge names a strict descendant that is a child of the proposal source. Assign one type $i$ to the charge and add $\lambda_i-\nu$ to the running total. Stop at the first total at least $a+1/8$.

**Extraction.** Except on aborts and column mass $2^{-p/2}$ there is a stopped chain of at most $t$ distinct charged targets with a common row. Every charged arrival at that row is outside **all** applicable old and newly installed exits. The targets lie along a strict ancestry chain, possibly with skipped vertices. Callers may choose the type from the column and history. The examples use one type per target at a given column and stage.

For the cost proof give a stopped history weight one. Give a live history weight $16V(n+1)$ times the maximum next weight over all three types, where $n$ is its table allowance. This defines weights from the type strings alone. At the initial stage the price exponent in base $G$ is at most
\[
 4+\nu+\frac7{13}(a+1/8)+o(1)<a-3-o(1).                           \tag{2}
\]
Indeed the three ratios of next price exponent to current gain are at most $7/13$, by substituting $\nu=1/10$ in the increasing ratios. The first ratio attains equality there. Only the gains **before** the final charge pay a further sweep, and their sum is strictly below the stopping threshold. The fixed factors per step cost $o(1)$ in the exponent. At $a=16$ the expression without $o(1)$ is less than $12.79$, and the margin grows thereafter. Thus $X$ beats the initial weight since $(m/r)^k=G^{a-3-o(1)}$.

Here are details of the induction, modifying [65N, Loop 4](../seam_65n_binform_7a_sp_and_unbounded_overlap_rcp/SEAM_REPORT.md). An incoming pool beats its weight, has rainbow pins and is in the start ambient. Let $w$ be the maximum next weight.

1. In premises-first order sweep the new lists and finally the start list. Omit previously marked rows of this sweep. At each available row propose any pins within the row extending $Q$ having a witnessing pool of weight test $4w$ in the available prefix through this row. Choose without consulting active lengths. The row need not belong to its witness. Mark failures after that list. More than $4wr^{k-|Q|}$ failures would give a witness by maximizing $r^{|J|}$ times the failure fiber size over extensions $J$ of free pins, empty included, and taking the last row of that fiber. Comparison to empty gives the weight and excludes full pinning. Comparison to extensions gives spread. Hence at most a quarter of the rows are marked.
2. Off a fixed-map exception the full start list supplies a rainbow proposal. Use the first active rainbow proposal anywhere. Its witness avoids earlier marks. On that witness the active prefixes of **all** new lists at strict descendants of its source have valid colliding maps, since their proposals were earlier. Restrict and save these exits. All old exits already valid on the incoming pool remain valid. When lists omit earlier marks, one may always use the original in-ambient prefix restricted to the available rows. This guarantees that every advertised covered point of the witness is served.
3. Route the witness into the two premises by fixed priority. Label terminal arrivals by the failed pair. Use the first serving saved map at any covered arrival. In each of the two remaining classes repeatedly extract a whole maximizing fiber as in step 1 while the remainder exceeds $wr^{k-|Q'|}$, with $Q'$ the witness pins. Label those fibers by their new total pins. The two remainders together lose less than half of the witness. Except on a second fixed-map exception some continuing fiber has rainbow pins. Keep the **whole** fiber, charging its child, and use that child as next start. It beats the required next weight even though the type was unknown when proposing. Nesting gives the common row. In particular the source at a later stage may itself have been selected by a partial list.

For each stage record the source list and proposing row, the four child cuts, chosen side, new pins and type. For a terminal one clause-sum cut suffices. A whole fiber cannot recur with the same pins in a class. The stored orders and old pools are reconstructed from the history. To use all old exits at a child, only that child's actual cuts are needed. The records need not certify firstness. There are at most $O((4T_1+5)VU(U+1)^4(m+1)^k)$ choices per stage, hence log count at most $B+32(t+1)A$ including stopping lengths and the two maps per stage for large $q$. Enumerate the fixed tests, including possible abort-free histories, before using the original column law. This gives the claimed exception. All choices of policy and tie breaking can be fixed in advance.

**Counting criterion.** For each fixed target tuple, type string and row, it suffices that the event required by these charges have probability
\[
                   \le G^{-\sum_j\lambda_{i_j}+o(1)}.              \tag{3}
\]
The bound may be conditional on common data fixed before the draw of the remaining variables, uniformly over those data. Take a union over $U V^l 3^l$ possibilities for length $l\le t$, then average. This costs at most $t3^tG^{-1/8+o(1)}$, contradicting extraction. No source, message or route count enters (3). In particular a test of (3) on a posterior selected by the proof route would need separate justification.

## Loop 2 · A cut-law test with no designated score geometry

Designate one coordinate per vertex. For this loop fix an initial header of at most $B/4$ bits, possibly empty. Each charged vertex reveals a fixed signal of $O_a(A)$ bits that includes its designated cut length. For a **fixed target tuple**, condition only on the header and earlier target signals in tuple order. Call this the signal law. It excludes any conditioning on which proposals were chosen, on private messages or on the eventual common row. Use the same signal functions regardless of the route. Signals beyond the recorded cuts count against the message budget.

At the initial stage take $T_1$ quantiles of each designated length under the signal law. After type 1 and type 2 charges take fresh $T_2$ and $T_3$ quantiles respectively under the new signal law, for all strict descendants. After type 3 keep the old quantiles. At $n$ quantiles of a finite uniform multiset of size $N$ mark values at sorted positions $\lceil jN/n\rceil$, $1\le j\le n$. For each mark put its initial segment first, sorted by the other actual row order, appending excluded rows. If a row of designated rank $d$ is accepted with length $u$ and a mark lies in $[d,u]$, this order covers the row. Ties cause no problem. Use full crossing ranks even when installing on a subpool.

At any stage take the **latest** marks. Each unmarked length lies in a gap of the ordered alphabet obtained by deleting those marks. Under the current signal law let $z$ be the mass of the gap of the actual length. For an unmarked length assign the first $i$ with $z\le 1/T_i$. If none exists, request repair of that vertex at this column. A marked cut is already served. The following condition suffices.

* Within the remaining message budget, supply at most $K$ extra orders per vertex at each stage whose prefixes cover each requested ambient on the current pool. Failure is allowed within the total abort allowance. One can use the actual live-history distribution in constructing this repair. No order obligation is imposed on the other unmarked lengths.

Then **$V>G^\nu$**. Indeed a charged target is unmarked and has a type. For any fixed row the actual gap must be the single gap containing its rank $d$, since $d\le u$ and $[d,u]$ has no mark. If $d$ is marked there is no such charge. Given preceding signals and the specified prior types, the latest marks can be reconstructed for the candidate target from that tuple alone. At the stage installing them it was a strict descendant, and the quantiles use no information about the route. Thus for a prescribed type the necessary gap event has conditional probability at most $1/T_i$. Earlier gap events and types are measurable in the earlier signals. Iteration gives (3). At the instant of a refresh the new gaps have mass at most $1/n$ by the sorted-position rule. Later signals can increase that mass. The point of the test is to isolate precisely this latter problem. A large mass in a gap containing no attainable rank on a pool can also be ignored there.

**Arbitrary conditional refinements.** For example suppose after the first charge there is a known latent variable (included in that first signal) conditional on which the remaining lengths occur in independent groups. Assume fixed groups, independence of the group vectors given that variable, and a fixed $O_a(A)$-bit description of the entire charged group in each signal. Take signals to consist just of that variable and the group descriptions, each description a function of its group and the variable. The first charge is type 1. Cover revealed groups exactly. For an unrevealed group the law does not change between refreshes, so no further repair is required. This permits arbitrary conditional length laws and arbitrary within-group dependence. For instance in [65N (16)](../seam_65n_binform_7a_sp_and_unbounded_overlap_rcp/SEAM_REPORT.md) use the shared coarse integer and each private digit as signals. The private alphabet can greatly exceed $K$. Loop 4 allows dense shared refinements even without conditional independence of the remaining groups.

## Loop 3 · PORT from 65W on the repair requests

[65W, Loop 2](../seam_65w_worstcase_top_capp_and_nonsymmetric_d2_rank/SEAM_REPORT.md) says verbatim,

> Remove tubes by counting intersections, without a tube oracle

and

> The residual measure $\nu$ is **unnormalized** relative to $P$ and terminal.

The quoted symbols belong to 65W only. Here the search may be computationally unbounded. There is an exact intersection-count version with no moment or sampling error. It works even if most unrequested entries of the bank have high entropy.

In fixed vertex order write a dummy for no request, otherwise the packet containing the actual designated length, using consecutive packets of at most $K$ lengths each. The packet suffices for $K$ guesses. Encode the resulting vector by one-hot blocks, including the dummy. Let $D$ be its binary dimension, at most $V(U+2)$, so $\log(2D+2)=O(A)$. Squared Euclidean distance is twice the number of unequal symbols. Use
\[
 b=\lfloor B/(32t(A+1))\rfloor,\quad d=\lceil A^{1/4}\rceil,\quad
 e=\lceil\sqrt A\rceil,\quad f=\lceil A/e\rceil,\quad
 R_j=\sqrt{2b}\,2^{e(f-j)}\quad(0\le j\le f),
\]
\[
 N_{\rm tube}=2^A,\quad N_*=(2D+2)^{d+1},\qquad
 \tau=(16tf N_{\rm tube}N_*)^{-1}.                                             \tag{4}
\]
Take $q$ large enough that $b\ge1$. Initially $R_0$ dominates the diameter. At each actual live history use the conditional probability on columns reaching it, before this stage's repair. In this construction all probabilities inside a recursion node are relative to that node at entry.

At level $j<f$ repeatedly take a center realized in the remaining support whose closed $R_{j+1}$ ball has remaining mass at least $\tau$. Remove the intersection as a child and recurse on each child with its own normalized law. Fix lexicographic choices. The leftover mass is measured against the parent **without** renormalizing it. This search uses only counts of intersections. For a candidate center let $S_i$ be the sum over $i$-subsets of symbol positions of the remaining masses agreeing there. The mass agreeing at exactly $l$ positions is
\[
                   \sum_{i\ge l}(-1)^{i-l}\binom il S_i .           \tag{5}
\]
Indeed a pattern agreeing at $u$ positions contributes $\binom ul(1-1)^{u-l}$ for $u\ge l$. Sum (5) over the permitted distances. Realized centers themselves are found by full intersections. These are counts under a finite law with all prior removals respected. No efficient counting claim is intended.

At exhaustion every affine subspace of dimension at most $d$ has remaining mass at distance $\le R_{j+1}/8$ at most $N_*\tau$. Round a nearest point in the subspace coordinatewise at $1/2$ with fixed ties. A mismatch costs at least $1/4$ in squared distance, so the original pattern is within $R_{j+1}/4$ of the rounded vector. There are at most $N_*$ rounded vectors. In dimension $d$ choose at most $d$ independent equations of a face, then count open regions on their intersection by inserting the remaining hyperplanes one by one. This gives at most $\sum_{i\le d}2^i\binom Di\le N_*$ faces, including equality cases. Ignore identically fixed coordinates. Two patterns using the same rounded vector are within $R_{j+1}/2$. Mass at least $\tau$ in any such part would allow a realized center and another removal. This proves the bound, even if the rounded vector itself violates one-hot constraints.

**Sufficient test.** At every internal node suppose all but $1/(16tf)$ of its incoming law lies in a union of at most $N_{\rm tube}$ such tubes at its scale. The tubes may change with the node. Then discarded mass there is at most $1/(8tf)$. Equivalently for the coding argument one may simply check that cumulative discarded probability is at most $1/(8t)$ per live history, without exhibiting tubes. Summing by levels uses disjoint children. Send the leaf path with at most $f\lceil\log(1/\tau)\rceil=O(A^{7/4})$ bits. At that leaf there are at most $b$ errors relative to its realized center. A count, positions and exact symbols cost at most $b(2A+2)+O(\log A)$ bits. This fits within $B/2$ over all stages for large $q$, leaving room for the header and signals. The decoder now supplies the packet guesses by putting each guessed segment first sorted by the other order. The true guess covers the ambient. All guesses use only their safe prefixes.

Take deterministic rules for choosing successful continuations, stopping if none exists. Choose tables inductively on the histories that reach each stage, thereby fixing the policy before union bounding the map exceptions. The decoder already knows the history. Average the failure bound under these histories and sum over at most $t$ stages, losing at most $1/8$. In contrast, the masses defining types in Loop 2 are still computed under the signal law. This is a transfer of recursive tube removal to a **smaller vector of threats** with exactly recoverable packets. It does not turn lack of low-dimensional concentration into independent cuts.

**Adversarial check.** Take two copies of a uniform symbol from four choices and append $n$ independent fair bits. A radius-one Hamming ball centered on a realization has mass $(n+1)/(4\cdot2^n)$. Nevertheless the two copies hit a fixed common value with probability $1/4$ instead of $1/16$. The bits can be actual independent color digits and the copies identical equality cuts. Even a polynomial number of tubes of fixed radius and fixed dimension captures vanishing mass by the rounding count and the polynomial size of each fixed-radius ball. This rules out using diffuseness of the entire bank alone to justify (3). It gives no lower bound on the number of repairs at the first failures of a closed proof.

## Loop 4 · Three numerical levels on the same words

Here is an independent application of Loop 1 requiring **no repair test**. Write the column as independent uniform integer words $W\in\{0,\ldots,L-1\}^n$ and remaining data, with $1\le n\le\operatorname{poly}(q)$, $L\ge T_1$, $\log L=O_a(A)$. One may use $L=T_1$ and $4kn\le km$ base-$q$ digits. Fix a designation per nonterminal, coefficients and row thresholds independently of the column. Let $P_0\ge1$ be a polynomial integer bound on the $\ell_1$ norms of all integer vectors $b_{iv}$. Put
\[
 z_{iv}=b_{iv}\cdot W/(P_0L),\qquad
 \alpha_1=1,\quad \alpha_{i+1}=\alpha_i/(2T_i)\quad (i=1,2,3).
\]
The designated sign is
\[
       h_v(x)\le \sum_{i=1}^3 \alpha_i z_{iv}+\alpha_4 \xi_v(y),
       \qquad |\xi_v(y)|\le1 .                                      \tag{6}
\]
Each $\xi_v$ is chosen arbitrarily from a fixed list of at most $K$ values, possibly with dependence on every word and on other shifts. The other sign is unrestricted. To be an instance of the original model the actual tests must of course be affine on the Boolean variables. The analysis also allows arbitrary separated thresholds of the stated form.

Use the following transversality condition. For at most $t$ vectors in total, if those chosen in each level are linearly independent within that level, the combined list is independent. It suffices that the three level spans form a direct sum. This places no cell load restriction. For example distribute rows of the invertible matrix $I+\mathbf 1\mathbf 1^{\mathsf T}$ among the three levels and take repeated rows and bounded integer combinations within each part. Even a single row from each part reads every word. Zero vectors are allowed.

**Claim.** Under these hypotheses $V>G^\nu$. Keep separate spans of the charged vectors at each level, initially zero. After a charge of type $i$ send the signed integer $b_{iv}\cdot W$ and insert that row at level $i$. Each message costs $O_a(A)$ bits. A vertex has current level the first index $i$ where its vector is outside the corresponding span. All earlier terms are known exactly by linear combination. If no such index exists the sign can be covered by $K$ exact guesses.

Initially install orders for every vertex. Subsequently install orders only for vertices whose level changed, including those just fully determined. A change after type $i$ must be from level $i$ to a strictly later level or to fully determined. Thus the prices in Loop 1 suffice, even for jumps over an entire level. For a vertex at unchanged level the known contribution has the same actual value as when its lists were installed. The old exits are still valid on the new pool.

At current level $i$ subtract the known prefix from $h_v$ and divide by $\alpha_i$, obtaining $\widetilde h_v$. The remaining tail after $z_{iv}$ has absolute value $\le 1/T_i$ by the successive ratios. For $-T_i\le j\le T_i$ put the set $\{\widetilde h_v\le (j-1)/T_i\}$ first sorted by the other order. For $j=\lfloor T_i z_{iv}\rfloor$ the whole set satisfies the designated sign. A charge must therefore have this level and satisfy
\[
                    -1/T_i\le z_{iv}-\widetilde h_v(x)<2/T_i.       \tag{7}
\]
This holds even for a tail chosen adversarially after seeing the words.

Fix a tuple, types and row. The charged vectors are independent within each level by construction, hence jointly independent by transversality. For length $l$ select a nonsingular $l$-column minor. Fix all other words. Count **integer dot products** in charge order. The center in (7) depends only on the row and the previously counted dots, because each subtracted vector is in its earlier same-level span. At most $3P_0L/T_i+1$ integer values are possible at this step. Each complete vector of dot products determines at most one tuple of the selected words. Consequently the probability is at most
\[
             \prod_{j=1}^l (3P_0/T_{i_j}+1/L)
                 \ \le\ (3P_0+1)^l\,G^{-\sum_j\lambda_{i_j}}.       \tag{8}
\]
Since $l\le t$, this is (3). No numerical conditioning of the minor, independence between charged occurrences or law of the shifts is used. This argument handles the large shear from subtracting earlier scores, which would enlarge a naive simultaneous axis-aligned box.

**Arbitrary refinement lists.** A vertex may terminate at level one or two. Replace all terms after its last level $i$ by an arbitrary perturbation bounded by $\alpha_i/T_i$ in absolute value from a fixed list of at most $T_{i+1}$ possibilities for $i=1,2$. This includes arbitrary joint choices across vertices. When that level becomes known, install all its exact guesses once. If it was skipped because of a charge at an earlier level the allowance is even larger. If it was known initially use the initial allowance. The tail estimate at all earlier levels remains valid. The same proof works with different terminating levels. For one level this gives $G^2$ refinements compared with $K$ in [65N, Loop 5](../seam_65n_binform_7a_sp_and_unbounded_overlap_rcp/SEAM_REPORT.md). The one-level case needs no transversality across levels.

**Test against the earlier obstruction.** Let $L=T_1$, take one shared uniform word $w_0$, and let the two signs impose $\mathsf{addr}(x)=G w_0+j_v$, with $q^3$ independent uniform integers $j_v\in[0,G)$ read from disjoint color digits. Read the row integer $\mathsf{addr}$ from $5k$ base-$q$ digits of row addresses. These are affine lookups, and $4k+kq^3\le km$. Divide by $GL$ for (6) with one level and $P_0=1$. In the original coarse representation, after one charge all directions have distance zero. On the full coarse block, each fixed order can serve a nonempty in-ambient prefix for at most one value of $j_v$ by its first row. Even post-draw messages serve at most
\[
                  2^{B+1}(K/G)^{q^3}=o(1)
\]
of the vectors with $K$ orders per vertex, exactly the obstruction of [65N (16)–(17)](../seam_65n_binform_7a_sp_and_unbounded_overlap_rcp/SEAM_REPORT.md). Here one refresh serves all of them, even replacing those digits by arbitrary admissible choices from $G^2$ values. This separates the two order requirements on that pool and representation. It does not force such a pool inside a short proof or rule out re-encoding the bank.

**Compatibility with the real-score argument.** One can also include vertices on a separate independent grid of words obeying [65N (10)–(11)](../seam_65n_binform_7a_sp_and_unbounded_overlap_rcp/SEAM_REPORT.md) for the new histories. Reserve the original $2T_1+1$ numerical orders initially at each such vertex, retaining them permanently, and its $K$ prediction orders at each stage. Require the near-span predictions relative to earlier **real-bank** charges only and fit all messages and aborts into Loop 1's joint budgets. Call these charges type 2. For a fixed tuple, once any independent common header data are fixed, the real residual strips of 65N (13) have probability at most $G^{-2l'}$ for $l'$ real charges by its (14), using the necessary successive distances from earlier real spans. The unperturbed strips there and the necessary intervals (7) here are events on disjoint independent word banks. Hence (3) still holds even for arbitrarily coupled actual perturbations satisfying their respective bounds. This specialization requires the real directions and thresholds fixed given the independent header data. Merely knowing predictions on histories of a different policy would not suffice.

**Boundary.** Collinearity across levels can break (8). The same dot counted twice can obey two identical small intervals with probability that of one. Likewise an unrestricted tail after the last level need not be encodable. Loop 2 offers a different test in that case. I have no reason that every Boolean-semantic width-two proof must pass it.

## Loop 5 · A fractional boundary functional with nonlinear tests

In stored Stabbing Planes a split has integral answer slacks $u,-1-u$. A child can retain any subset of the old occurrences and its answer. At a leaf a nonnegative combination of retained, input and box slacks is identically a strictly negative constant in the ambient real space. Use the [64N (7a)](../seam_64n_moonshot_semantic_reuse_sp_and_existential_rcp/SEAM_REPORT.md) convention of an outer tree with one acyclic list of versions per outer leaf. The new rules are as follows.

* A version $j$ at leaf $\ell$ has a callable predicate on the crossing. It may be any chosen function of the retained slacks, including exact store truth, with at most $2^B$ distinct column slices as subsets of $X$. One may even use arbitrary predicates with this slice bound. Outside the outer cell any fixed extension satisfying the bound is allowed. Each cell has a last start with full predicate. On **every** callable point in the cell a fixed finite local decision tree must output a fixed failed input at its reached outcome or transfer to a fixed earlier version callable there. Uncertified internal subcalls must be opened in this tree. There is no bound on the number of transfers.
* Demands of a version are the union of all transfers to it from these full callable domains in the cell. The start demands the cell. For a row permutation take its maximal prefix inside the version's predicate at each column. Give permutations nonnegative weights so that every demanded point is covered to weight at least one. Let $\theta_{\ell j}$ be the larger of one and the minimum total weight. For the start take just one full list. These finite LPs are feasible using singleton-first orders. A demanded point need only be served inside the callable predicate. The routine is still responsible everywhere on that predicate in the cell.
* Each outer or local decision on any nonempty row pool and nonempty column family must have a subfamily of relative size at least $2^{-b_*}$, $b_*=\lfloor A/(128H)\rfloor$, on which its decisions agree row by row outside a common set of at most $1/(16H)$ of the pool. The two row classes and holes can depend on the product. Affine comparisons satisfy this by rounding the length on the pool down in bins of width $\max(1,\lfloor |P|/(16H)\rfloor)$ and omitting the uncertain ranks. There are at most $32H+1$ bins, within the allowance for large $q$. Any function of the row and a $b_*$-bit column description also works without holes. For example an arbitrary parity of a subset of $b_*$ column bits selected by the row is permitted.

Write $d_\ell$ for outer depth and $d_{\ell jo}$ for the local depth of outcome $o$. The **compilation lower bound** is
\[
 \boxed{\displaystyle
 \mathcal W=\sum_{\ell} c^{d_\ell+1}
           \sum_j\theta_{\ell j}\sum_o c^{d_{\ell jo}}
              \ \ge\ (m/r)^k .}                                    \tag{9}
\]
One scalar gives one order and at most $U+1$ slices, so this includes the earlier functional. Even if every local comparison is affine, the callable predicate itself can now be nonlinear. At a store of width $w$ exact truth has at most $(U+1)^w$ slices on the crossing. It passes the slice cap whenever $w\log(U+1)\le B$. This bound does not control $\theta_{\ell j}$.

**Support and marks.** For each version choose an optimum of support at most $U2^B+1$. Indeed the coverage columns of the LP have at most $U2^B$ distinct constraint coordinates, indexed by row and predicate slice. Append a cost coordinate one. A dependence among positive columns permits moving weights while preserving coverage and cost until one vanishes. The lower bound of one on price does not require adding support. Fix such choices in advance. Large support and small total weight are different resources here.

Assume (9) fails. Give outcomes weight one, binary decisions $c$ times the sum of child weights, and an outer leaf weight $c\sum_j\theta_{\ell j}w_j$, where $w_j=\sum_o c^{d_{\ell jo}}$. Each depth is below $16HA$ since $\log c\ge1/(16H)$ and $\mathcal W<U<2^A$. Each outer leaf has fewer than $U$ versions. Start on the whole crossing with empty pins. Descend the outer tree by the product step below until reaching one leaf with a fixed product beating that leaf's weight, with rainbow pins throughout.

On that pool sweep all lists in earlier-version order, with weight test $w_j$ for proposals at version $j$. Use the same prefix proposal rule as in Loop 1, extending the incoming pins. Each row starts with debt zero. Omit a row from **subsequent** lists once its debt reaches one. For a list of weight $\omega$, add $\omega$ to each of its failures after completing the list, independently of actual lengths. By the maximizing-fiber argument total new debt is at most $\omega w_j r^{k-|Q|}$. Thus fewer than $|P|/c$ rows are omitted by the end, even counting the start's failures. This bound needs no rounding of the fractional solution.

The full start proposes on more than $1-1/c>1/(64H)$ of the pool. Off one fixed-map exception there is a first active rainbow proposal. Fix its list and row on a most frequent subfamily of the successful columns. Its witness beats $w_j$ and avoids all rows already omitted. On **any** demand to any strictly earlier version in this witness, some serving list proposed successfully at that row. Otherwise failed serving lists alone would have accumulated debt at least one. Each such proposal is active by prefix containment, and its pins collide by earlier priority. One may use just the first available such proposal. Its identity is recovered from the row, that earlier version and its predicate slice. Neither demand membership on other rows nor an arbitrary vector of prefix lengths has to be sent.

**Product step and losses.** At a binary decision with a product beating the parent weight, retain the agreeing subfamily. Omit its common holes. In each fixed row class remove whole maximizing fibers at the corresponding child weight while the remainder exceeds that weight times $r^{k-|Q|}$. Issued pins give a single fixed map on more than $1-1/(16H)-1/c>1/(64H)$ of the pool. Apply the fixed-map estimate on the original product. Off its exception each column admits a rainbow continuation. Choose one per column. Encode its side and sorted new cells with one continuation bit and $\lceil\log(km)\rceil$ bits per cell, ending with one stop bit. These codes are prefix-free and identify the entire fiber by uniqueness in a class. Some code of length $u$ receives at least $2^{-u}$ of the surviving mass by the prefix-code inequality. Retain its whole fiber and those columns. This maintains the pool, rainbow pins and child weight.

After the sweep run the product step on the **one** local tree of the fixed proposal. Its witness is in the callable domain for this whole column family. At a direct output the final pool has the fixed failed pair. At a transfer freeze just the target predicate slice on a largest subfamily, losing at most $B$ bits. Every point in this product is a demand and hence gets a fixed colliding label from the sweep. This contradicts the fixed-map estimate.

For completeness, across both descents there are at most $32HA$ tests, costing at most $32HA(b_*+3)$ bits including sides, stops and a factor two for exceptions. New pins are disjoint within each descent, giving at most $2k(1+\lceil\log(km)\rceil)$ further bits. The proposal choice, its own exception and the final profile cost at most $2B+4A+4$ using the support bound. Thus total log loss is at most
\[
 32HA(b_*+3)+2k(1+\lceil\log(km)\rceil)+2B+4A+4 < 3B             \tag{10}
\]
eventually. Every absolute exception of size $2^{-p}$ therefore removes less than half when invoked, inductively even just after an agreement restriction. This is a single sequence of fixed products. There is no union over the column subfamilies.

The fractional feature can be strict. At three columns $i$ modulo three demand row $i$ and allow all except row $i+1$. An order serves at most two demands by cyclic precedence. The three cyclic shifts of $(0,1,2)$ serve two each, with every demand served twice. Weight $1/2$ on each is optimal by summing the constraints, whereas the integral minimum is two. The underlying cycle is the one in [56N, Loop 3](../seam_56n_multibranch_matching_trees_and_closed_entrance_vc_rcp/SEAM_REPORT.md). Here the debt rule puts its fractional price directly into the depth-weighted bound.

## Loop 6 · Compile the supplied stores without a global case split

Use exactly the constant-width proof of [65N, Loop 3, (5)–(7)](../seam_65n_binform_7a_sp_and_unbounded_overlap_rcp/SEAM_REPORT.md). Its address search locates a failed source, whose two control bits select one of two private lifted pyramids by parity. Write the controls as $\alpha,\beta$ and their diagonal forms as $\Delta=\alpha-\beta$ and $\Sigma=\alpha+\beta-1$. The proof forgets the extreme choice before entering the shared search. Its final aggregation test stores the negative of a private literal sum. The previous lower bound $h^{2h}<\min W_{\rm old}$ allows arbitrary affine outer tests and acyclic use of these stores but requires nonnegative linear combinations of retained slacks at boundaries.

Use **one outer cell** and one version per supplied vertex, with the nonlinear promise
\[
              \sum_{\text{retained occurrences }u}\min(0,u)\ge0.    \tag{11}
\]
This is exact store truth. Each split uses its own test and transfers to the actual answer child. The retained subset rule verifies the full promise implication independently of the incoming path. A reachable leaf of this proof identifies a fixed failed input, using the stored falsifying literals or the aggregated zero sum with the final control bit. More explicitly, endpoint literal sum zero and private literal sum zero force every constituent literal false. On the active diagonal the late test of $\alpha$ fixes the entire pattern, so its mismatch literals are false too. A wrong aggregation answer together with the retained falsifiers is impossible. The contradictory extreme checks are likewise empty by 65N (5). Unreachable leaves can use any fixed output. Thus each local cost is at most $2c_h$. For general SP leaf identities one could instead bisect the negative input sum in the local routine as in [64N, Loop 2](../seam_64n_moonshot_semantic_reuse_sp_and_existential_rcp/SEAM_REPORT.md).

On the full Boolean cube under any bipartition of the **raw variables**, each supplied store is either empty or fixes some literals and tests some subset of the four patterns of at most one control pair. Indeed the scans retain only bit answers, the additional early tests involve just that pair, and a nonpositive aggregate required to be nonnegative is the conjunction of the falsifying bit answers. The opposite aggregation answer is retained only in its inconsistent leaf. This also works after restriction to the one-hot products with evaluated gates kept on their own sides. If the controls are on opposite sides, split on the first bit, leaving a Cartesian rectangle for each value. If they are together a single rectangle suffices. Put each rectangle's rows first in one order. On a column of that rectangle the whole row set is then served. There are at most two orders and at most four distinct column slices, even covering **all** true points. Diagonal equality on split controls really needs two orders when both patterns are live, since the two demanded crosses both fail. The functional on this separate family can use a slice allowance of four or greater.

Consequently with $S_h$ supplied vertices the same expression as (9) at $c_h$ has
\[
                       \mathcal W_h\le4c_h^2 S_h=\operatorname{poly}(h).
\]
There is no new stored occurrence, global control partition or proof rewiring. Different versions price their own control pair. Conversely on pointer–color, a compiler of cost at most $S q^{o(k)}$ for an $S$-vertex family would imply $S\ge q^{(a-3-o(1))k}$. This applies for example to constant-width stores with $q^{o(k)}$ fractional cover per exact promise and polynomially many available input terms, using the exact local routines just described. An arbitrary equality of a row integer and a column integer can require one order per common value, even at width two. Nothing here bounds the best semantic replacement for every such store, nor proves an unconditional lower bound on unrestricted stored SP size.

### Exact controls and reproduction

The [Python probe](probe_seam66n.py) uses integer and rational arithmetic with explicit exceptions. These are finite checks of ingredients. The extraction and compilation theorems have not been machine-verified.

* For $16\le a\le128$ the replay visits **3,324,757** legal triples of preterminal type counts. The ratio $7/13$ is attained at $a=16$ for type 1, and the largest preterminal price exponent including the next sweep at $a=16$ is $127/10$. The order test examines 1,320 combinations with ties, zero cuts and two orientations plus a scrambled order, with 116 residual incidences and 28 tight sorted-gap counts.
* Across 32 signal fibers the stale gap has mass $7/8$ on 448 incidences. After refreshing, the new unmarked mass is $1/8$ in the gap of each of 256 incidences. All three type thresholds are tested at equality and immediately above. Sixty-four correlated triples attain all three conditional probability endpoints.
* The grid test has 28,224 covered and 8,256 residual cases. With integral step $u$ the lower offset $-u$ is attained 256 times and the largest possible actual residual $2u-2$ is attained 180 times. Both floor rounding and the strict threshold cost one lattice unit at this end. The larger necessary half-open strip $[-u,2u)$ has exactly $3u$ integers away from boundaries. In a separate rescaling with three rates 16, all 32,768 triples of common words give distinct dot tuples for a minor of determinant four. The successive intervals retain 13,326, 418 and 16 triples against a final bound of 5,832. The last two levels each have three contributing earlier prefixes, so their centers really move.
* Intersection inversion over seven patterns of total weight 40 tests six centers. Five removals include one exact threshold hit. Two units are left over and 17 require a symbol correction. A separate nine-pair check uses a bucket of mass $1/4$ with conditional far probability $3/8$ and mean squared one-hot distance $5/2$, including the two bucket denominators of 65W (6). In the diffuse-tail test 64 of 256 patterns hit the repeated pair. Of 13,824 packet-guess trials, 1,728 hit, attaining the $1/8$ fraction for two guesses on four choices at three independent vertices.
* All 512 failure masks on the fractional triangle give 768 omitted and 768 surviving row incidences, including 576 with partial debt. The separate 65N clipped-quantile regression uses $h=256$ and block sizes 512, 768 and 1,024. In 336 tail tests six clipped quantiles change all six associated ranks and 36 tails attain the retention bound. The agreement check hits 472 upper bin endpoints plus explicit valid and invalid hole budgets. The store replay checks the four contradiction identities on 25 rational control pairs, 100 mismatch identities, all 1,024 control-set/bipartition combinations on six bits, 64 tight split diagonals and 32 aggregate assignments.

From the repository root on core 7,

~~~sh
P=rhofloor/sketches/blueprints/seam_66n_beyond_affine_7a_sp_and_predfree_rcp/probe_seam66n.py
taskset -c 7 python3 "$P"
taskset -c 7 python3 -O -W error -B "$P"
taskset -c 7 ./tools/mutate "$P" --seed 66 --limit 16 --check-opt --data-checks
taskset -c 7 ./tools/mutate "$P" --seed 66 --limit 16 --check-opt
~~~

The two stdout streams matched byte for byte, 323 bytes, SHA-256 `41f05618d19dc8f57a72ae5ccdb894b88eb8eddfe94623e8ab5acb2e06499917`. The first run exposed a weak witness-existence check, multiplication indistinguishable from floor division on unit coefficients, and a conjunction checked only on valid bins. The replay now compares the full surviving witness set against precedence, includes a nonunit determinant of 58 and tests both invalid bin conditions separately. The final data audit detected **26/26** corruptions at their intended first failure in each mode. The final source sample detected **16/16** of the sampled edits from 1,624 candidates in each mode, 15 by exception and one by changed stdout.
