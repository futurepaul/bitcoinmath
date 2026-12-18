# Seam 54N · Paying once per component for reusable bans

Stage 1, base `927fa83`. [Probe](probe_seam54n.py) · [53N, especially (5), (6), (8)](../seam_53n_congruence_closure_replay_and_matching_charge_dag_rcp/SEAM_REPORT.md) · [52N, especially loops 1, 2, 4](../seam_52n_erasure_replay_ternary_merges_semantic_width2_dag_rcp/SEAM_REPORT.md). Logs are binary.

## Results and scope

Use the pointer–color 4-CNF below, sufficiently large powers of two $q$, fixed integer $a\ge16$, $k=q+1$, $m=q^a$, $H=1+\log q$ and fixed $0<\epsilon\le1$. The proof results require **all-column routing**, supplied in particular by the indicated refutations. Each probabilistic version requires success mass **strictly above $2^{-p/2}$** with its own parameters below.

* For a fixed comparison DAG with $n$ nonterminals, at most five children per vertex and at most four tests per state, balanced separators of size $w=O(q^\beta)$ give
  \[
               n>q^{(a-2-\beta-\epsilon)k},\qquad 0\le\beta<a-2.
  \]
  This includes treewidth at most $w-1$. It applies directly to binary Boolean-semantic width-two DAG $R(\mathrm{CP})$ and width-three stored-context DAG SP, with $L$ proof vertices in place of $n$. The same bound applies to expanded deductions of reusable pairs or triples, at their actual size and separator width. It allows unboundedly many interacting one-way steps, even with exponentially many paths. The proof follows just one component at a time. All exposed entrances into that component share the same budget.
* Another version allows an entire UP or binary contradiction script per learned word. For a tree of uses with total local length $M$, even with $d\le k\log q$ common guards and different trees on different branches, **all-column** replay gives
  \[
                         2^d M>q^{(a-3-\epsilon)k}.
  \]
  Here $M$ is the maximum branch length after unfolding citations as specified in loop 3. This includes bounded Horton–Strahler number and unbounded chains regardless of the treewidth inside the local scripts. Neither theorem has a power of the length proportional to the number of batches.
* **Six live signs are necessary and sufficient** for a saturated closed semantic stall with repeated trial-backbone import in 53N's sense. The upper witness has twelve residual words and 57 lines. The exact minimum claimed here is in signs. One simultaneous pair round refutes this witness. For each $j\ge0$ there are closed saturated examples still stalled after $j$ productive synchronous rounds on $6j+14$ signs. The round rule and a general lower bound on the signs are in loop 5.
* For the actual collision problem, **success mass $>2^{-p/2}$** forces a high-price interval with separator width above $q^\tau$ if $V\le q^{\lambda k}$ and $2\lambda+\gamma+\tau<a-3$ (loop 6). In particular this forces superpolynomially many distinct high-price vertices under a subpolynomial separator profile. Without a profile we sharpen 53N's touching estimate to $r=O_a((t+1)q^2 H)$ and give a **matching obstruction to the uniform local pool test** at $t=\Theta_a(m/(q^2 H))$. The obstruction uses actual color collisions and even admits an encoding by fixed global affine cuts. The obstruction is specific to this test.

No unrestricted proof lower bound is inferred. [GGKS, Question 10.1, p. 23](https://theoryofcomputing.org/articles/v016a013/v016a013.pdf) asks for a lifting theorem for DAGs of intersections of triangles, a broader goal than this particular search.

## Loop 1 · Strengthening the fixed-pool estimate

At each of $k$ positions require a selector among $m$ cells, and at each cell require a color among $q$. Use binary prefix OR gates $d=v\vee w$ encoded by $\bar v\vee d,\bar w\vee d,v\vee w\vee\bar d$ and final units. Forbid any two selectors in different positions together with the two indicators for a common color. Choosing one selector and color per position proves inconsistency. On the one-hot crossing
\[
 X=[m]^k,\quad Y=[q]^{km},\quad U=m^k,\quad A=akH
\]
evaluate gates on their own sides. Write $K_x$ for the selected cells. Only collision inputs can fail. Each orientation of an affine test is a prefix of a fixed row order at each column, by separating scores and breaking ties at a cut. A terminal for two specified cells and a color can label the rows selecting them by those two cells if their colors match the specification. Otherwise its map is empty.

A pool $(P,Q)$ is a nonempty fixed set of rows all containing the pins $Q$, $|Q|\le q$, with $\Pr_{x\in P}(T\subseteq K_x\setminus Q)\le r^{-|T|}$ for every nonempty cell pattern $T$, $1<r<m$. A fixed partial map assigns subsets of $K_x$ of size at most $q$. Validity means a collision in **every** assigned label. Use $z=1$ or $H$ and put
\[
 \alpha=1/(64z),\qquad R=\lfloor r/(64z)\rfloor,\qquad
 p=\lfloor R/(2048q)\rfloor,\qquad p\ge H.
\]
For a fixed map covering an $\alpha$ fraction of $P$,
\[
           \Pr_Y[Q\text{ rainbow and map valid}]\le 2^{-p}.       \tag{1}
\]

Here is the change to the fragment proof of [52N (2)](../seam_52n_erasure_replay_ternary_merges_semantic_width2_dag_rcp/SEAM_REPORT.md). Conditional on any injective core coloring, for each covered row prescribe injective colors on the rest of its label avoiding the colors of the label's core part. A hit of one full prescription disproves validity. The prescription distribution from a uniform covered row is $R$-spread on (cell, color) pairs, by projection and $\alpha^{-1}r^{-j}\le R^{-j}$ for $j\ge1$.

At sizes $\ell=q,q/2,\ldots,1$ maintain fragments of size at most $\ell$ with subprobability masses, initially the prescriptions. Each retained fragment together with the samples already accepted contains a prescription. In a fresh Bernoulli sample $W$ of density $\rho=256/R$, for each fragment $F$ take the first support member $B\subseteq F\cup W$ in a fixed order. Replace $F$ by $T=B\setminus W\subseteq F$ and discard its mass if $|T|>\ell/2$. The retained mass is still spread without renormalization. For the discard bound encode $Z=W\cup T$. The first support member inside $Z$ is still $B$, so there are at most $2^\ell$ choices for $T\subseteq B$ and $W=Z\setminus T$. Its probability is at most $\Pr[W=Z]\rho^{-|T|}$, and fragments containing $T$ have total mass at most $R^{-|T|}$. Conditional expected discard is therefore at most $2^\ell(\rho R)^{-\ell/2}=8^{-\ell}$.

**Retry only the current size.** Accept a sample if discarded mass is at most $2^{-\ell-1}$. Otherwise keep the old distribution and try again. Markov bounds one failure by $2^{-\ell}$, even at $\ell=1$. Preallocate $\lceil 2p/\ell\rceil$ independent attempts there. The chance any size runs out is at most $H2^{-2p}\le2^{-p}$. Total accepted loss is at most $\sum_{\ell\ge1}2^{-\ell-1}=1/2$. Hence a surviving empty fragment witnesses a hit. The union of **all** preallocated samples, including rejected and unused ones, is independent across pairs with density at most $(4p+H)256/R\le1/q$. Raising density to $1/q$ and replacing the bits cell by cell by one uniform color only increases the hit probability. Conditional on the other cells it is constant or changes from $1-(1-1/q)^j$ to $j/q$ for some $j$. This proves (1). Conditioning the accepted samples themselves to be product samples would be incorrect.

### Two ways to pay for rows

With initial pins $Q_0$, put $f=k-|Q_0|$. For any set $S$ of available rows and weight $b\ge1$, while $|S|>br^f$ maximize $r^{|T|}|S_T|$ over extensions on free positions, breaking ties deterministically. Here $S_T$ denotes rows containing $T$. The empty extension beats $br^f$, while full pinning gives at most $r^f$. Comparing with further extensions proves that $S_T$ is a pool at $Q=Q_0\cup T$, with
\[
                      |S_T|>br^{k-|Q|}.                              \tag{2}
\]
Remove the **whole** slice and continue. There is at most one slice for each extension, even the empty extension. Thus one child pool in a recursive partition can be named just by the new pins. Recording another arbitrary row at each level would waste a power of $q$.

For a single moving prefix use instead 53N's sweep. Skip previous marks, propose pins contained in the current row whenever the available prefix through it contains a pool satisfying (2), and mark failures **after** the list. More than $br^f$ failures contradict the same maximization on them at the last row of the maximizing slice. The pool need not contain the proposal row. If all active proposals have colliding pins, the resulting map is valid and covers the prefix outside the marks. In both procedures the sets and choices must be fixed by advice or a counted history before invoking (1).

We use the following common convention. Enumerate every relevant pool and fixed map pair, ignoring insufficient coverage. If the log count is less than $p/2$, outside an exception of mass at most $2^{-p/2}$ every such valid map forces collision on its pool's pins. Subpools, maps and columns need no mutual independence. Below $c=1+1/(8H)$, so
\[
           1-1/c-1/(128H)>1/(64H).
\]
This small loss per level costs $c^{O(A)}=2^{O_a(k)}=q^{o(k)}$ altogether.

## Loop 2 · Reuse through separators

A fixed DAG has a full root, at most five earlier children per nonterminal and an ambient conjunction of at most four comparisons per nonterminal (constants allowed). Each active ambient slice must be covered in full by its children at the successful column. Here use fixed edges and all vertices, permitting empty targets. Terminals are as in loop 1. Count $1\le n\le U^2$ nonterminals. On their undirected graph give a recursive decomposition removing at most $w$ vertices each time, leaving components of size at most half the current size. Take integer $1\le w\le q^a$ and $D=\lfloor\log n\rfloor+1$. A tree decomposition with bags of size $w$ suffices. Assign vertices to containing bags, take a centroid of the weighted tree and remove its bag. The subtrees of other vertices cannot cross that bag. Restrict the bags and repeat. A weighted centroid exists by moving into any side of more than half the weight until none remains.

Use
\[
          z=H,\qquad r=2^{38}a^2 w q^2H^4<m.
\]
For success mass $>2^{-p/2}$,
\[
                           c^D n\ge (m/r)^k.                         \tag{3}
\]

### One path with several entrances

Start with $(X,\varnothing)$, the whole graph and just the root exposed. The invariant on a current pool is that every row belongs to an exposed vertex of the current component **earlier than every previously removed separator vertex containing that row**. If there is no such previous vertex, membership in any exposed vertex suffices. Exposed memberships used on this pool are known. At the top this holds since the root is full.

Reveal the separator and all its nonterminal children. For each newly needed comparison on the pool of size $N$ use a local rounded cut. With $B=30w$, round down to a multiple of $\max(1,\lfloor N/(128HB)\rfloor)$ and when the step exceeds one discard the following block. At most $B$ cuts are needed, costing at most $N/(128H)$ rows together. With step one keep everything. Each cut has at most $256HB+2$ descriptions. On retained rows memberships are now fixed, including the old ones. Terminal exits of the separator have one activation bit each, giving their whole valid maps.

Use these exit maps wherever available. On remaining rows take the earliest containing vertex among the current exposed vertices and those just revealed, including the separator. It cannot be in the separator. Such a vertex would have an earlier covering child. That child cannot be in a previously removed separator by the invariant, nor in a discarded sibling by absence of cross edges. An internal child would have been revealed, and a terminal would already have covered the row. Thus the chosen vertex belongs to a remaining component and precedes all removed vertices containing the row. Group by **component**, keeping all exposed vertices there. The invariant holds on each group. This is why a shared child never has to be paid for separately at each entrance. Taking just one start per component without carrying the other exposed memberships would lose rows.

In a component of size $s$ with at most $d'$ levels left use budget $b=c^{d'}s$. Claim its pool cannot satisfy (2) with this budget and have rainbow pins off the exceptions. Apply the partition procedure of loop 1 to each group with weight $c^{d'-1}s_i$ for its component size $s_i$. Every new subpool has colliding pins by induction on remaining levels. Assign those pins throughout that slice. This map, together with the direct exit labels, is fixed by the history through **this** split, independent of all later choices. Uncovered rows cost at most
\[
                 N/(128H)+c^{d'-1}\textstyle\sum_i s_i\,r^{k-|Q|}
                     < N/(128H)+N/c .
\]
At the bottom there are only exits and discarded bands. Equation (1) now gives the claim. Applying it at the top proves (3).

For the count, a path in the fixed decomposition is determined by its destination, with at most $2n+1$ choices including intermediate nodes (nodes with nonempty separators consume vertices and every empty separator branches at least twice). The depth is at most $3A$. At each step allow $30w$ rounded cuts and $5w$ exit bits. A path to a subpool specifies, for each of the $k$ positions, no pin or its first pinning level and cell, at most $(1+3Am)^k$ choices. This uniquely reconstructs the slices by whole-slice removal. The log of the test count is at most $2048wA\log(wA+2)<p/2$ for large $q$. For example $\log(wA+2)\le 3aH$ and $p=2^{21}a^2wqH^3$. The root has the required spread because $r<m$. This proves the stated exponent, absorbing $c^D$ and powers of $H$. If $n>U^2$ the asymptotic conclusion is automatic.

### Applying the test

For a semantic proof use falsities of lines, starting at the empty last line. Boolean soundness gives a cover by premise falsities. Axioms have empty realizations or give original terminals. This uses actual affine signs and no coefficient bounds. For stored SP use the true store, starting empty. Branch on complementary tests on the cube, retaining a subset of the old store and chosen answer. The successor for the true answer inherits true signs. Each closing leaf uses a real infeasibility certificate for its store, inputs and boxes. As in [52N loop 1](../seam_52n_erasure_replay_ternary_merges_semantic_width2_dag_rcp/SEAM_REPORT.md), eliminate variables by pairing bounds and expand the negative constant as a nonnegative sum of slacks. Where the store holds, the input and box part is negative. Widen to that comparison and recursively split the sum into halves, following a negative part to an input. Boxes cannot fail. This adds a private tree of polynomial size per leaf, increasing the maximum bag size to at most $\max(w,2)$ by attaching edge bags. Use the actual LP tests even if Boolean names coincide. Thus $n\le (L+1)\operatorname{poly}(q)$ and fixed polynomial factors fit the slack. This applies to arbitrary fixed-width stores within the four-test cap here.

There is also a direct use for 53N (5). A stored ban $T$ means that its realization has a search. In a consistent binary theory, a feasible $T$ forcing an old word $W$ forces each letter separately. Every such letter is a global backbone literal or reachable from a single source in $T$. Indeed reachability from assumptions gives a clash from at most two sources if inconsistent. Otherwise the remaining implication components can be assigned in reverse topological order with their complementary components opposite, extending the forced closure. Apply this to $T$ and the opposite of the claimed letter. Consequently one can record binary transitivity one edge at a time, covering $[u\bar w]$ by $[u\bar v],[v\bar w]$. A path from $u$ to $\bar u$ gives a singleton. Opposite such units close. Cover $[T]$ by the old certificate and at most four missing-letter failures, using the stored pairs from these paths or singleton failures. An inconsistent $T$ already contains a contradictory pair or unit, or the binary theory itself closes. Use original words with erased permanent literals justified by their earlier failure states, factoring the erasures as separate steps if needed. All these states have width at most four. On the fixed signed vocabulary there are only $O((s+1)^2)$ different binary or shorter bans, so retaining first derivations permits unrestricted rounds of binary closure on $s$ names. For higher substitutions one can point straight to the original word since entailments compose in the growing theory. This count concerns a monotone run, with fixed assignments retained as units. Count any other states actually used, including original certificates.

For a simultaneous pair trial, fixing $T$ and finding a contradictory binary residual can use two implication paths, one in each direction between a sign and its opposite. Under each starting sign keep the conjunction of $T$, that sign and one failure literal, using the preceding failure or the cited word as children. Clash at the end, and join the two starts. This uses at most four comparisons per state. For a stored SP trial fixing three signs, the direct two-child store cover suffices. In particular bounded treewidth of the **actual expanded dependency graph** gives (3). For $n=O((L+1)^j\operatorname{poly}(q))$ it gives $L^j>q^{(a-2-\beta-\epsilon)k}$. Long transitive chains, or chains of diamonds with two branches sharing the preceding lemma, can have constant-size bags (keep consecutive layers together), even though unfolding the latter can take exponential size. This does not assume that contracting large local scripts to points preserves a width bound in the reverse direction.

## Loop 3 · A centroid for learned words with large local proofs

Here we can restrict the graph of **citations** without restricting the edges internal to an UP computation. A node certifies a word $T$ of at most four signs by a local refutation under its letters. The root word is empty. An instruction derives a fresh literal by a banned word all of whose other letters are known true, or ends in a clash or a fully true banned word. A word may be original or a citation to an earlier node. Permit one private contradiction under a single extra trial sign to learn its opposite, then continue. More such calls at the same level are fine. Local nesting is at most one for the following count. This includes a final 2-SAT decision by paths after UP, since one follows one path under a trial assumption, learns its opposite, then follows the other path. Every cited reason must include its erased requirements. The local refutation need not derive any of the cited lemmas as singletons.

For semantic extraction the original words are the failed inputs, falsities of tautologies or boxes and, for each inference, the conclusion falsity with one true sign from each premise in all possible ways. They are length at most four with the specified input failure or empty realization. We can add any such certified short words. For SP use its infeasible leaf stores with the private trees of loop 2. A formal valuation avoiding all original words would satisfy all semantic lines by induction or follow true stores to a leaf. Fixing a semantic line's falsity leaves at most two letters per premise-selection ban. Together with the learned premise clauses these binary constraints already contradict every valuation. Fixing a store leaves the two successor prohibitions at most unit or already satisfied, and together contradictory. This explains the unrestricted **logical** strength of pair and store learning. The issue is the cost of repeated citations.

Count the tree obtained by expanding **each use** of a learned word, with the whole local script counted once per node occurrence. Let $M$ bound the resulting number of local instructions including final instructions, per branch. Original terminal reasons are free to share. Either count original single-comparison searches once as external public work, or include a fresh copy in the local count per use (at most a polynomial factor for SP). Different branches may have different scripts. Use $z=H$ and
\[
             r=2^{38}a^2 q^3 H^4<m.
\]
For success mass $>2^{-p/2}$ and at most $d\le k\log q$ common guards,
\[
                     2^d M>q^{(a-3-\epsilon)k}.                      \tag{4}
\]
Here take the fresh-copy convention for $M$, or absorb its fixed polynomial factor into the slack. Complete formal derivations give all-column success. For the mass version keep the same trees and instructions and require their local covers on every successful column.

### Putting a citation inside one sweep

Work in a fixed row domain with common pins $Q_0$. A script of weight $b$ returns a valid map covering its domain except for at most $b r^{k-|Q_0|}$ rows. Its returned map is the proposals of its final full-domain list. As in loop 1, each list uses an order for **one** failure sign or a fixed full target. Delete previous local marks before the list, keeping the marks common across the local instructions. For an ordinary force or final conflict, the target is covered by the original certificate and at most four earlier failure states. Indeed unless an earlier fact fails, the whole word is true. Inherited assumptions hold throughout the domain. An empty original realization or a clash also works. At an active proposal the entire pool lies in the current target. Earlier maps cover their required parts on it, since prior marks are excluded. Their first-available union with the certificate is valid, proving the proposal by (1). Use weight one for a direct list.

If a step cites a lemma of weight $b'$ instead, give the list weight $1+cb'$. On **each** proposal pool fix the at most four cuts for the cited word exactly, and run its proof on the subset where that word holds, with the pool's pins and fresh local marks. It returns a valid map outside at most $b'r^{k-|Q|}$ rows. Together with the earlier failure maps this covers more than $1-1/c$ of the pool. Apply (1) to that bounded union. The earlier failure maps do not have to be reconstructed inside the cited proof. For a private single-sign trial the proposing pool already satisfies the trial sign and the same argument works with the inner script on the entire pool. Inherited earlier maps there are safe because their prior marks were excluded before proposing. If a cited word is known absent throughout the domain its map can just be empty. Successive instruction weights add. Single-comparison certificate searches can use ordinary sweeps within their domain, retaining actual terminal answers.

### Preventing linear nesting

For a tree of $N$ lemma occurrences take a centroid $v$ by node count. On the current fixed domain split by whether $T_v$ holds, using its exact cuts. Where it fails run the root-side component with this citation absent. Where it holds run **just the local script at $v$**, calling the components below it at the steps citing them. If $v$ is the root its word already holds on the current domain, so the first branch is empty. Prior absent citations stay absent on all subdomains. Both branches use fresh marks on their restrictions. To return one map hide the split behind a full-domain sweep of weight $c$ times the sum of branch weights. In each proposal instantiate the split afresh there. The two full branch outputs jointly cover more than $1-1/c$ of the proposal by (2), proving its pins collide. This last sweep keeps future descriptions independent of all the cuts taken inside either branch. The case of one node can use its local script directly.

Every recursive component has at most half the lemma nodes. Along a path charge one factor $c$ for the split, at most one for a private literal and one for a cited proof. The local instructions contribute their own unit costs, including the one at a citation step. Thus for $h_0=1+\lfloor\log N\rfloor$ total weight is at most $M c^{3h_0}$, with at most $3h_0+O(1)$ simultaneous pool levels. This also follows by distributing the multipliers down to the individual local instructions. No factor for the number of proposing pools enters the weight.

For guards fix their exact cuts first, using the branch domains and binary unions of the final branch maps up a fixed tree. These unions are deterministic given the cuts, since a full output list has fixed marks and proposals independent of its subcalls. Under the contrary bound $2^d M\le U$, $h_0\le 1+A$, and the total uncovered set has size at most $2^d M c^{3(1+A)} r^k$. If this is at most $U/2$, (1) at the root gives a contradiction. For the description count, the guard log cost is at most $d\log(U+1)$. A path of at most $12A$ levels specifies the instruction or branch, proposal row, and up to four exact cuts at each level. With at most $O(U)$ occurrences including splits, $32A$ bits per level suffice for large $q$. A basic map or pool needs just this history, its list and prefix. Count also bundles of up to five maps and one pool, padding by empties. The log count is below $8192 A^2<p/2$. These lists are fixed independently of subcall choices since the weights, list memberships in the current domain and marks depend only on the path. Substitution proves (4).

**Reuse audit.** If local lengths are $O(s+1)$ and one keeps at most $O((s+1)^2)$ pair or shorter lemmas, unfolding costs at most $O((s+1)^3 B)$ where $B$ is the largest number of paths from the root to a lemma, counting parallel citations. A bound of $b$ users counting multiplicity and $j$ branching vertices along each reverse path gives $B\le b^j$ by tracing toward the root. In particular $j=O(\log(s+1))$ with constant $b$ costs a fixed power. Even a tree by **distinct users** with several local uses per child admits a variant. If each child is cited at most $b$ times by its sole user, split the distinct-node tree first. Each centroid step can repeat a child-side component at most $b$ times, increasing the weight bound by at most $b^{h_0}$ and the description log by $O(h_0\log b)$ for fixed $b$. Two simple implication paths use any binary reason at most four times, by the two arcs per clause. These bounds allow arbitrary numbers of one-way batches and high internal sharing in such paths or UP. They do not turn bounded fan-out alone into polynomial unfolding. The layered diamonds from loop 2 give the obstruction to that counting argument.

**Horton–Strahler number.** Orient edges from users to cited lemmas, keeping parallel occurrences. Assign leaves rank zero. At every other node take the largest child rank, adding one if at least two children attain it. With root rank $j$, fix one preferred maximum-rank edge at each nonleaf. Every nonpreferred step decreases rank strictly. A path to a specified endpoint is determined by its ordered list of nonpreferred edges. Between them follow preferred edges until the next specified tail, and finally until the endpoint. Acyclicity gives uniqueness. Thus with $E$ citation occurrences before unfolding,
\[
                      B\le\sum_{i=0}^j E^i\le (1+E)^j
\]
for $j\ge1$, with $B=1$ for rank zero in a rooted reachable graph. If total local length before unfolding is $M_0$, then $E\le M_0$ and (4) applies with $M_0(1+M_0)^j$ in place of $M$. For instance, on all columns with $M_0=O((L+1)^3\operatorname{poly}(q))$ and fixed $j$ this gives $2^d L^{3(j+1)}>q^{(a-3-\epsilon)k}$ by using half the slack in (4). A path can still have unbounded length at rank zero. The exponent is uniform in the number of batches.

## Loop 4 · Six signs attain the repeated-backbone boundary

Use exactly the convention of [53N loop 4](../seam_53n_congruence_closure_replay_and_matching_charge_dag_rcp/SEAM_REPORT.md). Saturate with all impossible or individually input-failing words through length four on actual line names **before** projection. Project permanent assignments by deleting false conjunctions and erasing true letters. Count live names before identifying equivalents. For original residual family $F$, close the binary theory $B$ by banning every $T$ of length at most two for which
\[
             B\land T\text{ is inconsistent, or }
             B\land T\models W\quad\text{for some }W\in F.            \tag{5}
\]
Words denote conjunctions, and a ban forbids that conjunction. Use all the same substitutions through arity four for trial rules at the fixed point. Inconsistent antecedents already have a forbidden subpair or shorter ban. Learn permanent units and restart. Try each polarity of each sign. Under the assumption iterate UP and import all forced literals of the current residual binary family, testing again until stable or inconsistent. Learn the opposite permanently on failure. In particular a trial with a satisfiable binary family can still fail later.

Recall why five cannot suffice. A first proof line with no fixed true disjunct and no complementary pair gives a residual ban of length at most two. For each earlier premise use its fixed true witness, omitting actual tautologies. Together with the line falsity these at most four signs are impossible by soundness, or constitute the input failure at an input. Saturation supplies the ban. A trial leaving at most two unassigned signs sees everything. Thus at five names each literal forces at most one other name. The constrained binary blocks are disjoint pairs, since two constraints meeting at a name either give two consequences of one polarity or a two-edge implication path. Each block forbids one corner or two opposite corners.

A trial fixing two signs cannot leave such a block among the other three. In a final binary model choose a block literal forcing its mate, possible since there are no more backbone units. The model must violate a higher word. The two trial-fixed signs, that block literal and the third free value force the violation under $B$. By (5) through arity four this was a trial rule, now binary, a contradiction. Thus there is just one block, by trying a literal fixing one whole block. Take the first line not entailed by the permanent facts and $B$. On any binary model of its residual falsity $T$, the nontrivial earlier premises are witnessed by at most one extra block literal up to implication. Indeed in a one-ban block the nontrivial binary clause is unique, and in a two-ban block either coordinate determines the other. Saturating with the actual premise witnesses first, then applying (5), thus bans $T$ with at most one extra literal on each such model. If $T$ uses only the block, its feasible corner is already excluded. Otherwise trying a letter of $T$ rules out $T$ in the trial binary family. This precludes a singleton and forces the opposite mate in a pair. Two free letters would leave the whole block. For a mixed pair either its block letter fixes the block, or its opposite does, so trying the block letter or the free one respectively fixes at least three signs. This proves the lower bound, including smaller cases by the first pair and the two-remaining test.

### Witness and saturation

Use signed indices on six independent raw bits. The following are banned words, with the first row providing the initial pair and two successive guarded steps.
\[
\begin{array}{rrrrr}
 (-1,-2)&(1,3,4)&(2,3,4)&(-3,5,6)&(-4,5,6)\\
 (1,5,-6)&(2,-5,6)&(2,3,5)&(3,-5,-6)\\
 (1,3,6)&(1,-3,-5)&(2,-3,-6)
\end{array}                                                        \tag{6}
\]
For a word $W$ write $D_W$ for the clause of its opposite letters. Use as flags the eleven $D_W$ for triples plus $\bar h$ and $h\vee 1\vee 2$ with a switch bit $h$ (indices here are variable names). A flag $F$ is derived as one affine clause-sum sign from $F\vee v_F$ and $F\vee\bar v_F$ with a private bit. All inputs have width at most four. Infer $1\vee2$ as a two-sign line from the switch flags. Given a previously proved $D_V$ for a pair, to prove $D_W$ from both guards $W\cup\{-i\}$ for $i\in V$, first combine the two flags into the single affine sign
\[
                2\sum_{j\in W}[\bar j]\ \ge\ \sum_{i\in V}[\bar i].
\]
This is their conjunction on the cube. Use it with $D_V$ to obtain $D_W$. Apply twice, for $(3,4)$ then $(5,6)$. The remaining two-premise inferences are listed as conclusion ban on the left and premise bans on the right.
~~~text
(1,5)   <- (5,6)  (1,-6,5)       (5,-2) <- (-1,-2) (1,5)
(2,6)   <- (5,6)  (2,-5,6)       (3,5)  <- (5,-2)  (2,3,5)
(3,-6)  <- (3,5)  (3,-6,-5)      (1,3)  <- (3,-6)  (1,3,6)
(1,-3)  <- (1,5)  (1,-5,-3)      (1)    <- (1,3)   (1,-3)
(2,-3)  <- (2,6)  (2,-6,-3)      (2,-6) <- (3,-6)  (2,-3)
(2)     <- (2,6)  (2,-6)         (-2)   <- (-1,-2) (1)
()      <- (2)    (-2)
~~~
There are 20 raw bits, 47 sign names and 57 lines, all used. The probe checks actual Boolean soundness including the two joint inequalities and the empty last line. Extraction gives 53 distinct words. Ordinary propagation fixes all 26 inputs, 13 flags and two joint signs, leaving exactly (6).

The saturation check ranges over
\[
           \sum_{i=0}^4 2^i{6\choose i}
                    \sum_{j=0}^{4-i}{41\choose j}=309736
\]
compatible candidates. Incompatible candidates are discarded by the paid facts. On the seven base bits, requiring both split inputs is equivalent to requiring their flag, and a single one costs nothing unless its mate is tested. Independently track for each split bit where a required input forces that bit. A candidate forces failure of the other input exactly if this requirement holds throughout the surviving base mask. There are 16 impossible and 26 further individually failing candidates, one per input. Their projections again give exactly (6). Thus the same permanent closure works with saturation present from the start. Truth tables over all 64 live valuations check coverage, (5) to stability and every signed trial with repeated import. Only the initial pair is banned in the outer binary theory. No trial fails. This proves attainment on separate inputs, without drawing any proof-size conclusion from the example.

## Loop 5 · How much can a finite number of parallel pair rounds buy?

At a stall of loop 4 try **all pairs in parallel**. Learn every pair whose fixation makes the immediately residual binary family inconsistent, including the rules of (5) through arity four. Do not import trial-local consequences into higher words inside this two-letter test. Add the batch simultaneously, run loop 4 to stability and repeat. The round count measures reuse of learned pairs. There is no cap on UP steps in a single trial. The six-sign witness gains 37 pairs on the first round and the resulting binary family is already contradictory.

Write $n_j$ for the least number of live signs at the initial stall of a saturated closed semantic proof still stalled after $j$ such rounds. The results here give
\[
        n_0=6,\qquad n_j\ge6,\qquad 4{n_j\choose2}\ge j+2,
                  \qquad n_j\le6j+14.                              \tag{7}
\]
For the counting bound, at every stall take the first line whose falsity is feasible in the current binary theory with the permanent facts. Given this falsity the premise-selection bans shorten to at most two literals and all premise clauses already hold in that theory. Inconsistent selections need no rule. Thus a singleton or empty falsity would already fail, and a new pair must be gained. Keep learnt constraints conceptually under restriction, so a previously excluded pair never reappears feasible. Count also the first-line initial pair and at least one more gain after round $j$. In particular unrestricted reuse closes every such proof. The finite upper construction below separates arbitrarily many rounds. Determining $n_j$ exactly for positive $j$ remains open here.

### Three sequences of ORs

Use two payload bits and three disjoint sequences of two-bit blocks $G_{i,0},\ldots,G_{i,h}$, $h\ge1$, writing $P_{i,d}$ for the assertion that at least one bit in the block is true. Require the three initial $P_{i,0}$. At each step each positive source bit guards the next $P$, giving two forbidden triples (source true, both next bits false). At the last blocks the same guards ban the respective sets of payload corners
\[
                      \{11,00\},\quad\{10\},\quad\{01\}.
\]
All four corners are then forbidden, and two cuts give opposite units. Realize each initial pair with its own switch, each triple with a split flag, and each guarded step with a joint sign as in loop 4, including separate signs for the four terminal corners. This is a linear-size closed semantic proof. Gates and payload are independent raw bits. The extracted residual includes all indicated bans.

Here is a saturation check for arbitrary $h$. Eliminate the private bits as before. An individual failure can be tested by requiring the other half of a half-present split pair, which imposes that flag at the cost of the **one** already named half. A joint sign costs one and enforces both guards for one conclusion. Each initial OR needs two switch conditions. Thus with $d$ live letters one has at most $4-d$ flag conditions. With three live letters only a single guarded violation can be newly impossible, and with four none are. With at most two live letters, start a sequence only when forced by a true pinned bit or both switch conditions. Propagate activity forward only through required implications, choosing the active bit freely where possible. A pin fixing just one bit false leaves another choice. If both bits of a block are pinned false, the remaining two conditions can force that block active only at the initial OR itself, since any further step costs an additional condition. If no payload bit is pinned, at most two sequences need be active, so at least one corner is allowed. If one payload bit is pinned, at most one sequence need reach its last block (a second unpinned sequence would require two switch conditions and at least one step), and its corner group allows either value of that bit. With both payload bits pinned there are at most two conditions and no pinned gate, so no terminal restriction need be active. Partial switch conditions can always be completed. This proves there is no new restriction beyond the displayed bans and their supersets. Such supersets are redundant also in (5) and the trials.

### Exact advance

Suppose the available binary theory consists of the $P$'s through depth $d<h$. They are independent blocks. A positive gate in one of these blocks can be supported by itself or by the negation of its mate. There are no other nontrivial supports for individual literals. Hence no feasible pair forces a guarded triple. Every consistent substitution for a triple contains a triple obtained by these replacements. Binary consequences or larger inconsistent antecedents have no additional effect.

For a trial, call a block touched if it contains an assumed bit of either sign. A payload assumption touches the payload. To exhibit a binary model it suffices to satisfy the known $P$'s and **every full transition incident to a touched block**, including terminal conditions incident to touched payload or last blocks. Indeed every shortened triple must have lost a letter from one of its incident blocks. The same works after importing more fixed bits if they touch no new block.

* With a single gate assumption, only its block can acquire extra fixed letters. Its predecessor can be forced active by the known $P$'s, in which case require the touched block active. Otherwise choose the predecessor inactive if necessary. The mate is forced true when one bit is false in a required active block. An outgoing OR leaves either value possible on each bit, and the one terminal corner group leaves both values possible on each payload bit. More explicitly, to vary a predecessor bit activate the touched block if needed, and to vary any successor bit satisfy its OR by its mate if needed. No other transition needs to hold. The same models still suffice with the forced mate imported. With one payload assumption all last blocks can be off, or any one can be on with a suitable other payload bit. Earlier required ORs give no fixed individual bits. Thus every single trial stalls.
* A pair setting a depth $d+1$ block false forces both predecessor bits false in the binary residual and fails. Conversely consider a pair consistent with the known ORs and avoiding those new bans. Start with the required active blocks and any positively pinned gates. Propagate activity through incident transitions only. A conflict with two negative pins in the same block would use up both assumptions there. Beyond depth $d+1$ the preceding block can then be off, since the transition into that predecessor is untouched. With at most one negative pin per block activation always fits. With no payload pin, at most two last blocks need activation since only sequences containing assumptions can advance beyond $d$. With one payload pin at most one sequence can reach the end, and with two none need do so. The corner groups therefore permit completion. This gives a binary model for every other pair.

Precisely three pairs are learned. When all final ORs are known, either value of a payload bit leaves incompatible demands on the other bit in the residual binary theory, by the respective guarded clauses and the final ORs. The single-trial decoder closes. Taking $h=j+1$ proves (7). The probe checks every pair at the open stages for $h=1,2$ on the full live cubes, including all minimal directed supports. Updating the binary theory inside the pair loop advances too quickly for $h=2$.

## Loop 6 · Distinct high-price vertices and the scale of local advice

Use the simultaneous routing of [53N loop 5](../seam_53n_congruence_closure_replay_and_matching_charge_dag_rcp/SEAM_REPORT.md). Fix $V\le U^2$ slots in premises-first order with ambient sets consisting of a singleton test, an intersection of two, a constant or a terminal. At a successful column activate slots including the full root, choose up to five earlier active children for each active nonterminal and route **every row of its entire ambient slice** to a containing child. Let $D_v$ be all arrivals at $v$ over all successful columns, demanding the whole root. The price $\mu_v$ is the maximum number of demands in $D_v$ for which **both** crosses of every two fail in the original ambient set. It cannot be evaluated one column at a time. This applies directly to semantic falsity DAGs and to any such pair replay supplied for SP.

Fix public nonterminals including the root. For each public start $v$ allow $l_v$ candidate private vertices before the next public or terminal exit. Use only the private graph actually reached by following the chosen child edges from $v$, with $v$ adjoined as a start. It can change with the column. Assume on every visit this graph on at most $1+l_v$ vertices admits a balanced recursive decomposition as in loop 2 with separator size $w$. Use
\[
 z=H,\quad r=2^{38}a^2 w q^3H^4<m,\qquad D=1+\lfloor\log(V+1)\rfloor.
\]
For success mass $>2^{-p/2}$,
\[
            \sum_{v\ {\rm public}} c^D(l_v+1)\mu_v
                               >\tfrac14(m/r)^k.                     \tag{8}
\]

### Protecting the exits

By the two-order argument of [52N loop 4](../seam_52n_erasure_replay_ternary_merges_semantic_width2_dag_rcp/SEAM_REPORT.md), $\mu_v$ fixed orders suffice to cover the demands by prefixes inside the ambient set. Briefly write success as $f_i(x)>b_i(y)$ for both coordinates. Orient conflict by $f_1(x)\le b_1(y')$, $f_2(x')\le b_2(y)$. This is transitive through a successful middle pair, and mutual failure must use opposite coordinates. Color by longest chain ending there. Within each color require each demanded row to precede every failing row at its column. A cycle lifts to demands with arcs to the failing row. A shortest such cycle has no two-cycle, and consecutive failures cannot use the same coordinate by transitivity through the middle success. In the alternating cycle compare the thresholds on arcs $0\to1$ and $2\to3$ in the same coordinate. This gives $0\to3$ or $2\to1$, a contradiction. Topologically sort and use maximal prefixes. A single comparison just takes one order if demanded. A public union has at most $1+(U+1)^2$ choices including inactivity since both ambient cuts determine all prefix lengths.

Sweep these public lists with weight $c^D(l_v+1)$ each and common marks. For each active proposal the pool lies inside the start ambient, even when its rows were never themselves demanded. Run loop 2 from there with an artificial full start, using the actual active private graph. At a separator use earlier public exit maps as well as terminal maps wherever available. The routed rows survive the public prefix replacement and the initial pool excludes all earlier public marks, so these maps suffice for every such exit. The proof that the earliest remaining exposed vertex is outside the separator still holds. Private children have their full ambient obligations. The pool exceeds the budget in (2), hence its pins collide. This validates all public proposals successively, taking the first label in the represented union. If (8) failed, the common marks would cost at most $U/4$ and the full root would contradict (1).

We detail the description count since paying for a whole adaptive graph would invalidate this argument. Under the negation of (8) there are at most $U$ public lists, hence $U^2$ proposing pools, and at most $V(1+(U+1)^2)$ public union maps. On a path of at most $3A$ levels record at most $w$ separator indices per level, their children (including public map choices), and the rounded cuts. Allow $128A$ bits per separator vertex for these data for large $q$. At most $1+6w$ new vertices are exposed per level. To reconstruct the **chosen group** at every proper ancestor one only needs to know which exposed vertices stay in the chosen component. For each exposed occurrence record its first departure level, including immediate departure. Components are nested. Earlier groups are recovered by keeping the rows whose earliest exposed vertex stays, after exits and bands. Record the size of the chosen component at each step to set its weight, using the common remaining-level bound $D$ decreased by one each time. Then the new pins identify its chosen subpool. At the **last** split record the partition of surviving exposed vertices into components by representative index and the size of each represented component. Empty groups need no data. This determines the entire map tested there, including all the canonically removed slices. Thus the partition of all unexposed vertices is never part of the description. Even charging $16A$ bits per exposed occurrence for departures, final grouping and sizes, the log count including (1) at the root is below $8192 w A^2<p/2$. This proves (8).

Declare public all nonterminals with $\mu_v\le q^{\gamma k}$. The root has price one. For nonnegative parameters, $V\le q^{\lambda k}$ and $2\lambda+\gamma+\tau<a-3$, take $w=\lfloor q^\tau\rfloor$ and the corresponding $p$. With success mass $>2^{-p/2}$ the left side of (8) is at most $c^D V(V+1)q^{\gamma k}$, too small. Thus **on one successful column in one interval** the graph with the start adjoined has no such decomposition. Its treewidth is at least $w$, and the private vertices there are distinct high-price slots. As a concrete superpolynomial consequence, suppose on $s$ private vertices every visited graph including its start admits recursive separators of size at most $C\,2^{\sqrt{\log(s+2)}}$ for fixed $C$. For fixed $\tau>0$ in the strict range we obtain
\[
                        s+2>2^{(\tau\log q-\log C)^2}
\]
for large $q$ (integer width exceeds $\lfloor q^\tau\rfloor$). The same reasoning beats every polynomial for any fixed subpolynomial separator profile. With arbitrary graphs a polynomial-size interval of large treewidth remains possible. This count concerns vertices in the chosen schedule. Replicated usages of a dictionary member need not be distinct members.

### The uniform touching test

For comparison take $z=1$, $r=2^{32}a(t+1)q^2H<m$. If on each visit at most $t$ names touch all the private wedges, **success mass $>2^{-p/2}$** implies
\[
                 \sum_{v\ {\rm public}} 2(l_v+1)\mu_v
                                >\tfrac14(m/r)^k.                    \tag{9}
\]
Indeed use the public lists as before with the displayed weights. For each proposing pool guess the names and cuts in at most $(1+4V(U+1))^t$ ways. Each touched wedge is a single prefix on a fixed subset, with an arbitrary order if both sides are fixed. Sweep all candidate private lists locally with fresh common marks, then a full list for the start. An untouchable inactive slot can have empty target. Exits use earlier public maps. Each active local proposal has at most five covering maps, and the local output covers more than half the starting pool. Equation (1) applies to both. Under failure of (9), for each public proposal and name advice allow $V+1$ slots with at most $U$ pools and $U+1$ prefix choices each, plus the public unions counted above. Counting ordered bundles of at most five maps and a pool gives log count at most $256(t+5)A<p/2$. Thus (9) improves the $H^2$ loss in the old spread choice to $H$. In particular $2\lambda+\gamma+\tau<a-2$ still forces more than $q^\tau$ names to touch the high wedges somewhere and more than $q^\tau/2$ disjoint name-pairs by maximal matching. This last conclusion uses the parameters of (9).

### A sharp barrier for (1) with local name advice

Specify the scope of the barrier. One wants to exclude **uniformly** even a single rainbow pool with a valid map of coverage $1/64$, when the pool and map are fixed functions of a short history and $t$ name/cut choices. Allow $\log V=\Theta(qH)$ as in the short-proof regime. For $r$ a fixed positive fraction of $m$ below $m$, (1) rules this out off a small exception for sufficiently small constant times $m/(q^2H)$ choices, with the other history costing $O(A)$ bits. We now exhibit the reverse direction at a larger constant. This concerns a test that uses only advice length, spread and map validity. It does not give a short routing or realize arbitrary decoded maps as the outputs of a small proof.

Choose one cell of each of the first $q-1$ positions with respective colors $1,\ldots,q-1$. This is possible except with probability at most $(q-1)(1-1/q)^m$, and recording the pins $Q$ costs at most $A$ bits. Equivalently include all these fixed pools in the test menu. Leave the last two positions completely free. This pool is $m$-spread, even for two-cell patterns. In position $q$ partition the cells into blocks of $q$ cells. Call a block clean if it has no cell of color $q$. Events are independent with probability $(1-1/q)^q\ge1/4$. With probability tending to one, at least $1/8$ of the blocks are clean, by the variance bound for their count.

Group consecutive blocks in groups of $B=q\log q$ blocks, allowing a short last group. For each group provide a name for each subset of its blocks. The comparison is the sum of the corresponding selectors at least one. Thus on the pool its cut selects precisely those blocks. Fix one such name per group to specify the clean subset. There are
\[
      t=\left\lceil m/(qB)\right\rceil,\qquad V_{\rm menu}\le t\,2^B.
\]
A smaller fixed constant in $B$ fits any fixed positive coefficient in the $\log V=\Theta(qH)$ allowance. Every group choice is read locally. Take the union of the indicated slices and label each covered row by $Q$ together with its selected cell in position $q$. On the indicated high-probability event the pins are rainbow and **all** labels collide, with coverage at least $1/8$. The collision is the selected cell with exactly one core cell of its color, a real failed two-position input. This gives the scale $\Theta(m/(q^2H))$ for the test, matching (9) up to constants and improving on the older sufficient cap $m/(q^2H^2)$. The map can use any of $q-1$ collision partners, as can a pool label. Demanding a fixed pair in advance is a different test.

**Two hostile variants.**

1. Even the names can be fixed if one records their **global exact cuts**. For each group let $d_i$ count color-$q$ cells in block $i$. Except with probability $o(1)$ every group has $\sum d_i\le2B$. Indeed $\mathbb E 2^{\sum d_i}\le(1+1/q)^{qB}\le e^B$ and there are polynomially many groups. The number of nonnegative count vectors with this bound is at most $\binom{3B}{B}<2^{3B}$. There exist integer weights in $[1,2^{6B+2}]$ whose dot product is injective on these vectors. For a pair of distinct vectors fix all random weights but one differing coordinate, so the collision probability is at most $2^{-6B-2}$, then sum over pairs. The dot product is an affine column score on the color indicators and is below $U$ in the stated range. Compare with the row rank in base $m$ (affine in the selectors), taking the strict prefix of ranks below this score. Its length decodes the counts, hence the map. This version needs the global length. A length on the two-free-coordinate pool alone has at most $m^2+1$ values.
2. Suppose one insists that each covered row already designate **two particular cells** as its collision, fixed by the advice. Conditional on rainbow core colors, at least one cell of every potentially valid pair is outside the core. Greedily select pairs with disjoint noncore cells. Each selection removes at most $2|P|/r$ rows by the marginal spread bound, so coverage $\alpha$ gives at least $\alpha r/2$ independent equality tests, each of probability $1/q$. This improves the exponent to $\Omega(r\log q)$ but still yields a polynomial advice ceiling. Indeed on the very same pool use groups of $q$ **cells**, one name per color string on that group (a name index can specify any of $q^q$ strings, for example by distinct cuts on the full row order). With $\lceil m/q\rceil$ chosen indices record the position-$q$ colors. On every row where this color is not $q$, label the pair consisting of that cell and the corresponding core cell. With high probability coverage exceeds $1/2$. The color itself is specified too. This matches the order of the stronger information bound when $\log V=\Theta(qH)$. Here the index is advice, with no claim that a local restricted cut by itself encodes the string.

Thus removing a global log loss or appealing solely to the two cells of a terminal cannot by itself get a superpolynomial charge in these uniform tests. A stronger argument would need to constrain **how** attainable maps are assembled across the large-width intervals, or to bound reuse for arbitrary learned-binary derivations. The known logical closure from two simultaneous trials supplies neither property.

## Reproduction and limits of the finite audit

The local gauge reported `rcp` open and `scc_trial` excluded by 53N. The ordinary UP guard search with `tools/peel` on 53N (7) gave two guards, e.g. signs 1 and 3. The `peak.py` projection of $2\lambda+\gamma+\tau\le14$, $\gamma,\tau\ge1$ gave $\lambda=6$ at the boundary, with dual weights $(1/2,1/2,1/2)$. Equation (9) needs strict slack. An exploratory SAT search helped find (6). Neither the lower bound on signs nor the verification of the upper witness depends on trusting the search. I did not exhaust the secondary optimization over word counts at six signs.

From the repository root run

~~~sh
cd rhofloor/sketches/blueprints/seam_54n_amortized_two_literal_trials_and_superpoly_matching_rcp
taskset -c 7 python3 probe_seam54n.py
taskset -c 7 python3 -O probe_seam54n.py
taskset -c 7 python3 -OO -W error probe_seam54n.py
~~~

The standalone probe uses integer truth masks, exact fractions and explicit exceptions. It reuses the 53N sweep regression, proof checker conventions and mask fixtures. The finite checks have the following scope.

* A ten-vertex graph with sharing exercises removal and inherited entrances. The pairs count splits by separator size. The next entry counts slices on 28 prefixes of the ternary three-coordinate grid. The depths are for chains, binary trees and stars of sizes 7, 64 and 511. The sweep tuple reproduces the earlier whole-slice failure, corrected failures, common marks and number of local checks. The 54 budgets use three powers of two, two values of $a$, three widths and all three ledgers. The Strahler histogram checks all 729 multiplicity patterns on four ordered vertices, with up to two parallel edges per ordered pair. It checks uniqueness of the path encoding for every endpoint. These are checks of arithmetic and invariants, without enumerating large random columns.
* The closed tuple gives lines, distinct extracted words, compatible candidates, impossible candidates, individual failures and failure incidences. The six-sign proof checks all line names, all dependencies, full-cube entailment and an empty last line. Separate witnesses exercise transitivity, directional shortening through repeated batches, equivalence, long substitutions, ordinary and trial UP, permanent units, binary decisions, two successive satisfiable imports before conflict, failed-literal restart and pair timing. In particular the arity tests cap available substitutions at two and three, since a redundant superset can conceal loss of a shorter rule.
* The layer tuples give new pair counts followed by the number of failing single trials at the end, then unfolded lemma nodes and centroid depth. These check the guarded implications, payload cuts and empty conclusion on the projected live cubes and replay the citation tree by truth masks. The arbitrary-length switch and flag saturation argument is analytic.
* The SP control checks all leaf prefixes partition the eight valuations, each store is inherited, each proper subword has a witness, and 405 exact slack identities hold. The mask controls test 30,720 raw cases including nonmonotone strings and 915,712 product cases in the independent-product diagnostic of 53N. The two orientations have separate checks and minimum nontrivial non-thin sizes 7 and 14. The advice fixture decodes nine count vectors from all sixteen two-block binary columns, seven having a clean block. Its tiny integer weights are a finite example.
* All 33 mutations act on constructions, instructions, propagation, cuts, maps, or membership tests before the relevant checks. The rejection labels must match. No census field is edited to simulate a failure.

All three runs exited zero with empty stderr. Their stdout files compared byte for byte at 349 bytes, SHA-256 `2d896874e2d7d26bb5fef48b2107576d10a6b0d6e1f714d7a001ac979fb21d27`.

~~~text
separator ([(1, 6), (2, 1)], 19) depths (3, 3, 2, 7, 6, 2, 9, 9, 2)
sweeps (9, 7, 3, 75) budgets 54
Strahler [(0, 80), (1, 388), (2, 234), (3, 27)]
closed (57, 53, 309736, 16, 26, 26) pair gains 37
layers ((3, 4), (11, 4)) ((3, 3, 4), (15, 4))
SP (13, 7, 405) masks 30720
product (915712, [7, 14])
advice (9, 7)
distinct rejections 33
PASS seam 54N
~~~
