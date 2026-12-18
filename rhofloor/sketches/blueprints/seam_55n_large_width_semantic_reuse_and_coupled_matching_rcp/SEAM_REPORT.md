# Seam 55N · Splitting on unions of entrances and conditioning matching witnesses

Stage 1, base `9323d34`. [Standalone probe](probe_seam55n.py). The starting points are [54N, loops 1–3 and 5–6](../seam_54n_amortized_two_literal_trials_and_superpoly_matching_rcp/SEAM_REPORT.md), [53N, loops 2–5](../seam_53n_congruence_closure_replay_and_matching_charge_dag_rcp/SEAM_REPORT.md) and [52N, loops 1 and 4](../seam_52n_erasure_replay_ternary_merges_semantic_width2_dag_rcp/SEAM_REPORT.md). Logs are binary.

## Findings

Let $q$ be a sufficiently large power of two, $k=q+1$, $m=q^a$ for fixed integer $a\ge16$, $H=1+\log q$. The search is the pointer–color contradiction below. Comparisons have unrestricted coefficients.

* **One union per split.** Order the lemmas premises first. Bisect repeatedly. For each left half take the union of the slices of **all** its entrances from later lemmas, including entrances inherited from outside the parent. If these families of unions, each varying over columns, have VC dimension at most $q^\beta$, the total local length $N$ of the proof, counting each lemma's script **once**, satisfies
  \[
                   N>q^{(a-3-\beta-\epsilon)k}.                     \tag{A}
  \]
  Here $0\le\beta<a-3$ and $0<\epsilon<a-3-\beta$ are fixed. There is no bound on the number of pair rounds, separator sizes, path multiplicities, Horton–Strahler numbers or treewidth inside scripts. This is a sufficient test on the particular unions. It works also with whole blocks of arbitrary sharing and their own local advice. Loop 3 gives a syntactic version with many unrelated dense batches. For the original binary Boolean-semantic DAG $R(\mathrm{CP})$ and stored-context DAG SP, $L$ replaces $N$ under the indicated test. The proof works even for wider stores with a common LP certificate per leaf.
* **Conditioning an entire matching.** Fix $\lambda,\beta\ge0,\ \gamma>0$ with $2\lambda+2\gamma+\beta<a-3$. In any simultaneous pair routing on all columns with $V\le q^{\lambda k}$ slots, declare the root and all vertices of demand price $\le T=\lfloor q^{\gamma k}\rfloor$ public. In **one** interval from a public vertex up to the next public exits there must be a complete tree of depth $\lfloor q^{1+\beta}\rfloor$ with $T+1$ children per internal node. Each internal node uses a private vertex. The children witness an induced matching there. **Every column below a child keeps that child's demanded row and both exact cuts.** Each new vertex on the branch has to supply fresh column directions. Even at the bottom, on the columns left over, some bisecting cut must shatter more than $\lfloor q^\beta\rfloor$ rows. The cut can depend on the branch. Loop 5 permits arbitrary advance choices of intermediate sets between arrivals and ambient slices and gives a version robust to sparse changes of the scores.
* Thus (A) and the conditional matching test give exponential bounds for classes with unbounded graph width. In particular the latter forces superpolynomially many high-price vertices under a subpolynomial bound on the depth of such matching trees as a function of their number, with **no separator hypothesis**. Large individual prices, or many such prices witnessed on unrelated columns, fail to supply this structure.
* **Higher arity boundary.** Reusable two-literal trials can stall permanently on a closed, fully saturated width-three semantic proof. Nine live signs, 26 residual words, 117 lines suffice, even importing the whole binary backbone repeatedly inside the two-literal trial. Ordinary resolution of width four solves the residual. This settles the higher-width alternative in the finite question. We do not determine $n_1$ or minimize the six-sign word count.
* **Local attack.** Even a polynomial fixed family of actual affine predicates with binary, Boolean-sound continuations to collision or gate failures realizes the clean-block map on a pinned pool. The price of all those predicates individually is at most one. The missing obligation is how to reach the union from a full start. The simultaneous theorem uses that obligation.

The bounds leave room for polynomial size when there are deep independent matching trees and large simultaneous traces. No unrestricted size bound, general lifting theorem or complexity class separation follows.

## Loop 1 · A pool test that permits private proofs at the leaves

### Search and proof conventions

Require a nonempty set of selected cells in each of $k$ positions of $m$ cells and a nonempty set of colors in $[q]$ at each cell. Encode OR by prefix gates $d=v\vee w$ with clauses $\bar v\vee d,\bar w\vee d,v\vee w\vee\bar d$ and final units. For cells in different positions forbid both selectors and both bits of any common color together. Choosing one selector and one color per position contradicts pigeonhole. Restrict to the one-hot product
\[
 X=[m]^k,\qquad Y=[q]^{km},\qquad U=m^k,\qquad A=akH.
\]
Write $K_x$ for the selected cells. Evaluate gates on their own sides. Only collision clauses fail. By separating the row and column terms, each oriented affine test is $f(x)>b(y)$ after a finite tie adjustment. It selects a prefix of one fixed order at each column. The column score is a sum of functions of individual cell colors, including for the gate bits.

Orient the search toward earlier premises. A state has an ambient set and its children must cover its **whole** slice at a successful column. Terminals for specified collisions can give the two cells on all rows selecting them if their colors are as claimed. Otherwise they have empty slice. Use empty targets also for impossible premises. For semantic lines take the falsity of the disjunction. Boolean soundness gives the cover. The last empty line is a full start. For stored SP start empty, split by complementary tests on the Boolean cube and retain any subset of the old store and the answer. The true store is covered by the successors. A leaf requires infeasibility in the real relaxation using just its store, the input inequalities and boxes. Eliminating variables by pairing bounds, then expanding a final negative constant, gives a nonnegative sum $I+S<0$ of slacks, split between inputs and boxes and the actual store. Where the store holds, $I<0$. Use this whole halfspace as a child, split the sum recursively into halves and follow a negative half to a failed input. Boxes never fail here. Collect coefficients first for polynomial size per leaf. This also works when several different real inequalities give the same Boolean sign. History-dependent infeasibility without a common certificate is outside this convention.

In the calculations allow a reduced alphabet $M=q^b$ with $3+\beta<b\le a$ in place of $m$, keeping $U,A$ as upper bounds. Choose $M$ integral, as for integer $b$. Select $M$ cells per position and fix the other colors outside the product. Initially use $b=a$. Set
\[
 w=\lfloor q^\beta\rfloor,\quad t=\lfloor q^{1+\beta}\rfloor,\quad
 r=2^{42}a^2wq^3H^4,\quad R=\lfloor r/(64H)\rfloor,\quad
 p=\lfloor R/(2048q)\rfloor,\quad c=1+1/(8H).
\]
Then $1<r<M,\ p\ge H$ and $65536w A^2<p/2$ for large $q$. All success statements below work on a set of columns of mass **strictly greater than $2^{-p/2}$** on the product in use. The proof applications work everywhere.

### Fixed tests

A pool $(P,Q)$ has fixed nonempty rows all containing the pins $Q$, $|Q|\le q$. Every nonempty cell pattern $J$ occurs in $K_x\setminus Q$ with probability at most $r^{-|J|}$ for a uniform pool row. A fixed partial map gives labels contained in $K_x$ of size at most $q$. Validity requires every issued label to have a color collision. For coverage at least $1/(64H)$,
\[
 \Pr_Y[Q\text{ rainbow and map valid}]\le 2^{-p}.                     \tag{1}
\]

Here are the details of the 54N retry argument. Given any injective core coloring, prescribe for each labeled row an injection on its other label cells avoiding the colors of the label's core part. A realized prescription refutes validity. A uniformly chosen labeled row gives mass at most $R^{-j}$ to prescriptions containing any $j$ specified cell-color pairs by projection to cells. Incompatible patterns have mass zero.

Maintain fragments with their subprobability masses, starting at those prescriptions. For $\ell=q,q/2,\ldots,1$ each current fragment $F$ has size at most $\ell$. Sample the available pair universe independently at density $\rho=256/R$, obtaining $W$. In a fixed order take the first support member $B\subseteq W\cup F$ and replace $F$ by $T'=B\setminus W\subseteq F$. Drop its mass if $|T'|>\ell/2$. Containment preserves the spread bounds. Every kept fragment together with previously accepted samples and this one contains a prescription. For the discard estimate encode $Z=W\cup T'$. The first support member in $Z$ is still $B$. There are at most $2^\ell$ choices of $T'\subseteq B$, then $W=Z\setminus T'$. Its probability costs a factor at most $\rho^{-|T'|}$ over the probability of sampling $Z$. Fragments containing $T'$ have mass at most $R^{-|T'|}$. The expected discarded mass is at most $2^\ell(\rho R)^{-\ell/2}=8^{-\ell}$.

Accept loss at most $2^{-\ell-1}$, else retry on the old distribution. Failure probability per attempt is at most $2^{-\ell}$. Preallocate $\lceil2p/\ell\rceil$ attempts at each size. Exhaustion probability is at most $H2^{-2p}\le2^{-p}$ and accepted losses sum to at most $1/2$. A surviving empty fragment proves a hit. The union of **all** preallocated samples is product with density at most $(4p+H)256/R\le1/q$. Raise the density to $1/q$ and replace each cell's bits by a uniform color. Given the other cells, the hit probability stays constant or goes from $1-(1-1/q)^j$ to $j/q$. This proves (1). We may therefore use fewer than $2^{p/2}$ fixed tests simultaneously, outside one exception of mass at most $2^{-p/2}$. No independence between tests is required.

### Two ways to issue labels

On a domain with common pins $Q_0$ and weight $u\ge1$ seek subpools with
\[
             Q\supseteq Q_0,\qquad |P|>u r^{k-|Q|}.                  \tag{2}
\]
While a set $S$ has more than $u r^{k-|Q_0|}$ rows, maximize $r^{|J|}|S_J|$ over free extensions, breaking ties in fixed order. Here $S_J$ is the whole slice containing $J$. Full pinning scores at most $r^{k-|Q_0|}$. The empty extension beats that. Comparing the optimum with further extensions proves the pool property and (2) for $Q=Q_0\cup J$. Remove the whole slice and repeat. Every chosen pool is specified just by its pins once the domain and weight are known.

For a moving prefix, delete previous marks, then at each available row $x$ propose pins $Q\subseteq K_x$ if **any** pool in the available prefix through $x$ satisfies (2). Fix choices independently of the column. Mark failures only after the list. More than $u r^{k-|Q_0|}$ failures would give a maximizing slice on the failures, which qualified at its last row. A proposed pool need not contain its proposal row. Once the active proposals are valid, this map covers the prefix outside cumulative marks. Use the first available label to combine maps. The descriptions of full-list outputs and marks use no data about proofs later supplied to justify the labels.

### Uniform treatment of a local calculation

One ordinary sweep instruction has a single failure sign or full target, with at most five earlier covering maps. A slot can also use several fixed lists with a specified prefix union. Use one common marked set, processing lists in order, even unused lists. For an active proposal the entire pool lies in the target and avoids previous marks. The covering maps are valid by induction and cover this pool, so (1) forces its pins to collide. Each list costs one. Empty or terminal maps can be used directly.

A private call to a script of weight $u$ on each proposing pool instead costs $cu$ for its list. Its target contains the pool, and the inner lists use fresh marks and the pool's pins. Their final full list misses at most $u r^{k-|Q|}<|P|/c$ rows. Earlier outer maps remain available because earlier marks were excluded before proposing. Since $1-1/c>1/(64H)$, (1) again validates the proposal. In what follows there is at most one nested private trial in a local script. Successive trials can be arbitrarily numerous. A local computation of total instruction length $s$ including inner instructions and a final full instruction has weight at most $cs$. The same statement with list counts applies to multiple-list slots. We will use this on a domain where every cited external lemma has empty realization or its required points already have valid public maps.

## Loop 2 · A cut can forget the identity of the entrance

A fixed ordered DAG consists of nodes with obligations $A_v$ and pointers to earlier nodes. At each column use retained slices
\[
                      D_v(y)\subseteq R_v(y)\subseteq A_v(y).
\]
For ordinary search $D_v$ contains all arrivals routed by parents from their **full** active ambients, with the whole start demanded. Inactive slices are empty. It is enough to use $R_v=A_v$ on active nodes. One can also use just arrivals. In either case, an ordinary node on $R_v$ is covered by retained children and its direct exits to terminals or protected public maps. For a lemma use its entire word as $R_v$, with pointers to every lemma it cites. Its local calculation must work on any domain inside that word on which all its citations are absent. The start holds on the whole initial domain. The outside children in the invariant below are other nodes of this ordered DAG. Terminal and protected exits are separate. Edges may depend on the column if the fixed order and the stated menus are respected.

### Exact invariant

Bisect the ordered nodes into earlier and later halves down to singletons. A node of $I$ is an entrance if it is the start or has an incoming edge from **any** node outside $I$. Write $E_I(y)$ for their retained union. Enter $I$ on a domain inside $E_I$ on which all retained outside children of nodes of $I$ are absent. At the top this holds. At a split $I=J\cup K$ with $J$ earlier, take
\[
                    P_J=P\cap E_J(y),\qquad P_K=P\setminus E_J(y).    \tag{3}
\]
No edge from $J$ points to $K$. Every outside child of $K$ lying in $J$ is an entrance of $J$. Every entrance of $I$ in $J$ or $K$ stays an entrance there. These three facts give the invariant in both children. In particular the left branch may take rows covered by an internal edge from $K$ even if their inherited entrance was in $K$. At a singleton the word holds and all its earlier citations are absent. Ordinary nodes can only use direct exits there, since any routed internal child would be retained. This avoids guessing either a path to the node or all the children of a high-degree lemma.

For an explicit failure of keeping one inherited start, take vertices $0,\ldots,7$, with children in that order
~~~text
(), (), (0), (0,1), (), (2,4), (3,4), (5,6)
~~~
and slices $\{0\},\{1\},\{0\},\{1\},\{2\},\{0,2\},\{1,2\},\{0,1,2\}$. Vertices without children have direct exits. The first half is connected through 0, and both 2 and 3 enter it. Keeping either one alone loses a row. Ignoring entrances inherited from above a split can lose rows again farther down.

### Cost

Let $D\le3A$ be the depth and let the leaf length bounds $s_i$ include a final full list. Use weight $c^2s_i$ for a leaf and $c$ times the sum of the two child weights for an internal node. A pool satisfying the entrance invariant and (2) for its node's weight must have colliding pins off the common exception. At a leaf the local calculation on that pool yields a fixed valid full-list map of coverage $>1-1/c$. At an internal node partition each set in (3) into subpools with its child's weight, by whole-slice removal. Inductively every issued pin set collides. Together these labels miss at most the sum of child weights times $r^{k-|Q|}$ rows, again giving coverage $>1-1/c$. The map used in (1) at this split is fixed by the one union and the incoming history, regardless of the decisions made farther down. Thus from the full product with empty pins
\[
                      c^{D+2}\sum_i s_i\ \ge\ (M/r)^k .             \tag{4}
\]
This proof also works starting from any qualifying pool. A terminal-only leaf with no ordinary instruction can use a full list covered by its exits.

Suppose for each split the family $\{E_J(y)\}_y$ has VC dimension at most $w$, meaning that no $w+1$ rows have all traces. Then it has at most $\sum_{i=0}^w\binom{U}{i}\le(U+1)^w$ sets. For the first inequality project away one row, counting the union of the two projections and their intersection separately. The intersection has dimension at most $w-1$, giving the binomial recursion. The same cardinality bound directly suffices. The budget also allows an overall log count $O(w A^2)$ with the constants below along a path. For example the families can vary with the ancestors if the conditional menus are specified from that history.

Here and below use at most $U^2$ slots or local instructions before weighting, since larger sizes already give the proof claims. For a fixed tree the path needs at most $3A$ bits. Each of at most $3A$ steps records at most $2wA$ bits of union choice and at most $2A$ bits for the new pins (one of $m$ cells or none at each position, with rounding of the log). The weights are fixed upper bounds. The current pool is reconstructed from these data. At a local script, fix the instruction, list, proposal row or prefix endpoint, and if necessary one outer instruction and outer proposal row for a private call. At most $32A$ bits suffice for these indices, even allowing $U^4$ lists and $(U+1)^4$ representations per slot. The extra choices for the matching version are counted in loop 5. Enumerate every such fixed pool and map including split maps, and bundles of up to five elementary maps for applications of (1). Six independent descriptions and the top test cost less than $65536w A^2$ bits in total log count. This bound never encodes a table of answers at all nodes. In particular successively reusing an earlier lemma in different later scripts does not multiply its weight.

For $b=a$, $c^{3A+2}=2^{O_a(k)}$ and $\log r=(3+\beta)\log q+O_a(\log H)$. This proves (A). The same estimate applies with $b$ in place of $a$ on a restricted product. The union bound here uses fixed local list schedules. An adaptive choice of the instructions that determine earlier marks would require counting those schedules as well. The VC hypothesis concerns a **single union over many slots**, varying with the column. The dual family of all individual comparisons on one column is a different test.

## Loop 3 · Applying the split to long derivations

For a Boolean-semantic inference take all the conclusion's falsity letters together with one true letter from each premise, in every way. The resulting words are impossible by soundness. At an input the falsity word gives a specified failure. For width two these words have length at most four. A lemma bans a word by deriving a contradiction under its letters. Its local instructions may use these original reasons and earlier lemmas. Under unit propagation, the target for forcing $u$ is $\bar u$. Either an antecedent is false (an earlier failure state), or the original banned word holds and the certificate applies. The same cover works for the final clash on the whole domain. Include all requirements erased by fixed facts in the justification. At a singleton of loop 2 each cited word is absent throughout this domain, so a cited reason has an empty certificate there. A single additional literal trial can be discharged privately by loop 1. In particular, an inconsistent binary family admits two simple implication paths between some literal and its opposite in both directions. Otherwise topologically order the strongly connected components and make a literal true if its component is later than its opposite. Contraposition preserves truth on every arc, giving a model. Follow one path privately, learn the opposite unit, and follow the other. Units are doubled. Repeated imports of backbone facts use separate trials against their opposites.

For a simultaneous pair test, fix the proposed pair. Use the immediately residual binary clauses. A contradictory residual supplies such a local calculation. To justify a directed substitution $B\land T'\models W$ from an earlier binary theory, under the letters of $T'$ force each missing letter by a binary contradiction with its opposite. Then invoke $W$ with its erased requirements. An inconsistent antecedent needs just the binary contradiction. One can retain separate nodes for these substitutions through arity four, using their actual edges. With a growing binary theory, chains of substitutions compose to the original reason. Keep permanent values as units. For a general repeated-backbone trial nested inside a longer argument one may store intermediate conditional facts as separate lemmas. Use the actual resulting size and cut test.

With $s$ names, retaining the first proof of each banned singleton or pair and all needed substitutions through length four takes $O((s+1)^4)$ word slots in a monotone derivation of this kind. A simple binary decision or at most four missing letters costs $O(s+1)$ instructions at a slot. For just pair decisions from original reasons and previously proved pairs, $O((s+1)^3)$ total length suffices. More directly, fix the falsity word of each width-two line. The premise selections leave at most two letters per reason and the earlier premise clauses hold, so their conjunction is impossible. This explains why unrestricted pair learning is logically complete here. Applied to $N=O((L+1)^j\operatorname{poly}(q))$ under the union test, (A) gives $L^j>q^{(a-3-\beta-\epsilon)k}$ by reserving half the slack. The power $j$ is independent of the number of rounds. For the original proof graph use its own cuts and one ordinary slot per inference. For SP the private LP search can stay inside its leaf, using one list per comparison and a final full list. If the proof has $L$ vertices then the resulting length is $O((L+1)\operatorname{poly}(q))$. Thus $j=1$ for both direct graph tests. No bound on store length enters the exact unions.

### A version with large blocks

Bisect **consecutive blocks** instead of individual nodes. At the bottom require a single entrance covering the incoming domain, or up to five entries whose retained targets cover it. Every earlier outside child is absent there. Use full-slice search inside the block, ending with a full instruction pointing to the entries. It suffices that after local advice of at most $32w A^2$ bits all internal slots have fixed lists and small representation menus as in loop 2. Count the lists in $s_i$. For instance in a two-comparison block, fixing one side per wedge from at most $t$ names takes at most $2At$ bits for fixed names. Each slot now uses one prefix on a fixed subset. The names can be completely different in the next block. Where the retained sets differ from the ambients, use ambient coverage for internal steps and require all routed outside points to be retained. Entry coverage by the ambients suffices.

One syntactic case has a sequence of blocks linked only to the immediately preceding block's distinguished start. There is one entry per block. For any left half the only entrance is the last block's start, which can use two cuts, or any fixed number with the corresponding constant in the count. With the local touching condition just given, (4) applies to an arbitrary number of blocks each with arbitrarily many pair states. Even the set of touching names **over the sequence** can have linear size. Another case allows arbitrary jumps with a single common fixed order per cut and all entering slices prefixes of that order. Their union costs one endpoint irrespective of their number. Neither case requires bounded separators of the expanded proof.

For a graph check, in a block use $n$ rings of $n$ vertices, $n\ge2$ a power of two. Each vertex above the first ring cites the same position and the next cyclic position one ring lower. A balanced binary join on the last ring gives the start. There are $n^2+n-1$ vertices, $n2^{n-1}$ paths to first-ring vertices in total and root Strahler number $n-1+\log n$ (leaves zero, increment the maximum on a tie). Contract vertical edges on consecutive disjoint pairs of rings. This leaves an $(n/2)\times n$ grid as a subgraph. Each union of a row and a column is connected and all such crosses intersect pairwise. Their bag subtrees in any tree decomposition have a common bag, by rooting the tree and taking a deepest top among pairwise meeting subtrees. That bag needs at least $n/2$ vertices to hit every cross. Contraction preserves a bag bound by identifying endpoints in bags, since their subtrees meet. Balanced recursive separators of size $s$ would give bags of size $\le s(1+\log(n^2+n-1))$ by retaining ancestor separators. Thus even recursive separator size is unbounded. This is a graph compatibility example. For actual covers one can give the rings identical wedges per block and use the same outside continuation at the bottom, or use arbitrary valid internal covers meeting the local condition. It makes no claim that redundant edges must occur in a shortest proof.

**Failure mode.** On row addresses $i$ the intersections $[x=i]\land[y_i=1]$ have a union with every trace, despite each needing one order. Charging the dimension of one wedge for their union would give a false unconditional bound. Loop 5 permits these easy states to be protected separately.

## Loop 4 · A permanent two-literal stall at width three

Here the formula is a separate finite control. Use actual signed atoms of a closed binary Boolean-semantic proof of width at most three. Saturate **before propagation** with every impossible or individually input-failing word of length through five (width plus two). Project permanent facts by erasing true letters and deleting words with a false letter. For the pair learner, close the binary ban theory $B$ by every $T'$ of size at most two with $B\land T'$ inconsistent or forcing one earlier banned word. Use the same substitutions through length five for trials. Try all singletons and all pairs. Under a trial restrict the words and repeatedly import every literal true in all models of the remaining binary subfamily, including units. An inconsistent binary subfamily loses the trial and bans its assumptions. Restart on new bans. This strengthens the immediate residual test of 54N for pairs.

### The words and actual proof

Use two disjoint triples of bits $G_0,G_1$, and three further bits $z$. For a Boolean corner $e$ write $Z_e$ for its three signed letters, $D_e$ for the disjunction of their opposites, and $\pi(e)$ for its parity. Ban
\[
  \{\bar u:u\in G_i\}\quad(i=0,1),\qquad
  \{u\}\cup Z_e\quad(e\in\{0,1\}^3,\ u\in G_{\pi(e)}).             \tag{5}
\]
Both triples must be active (contain a true bit). Every payload corner then fails. No parity predicate is used as an affine sign.

For each group use two clause flags $\bar h_i,\ h_i\vee\bigvee G_i$ on fresh switches. For each guard use a flag $\bar u\vee D_e$. These are 28 flags. Realize each clause $A'\vee B'$ (first two literals in $A'$, possibly empty $B'$) with two input clauses $A'\vee v,\ B'\vee\bar v$ on its own private bit. Each input is one literal-sum inequality. Derive the flag as one inequality from its pair. From the two switch flags derive the OR of its three bits as a three-sign line.

At a corner combine the first two guard flags, then the result with the third. The joint sign on the first $j=2,3$ guards is
\[
                 j\sum_{\ell\in D_e}[\ell]\ \ge\ \sum_{i=1}^j u_i .
\]
On Boolean points it is exactly their conjunction. Use the last joint with the group's OR line to infer $D_e$ as a three-sign line. Resolve neighboring corners on the last bit, then the second and first. This uses 39 raw bits, 109 sign names and $84+2+16+8+7=117$ lines. All are used. Original extraction forces the 56 inputs, the 28 flags and 16 joint signs by propagation. The OR lines give the two initial triples and the last joints with their OR lines give the 24 guards. The payload cuts add no consistent words. The probe checks the individual Boolean inferences, dependencies, name distinctness up to complement and the empty last line.

### Saturation without assuming formal independence of flags

A compatible candidate has $d$ live letters and at most $5-d$ positive paid names. To test failure of one specified input, also require that input. Project the private bits. A single half is free and two halves impose the flag. Even with the extra input, each imposed flag uses at least one named resource. A partial joint or guard can be strengthened to the full joint of the same corner for an impossibility test. Thus it suffices to use subsets of the four switch flags and eight full joints of cardinality at most $5-d$. The strengthening is only for an upper bound on new bans. All the bans in (5) already occur by extraction.

Suppose $p'$ payload bits and $g$ group bits are fixed, with $j=3-p'$, so at most $2+j-g$ resources remain. Absent a fully pinned false group, both switch flags together can require activity in that group and a partial switch condition is freely satisfiable. Make no unforced group active. A forbidden completion needs its own joint and activity of the corresponding group. With $j=3$ or $2$, all eight or four joints respectively would be needed. For $j=3$ this exceeds the budget. For $j=2$ equality requires $g=0$ and leaves no group active. With $j=1$ both parities are needed. Two joints leave at most $1-g$ resources, so both groups cannot be active. With $j=0$ one joint leaves at most $1-g$ resources. The only obstruction is a positively pinned guard of that parity. Hence no additional residual restriction survives. Even the supersets of (5) cannot add a stronger rule. The finite enumeration of all 142,262 compressed tests gives exactly (5). Requiring a further input of a completely untouched split pair cannot itself impose a flag.

### Why repeated import stops

Initially $B$ has no constraints, and directed substitutions only add supersets. Under one or two group pins and no payload pin, no guard becomes binary. A touched OR can force its third bit when both mates are false. Even after that force, payload words still have at least three letters. Under one payload pin alone no word becomes binary. With one group pin as well, a positive pin excludes just one parity of the remaining two-bit completions. Both values of each bit remain possible. A negative pin only shortens the OR, which fixes no bit. With two payload pins the two remaining completions have opposite parities. For either choice of last bit the corresponding group can be all off, with the other group arbitrary, since both original ORs are still ternary. Each individual free bit takes both values in the binary models. This proves permanent stalling. Three static guards are optimal for ordinary propagation on (5). No two suffice by the trials, while fixing the entire payload turns the guards of one group into three opposite units against its OR. The probe finds exactly six pair trials needing a second satisfiable pass and no failures.

In contrast pick any $u\in G_0,v\in G_1$. Take the eight guard clauses using just those two guards. Resolving payload neighbors on the last bit yields four width-four clauses with $\bar u,\bar v$ and two payload literals. Resolve twice more to get $\bar u\vee\bar v$. For fixed $u$ cut these three pairs against the other group's OR to get $\bar u$, then use the first OR. Width four is sufficient and the original guards already have width four. For width two the analogous stall against unrestricted pair reuse is impossible by the premise-selection argument in loop 3. Thus the separation concerns what can be exported by the pair rule.

## Loop 5 · A matching that must survive its own choices

Here is the simultaneous claim with precise quantifiers. Use $V\le U^2$ ordered slots with fixed ambients of at most two comparisons, constants or terminals. At each successful column activate slots including the full root and route every row of each active ambient slice to one of at most five chosen earlier active children, using a containing child for each row. The choices may vary with the column. A vertex's demands $D_v$ are all its incoming pairs over all successful columns, with full demand at the root. For a subset $D$ of the ambient $A_v$ let
\[
 \mu_v(D)=\max\{|F|:F\subseteq D,\ (x,y'),(x',y)\notin A_v
                     \text{ for distinct }(x,y),(x',y')\in F\}.
\]
Failures are measured against the original ambient. Declare a fixed set of nonterminals public including the root. For a public start $v$ use the private nodes visited by following the chosen edges up to the next public or terminal exits, with a fixed ordered list of $l_v$ candidates. Include the start as a final node. Compute **local demands** from the full-slice routes on these edges, even for points which would not arrive along a particular path. Inactive or unvisited private nodes have empty retained sets. Fix any intermediate retained slices as in loop 2 containing these local demands. Use the full ambient of the start when active. On columns with the start inactive take empty sets throughout. Fix a bisection for each start. Everything so far is chosen once over the simultaneous witness.

### What low price buys

The minimum number of fixed orders whose prefixes inside a wedge cover its demands is exactly $\mu_v(D)$. Nesting gives the lower bound. For the upper, orient conflicts of demanded pairs by
\[
 (x,y)\prec(x',y')\quad\Longleftrightarrow\quad
 f_1(x)\le b_1(y'),\quad f_2(x')\le b_2(y).
\]
Strict success at the middle pair gives transitivity. Mutual cross failures have to use opposite coordinates. Color by the length of the longest chain ending at the pair. In one color require each demanded row to precede every failing row at its column. A cycle would lift to a cycle of demands with arcs to a failing row. In a shortest cycle there is no two-cycle and consecutive failures cannot use the same coordinate, by a shortcut through the middle success. Thus coordinates alternate. Compare the thresholds at sources of arcs $0\to1$ and $2\to3$ using the same coordinate. One gets $0\to3$ or $2\to1$, contradicting minimality. Topologically sort within each color and take maximal prefixes inside the ambient. The entire union is determined by the two ambient cuts or inactivity. A demanded singleton needs one list. These orders can be chosen on any **fixed subfamily** of columns with the price there.

### The conditional requirement

Set $T=\lfloor q^{\gamma k}\rfloor$ for fixed $\gamma>0$. In the main version take the actual column score vectors $b_{v,1},b_{v,2}$ modulo constants on the product. One may first subtract from each a fixed correction $e_{v,i}$ with at most $T$ possible values on this product. Denote the resulting vectors by $g_{v,i}$. They are functions on columns modulo constants. For a subspace $S$ call a private wedge eligible if
\[
 g_{v,1},g_{v,2}\notin S,\qquad
           g_{v,2}-\rho g_{v,1}\notin S\quad\text{for every }\rho>0 . \tag{6}
\]
Only wedges are eligible. Start with $S=0$. All choices of corrections must precede the construction. One may also ignore (6) for a weaker conclusion.

For a fixed public interval and current nonempty column set $C$, impose the following requirement at depth $d$.

1. On $C$ some left entrance union in (3) has VC dimension **greater than $w$**. This is required even for $d=0$.
2. For $d>0$ there is one eligible private slot $j$ with $T+1$ symbols. A symbol is a row $x$ demanded locally at $j$ and the two exact ambient cuts $(h_1,h_2)$ there, occurring together on a column of $C$. For every pair of symbols each row fails the other's ambient cuts. For each symbol keep exactly the columns of $C$ carrying it, enlarge $S$ by both $g_{j,i}$, and require depth $d-1$ there.

Every column surviving to a leaf visits all the indicated slots in this one interval. Those slots need not lie on one directed path of the proof. The fibers at any branching are disjoint, since a row demanded at a column must be inside its ambient. The definition uses full fibers of a symbol, so any choice of a descendant column preserves all earlier witnesses. Passing to a larger $C$ preserves existence by induction. Along a path each step increases dimension by at least one. With zero corrections the signed names of distinct steps are disjoint when names have fixed score vectors up to sign and constants. If the same Boolean function is written with unrelated scores, keep the actual score names for that assertion. Even then a repeated Boolean cut or its complement is constant as a **slice** on a fiber, leaving at most one moving comparison at any wedge sharing it. Such a wedge cannot witness two conflicts.

Let $P_*$ be the maximum of $T$ and the number of joint offset values $(e_{j,1}(y),e_{j,2}(y))$ at any one private wedge, over the product in use. Thus $P_*\le T^2$ and $P_*=T$ with zero corrections.

**Theorem.** If no interval has depth $t$, then, with the success mass of loop 1,
\[
       \sum_{v\ {\rm public}}  4c^{3A+2}(l_v+1) P_*\,\mu_v(D_v)
                        > \tfrac14(M/r)^k .                          \tag{7}
\]

### Proof by partitioning the columns

For this proof fix an interval. We show that failure at depth $t$ lets us divide columns into at most $(2+V U(U+1)^2)^{t+1}$ classes. In each, either every cut has VC dimension at most $w$, or one common subspace of dimension at most $2t$ makes every **eligible** private vertex have local price at most $T$ there.

More generally suppose the depth-$d$ condition fails on $C$ with current span $S$. Stop immediately if all cuts have small dimension, necessarily so at $d=0$. Otherwise consider every eligible symbol (including the slot index) whose fiber fails depth $d-1$ with its enlarged span. Remove the union of these fibers, assigning overlaps to the first fiber in fixed order. Each nonempty assigned part still fails the smaller condition by monotonicity. Recurse on these parts. On the leftover columns an eligible matching of size $T+1$ would supply $T+1$ symbols, each having passed the smaller condition on its **original fiber in $C$**. The cut condition at $C$ held. Thus the parent would pass, impossible. Stop on the leftover with all eligible prices small. This proves the count, since each descent names one slot, one row and two cuts. The test selects the bad fibers collectively. Pruning a single representative column of a matching would give no such bound.

### Sweeping a class

Small dimension uses loop 2 directly on the start and the private candidate slots, padded by inactive empties. Each singleton can use just the protected exits on its domain. The split rule includes all incoming edges, even jumps past several levels. For the other kind of class use the price lemma on each eligible vertex with its local demands restricted to this class. This gives at most $T$ lists per such vertex regardless of the prices elsewhere.

For ineligible wedges take coordinates $z$ for evaluations of a fixed basis of $S$. Absorb constants in the row scores. If $g_1$ lies in $S$, fix the truth of the first test on all rows for each possible offset by the signs of the comparisons $f_1(x)-e_1>g_1(z)$. This leaves one order on a fixed subset per offset. The case $g_2\in S$ is symmetric. Otherwise write $g_2=\rho g_1+l(z)$ with $\rho>0$. For a joint offset pair sort by decreasing
\[
          \min\{ f_1(x)-e_1,\ (f_2(x)-e_2-l(z))/\rho\}.
\]
A strict cut at $g_1(y)$ is exact. The order with fixed tie breaking is determined by the signs of all cross comparisons between the two entries over all row pairs. Across all private wedges use at most $2V P_* U^2$ affine hyperplanes. In dimension $D'\le2t$ their sign patterns including ties number at most $(1+4V P_* U^2)^{D'}$. Indeed a new hyperplane can split each affected relatively open face into at most three parts, with intersections giving distinct faces on the hyperplane. This gives the recursion with two times the lower-dimensional count and hence $\sum_i2^i\binom{n}{i}$ for $n$ hyperplanes. Omit constants. Each class and sign pattern now fixes at most $P_*$ lists per private slot. Each actual union is determined by two cuts and inactivity for the price lemma, or an offset index and a prefix in the affine case. Use one list for a single comparison.

Within the class sweep private slots in order with fresh marks and finish with a full list for the start. At each instruction the covered prefix lies inside the active ambient. The original full-slice route retains any private child point by the local price construction or exact representation. The class may have been selected using all of the routes. Once it is fixed the lists and marks can be enumerated before (1). No column-by-column reordering is free.

### Protecting public exits and counting

Suppose (7) fails. Use the price orders on all public vertices, in their common schedule, with marks shared across all those lists. Give each list at $v$ weight $4c^{3A+2}(l_v+1)P_*$. At an active proposal its whole pool is inside the start ambient and omits all previous public marks. Use the selected interval class there. In the small-dimension case the weight more than pays (4) with one full list per singleton. In the other case at most $(l_v+1)P_*$ local lists leave less than a quarter of that pool uncovered. In either case (1) forces the proposed pins to collide. In fact all exits to earlier public slots are safe throughout this local proof. A routed row is retained by the simultaneous public price orders, even if the parent row was outside the actual incoming demand. Earlier marks are absent on the initial pool and remain absent on all subsets. Terminals have their original two-cell maps. This proves validity inductively through the public schedule. At the full root at most $M^k/4$ rows have been marked, contradicting (1) with empty pins.

For details of the count, under the negation the root alone gives $P_*\le U$ and the public lists total at most $U$. There are at most $U^2$ public proposals and $V(1+(U+1)^2)$ basic public unions, each fixed by the actual cut indices or inactivity. Per start the class count costs at most $8(t+1)A$ bits and a sign cell at most $16t A$ bits for large $q$. A private slot has at most $U$ lists with at most $U+1$ prefixes each, or a canonical public-style union. The start and private candidates number at most $V+1$. Even allowing $32(t+1)A$ bits for the class and arrangement, $32w A^2$ bits of extra local advice, the path and indices of loop 2 and $32A$ additional bits for the initial public proposal and exits per elementary object, the total for six descriptions is below $65536wA^2$. Here $t\le2wq$. Include all choices locally at **each** proposing pool. There is no product of the class counts of all public starts. This completes the proof of (7).

### Consequences and thinning

Take $P_*=T$, declare every vertex of global price at most $T$ public, and assume $V\le q^{\lambda k}$. The root price is one. For
\[
                        2\lambda+2\gamma+\beta<b-3                 \tag{8}
\]
the sum in (7) is at most $4c^{3A+2}V(V+1)T^2$, too small. Thus one interval passes the depth-$t$ requirement. The same implication works with fewer public lists, using their actual charge. For example with just the root public and $P_*=T$ the sufficient inequality is $\lambda+\gamma+\beta<b-3$. Selection of the public set can use the full unthinned demands when one subsequently restricts the product. Prices only decrease upon restriction, and private slots still had the indicated global price.

With zero corrections the span and price conclusions hold simultaneously. A collection of $t$ unrelated matched vertices need not even pass depth two. For example, let every wedge test the same equality $x_1=y_1$ on a large alphabet with all equalities demanded. One fiber fixes the common cut everywhere. Conversely independent coordinate equalities with one fixed representative row per coordinate value have a complete tree, by choosing successive free coordinates. On a binary three-coordinate product demand instead only the row equal to the entire column at each vertex. All three individual prices stay two but each symbol now fixes the whole column. The matching part of the depth falls from three to one. These controls concern the matching condition alone, with the cut condition suppressed. They explain the importance of the actual demand quantifier.

If for $s$ distinct private vertices the depth of the matching part alone is bounded by $C2^{\sqrt{\log(s+2)}}$, (8) forces $s+2\ge2^{(\log(t/C))^2}$ for large $q$. Any fixed subpolynomial depth profile forces superpolynomial $s$ by the same comparison. Equivalently the size consequence rules out a polynomial family with such a profile at fixed $\gamma,\beta$ satisfying (8) at $\lambda=0$ with strict slack. The tree has at least $(T+1)^t$ distinct column leaves. A private vertex can recur in incomparable branches. Counting all internal nodes as distinct proof vertices would be unjustified.

There is a version allowing **one prescribed sparse change per score** before testing the span. Suppose the original problem has all-column success. In each slot designate two additive corrections whose combined support has at most $m/q^{b-1+\eta}$ cells. Use constants $0<\sigma<\gamma$, $\eta>0$ with $\lambda<\sigma\eta$ and (8). Retain independently a uniform $M$-subset of cells per position. A given set of $j=\lfloor\sigma k\rfloor$ cells survives with probability at most $(M/m)^j$, by sampling without replacement. The chance a fixed combined support retains at least $j$ cells is at most
\[
           \binom{\lfloor m/q^{b-1+\eta}\rfloor}{j}(M/m)^j
                       \le (3q^{1-\eta}/j)^j .
\]
For instance $j!\ge(j/3)^j$ follows by summing the lower integral bound for $\log j!$. The logarithm of the last bound is $(-\sigma\eta+o(1))k\log q$. A union bound over $V$ leaves a good restriction. Fix all outside colors. The joint offsets take at most $q^j\le T$ values. Apply (8) on this restricted product with the projected corrected scores. Dependence modulo earlier vectors before projection would persist afterwards. Thus even the original corrected vectors satisfy the necessary independence along that tree. The choices of corrections are fixed globally, with no union bound over an exponential set of branch-dependent sparse decompositions.

For example $a=16,b=8,\beta=1,\gamma=1,\sigma=1/4,\eta=2,\lambda=1/8$ work. Corrections on $q^7$ cells per slot are allowed, covering the local $q^2\log q$-cell count encodings of 54N. In particular a family built only from those corrections plus directions spanning dimension $<t$ fails the test, even if it has a large number of different names, arbitrarily complicated merges and huge individual prices. More generally the proof rules out any fixed common subspace of dimension $<t$ containing one corrected side per wedge, since each eligible step adjoining both sides would then increase the dimension captured from that subspace by at least one. The same reasoning works if a nonzero positive-ratio difference lies there, with a zero difference already ineligible.

## Loop 6 · A polynomial assembly of the local obstruction

The earlier pool test considers any valid map on a sufficiently large part of **one** rainbow pool. Does requiring genuine subproofs to the input axioms repair it? Even fixed binary affine assembly of the pieces permits the following attack.

Pin one cell in each of the first $q-1$ positions, specifying respective colors $1,\ldots,q-1$. Leave the last two positions entirely free. Conditional on these core colors the column law on the other cells is unchanged. The conditioning has mass $q^{-(q-1)}$, greater than $2^{-p/2}$ at the parameters of loop 1. Partition position $q$ into blocks of $q$ cells. Clean means no cell of color $q$. Independently each block is clean with probability $(1-1/q)^q\ge1/4$ (the function increases from $q=2$, by differentiating its log). With probability tending to one at least $1/8$ of the blocks are clean by the variance bound. For each such block label every row selecting a cell there by $Q$ together with that cell. The pins are rainbow, there is a collision in every label and the pool is $m$-spread.

Here are **fixed Boolean-cube continuations** for that exact collection of entries. Denote the selected bit of a cell $j$ by $s_j$, its color bits by $z_{j,i}$, and its prefix ORs by $d_{j,i}$ with $d_{j,1}=z_{j,1}$. For a block $B$ let $F_B$ be the sum of the violations of these individual bit conditions.

* The core selectors and specified core color indicators equal one.
* For every $j\in B$, $z_{j,q}=0$ and $d_{j,q}=1$.

For a nonempty subinterval $S\subseteq B$ use one comparison
\[
                         \sum_{j\in S}s_j-qF_B\ge1.                 \tag{9}
\]
This implies every condition and some selected bit on the entire Boolean cube. Bisect $S$, using (9) on its halves. At a singleton $j$ retain the core conditions, $s_j=1,\ d_{j,q}=1,\ z_{j,q}=0$. This is a conjunction of bit values and hence one comparison. More generally with core and selector retained and $d_{j,i}=1$ for $i<q$, split to the actual collision with core cell $i$ if $z_{j,i}=1$, or retain also $z_{j,i}=0$. From this latter state, including the initial $i=q$ case, go to $d_{j,i-1}=1$ retaining core and selector or to the failure of $d_{j,i-1}\vee z_{j,i}\vee\bar d_{j,i}$. At $i=1$ use the collision directly. Each inclusion is binary or unary and valid even for inconsistent gate assignments. Negating the state comparisons gives semantic inferences with original input axioms at the ends. Across all blocks the cost is $O(mq)$ for these entries and their continuations. The proof makes no use of a private solver for an arbitrary color-index comparison.

On the pinned crossing the union of the block entries is exactly the desired clean subset, one activation bit per block. One may still group $B'=q\log q$ blocks per name, choosing a selector-sum indicator for each subset to describe that union. This uses $\lceil m/(q B')\rceil$ choices out of at most $\lceil m/(q B')\rceil 2^{B'}$ names. Only the optional description menu uses exponentially many names. Even without those names the union of the polynomially many fixed entries varies over **every** subset of the blocks, shattering $m/q$ representative rows. Each entry itself has one order. Thus a small VC bound on entrance unions does not follow just from having genuine binary continuations.

The entries leave rows with a selected cell of the missing color uncovered, and outside the pinned pool there is no full start either. On the actual full search even allowing all the cheap entries as public exits, loop 5 would still force the conditional matching tree elsewhere in a short proof. High prices obtained just by coding sparse count vectors can be removed by the thinning test. This is the distinction between a local assembly and a simultaneous closed assembly. Independent dense directions can still supply polynomial-depth trees, and the true entrance unions in an arbitrary proof can have large dimension. Closing either possibility uniformly, or obtaining a stronger charge than the number of levels on one branch, remains open here.


## Reproduction and scope of the audit

The five local gauge lookups marked `rcp` open, `sp` covered at storage two, and `trial6`, `local_adv` and `scc_trial` excluded in their respective old forms. This checkout of `tools/recall` rejected the `query` subcommand. Using `ask` with the same words recovered the 54N audit. During discovery `tools/peel` gave two ordinary guards on the six-sign system of 54N and three on (5). For the diagonal and off-diagonal laws on two bits, `tools/margins` gave exact error zero at equal prior, witnessed by the two disjoint pairs of records with identical one-coordinate marginals. The probe verifies this certificate. `tools/peak.py` put the boundary of $2\lambda+2\gamma+\beta\le13$, $\gamma,\beta\ge1$ at $\lambda=5$ with dual $(1/2,1,1/2)$. Pricing only one $\gamma$ as a comparison gives $11/2$ with dual $(1/2,1/2,1/2)$. The simultaneous conclusion (8) uses the first calculation with **strict** slack.

From this directory run
~~~sh
taskset -c 7 python3 probe_seam55n.py
taskset -c 7 python3 -O probe_seam55n.py
taskset -c 7 python3 -OO -W error probe_seam55n.py
~~~

All three runs exited zero with empty stderr and byte-identical stdout, **516 bytes**, SHA-256 `495fb8c9e732038d588d1971d372f7e5fd411dd58be696ff07058e361c397e74`.

~~~text
pools 46 sweeps (8, 7, 12, 12) entrances (0, 1, 4) grid (71, 10, 1024)
backbones 8 layers (((20, 3), 4), 36059) (((26, 3), (20, 3), 4), 250695)
width3 (117, 109, 126, 142262, 26, [((1, 1), 18), ((2, 1), 138), ((2, 2), 6)])
SP (13, 7, 405) orders (572, 50) VC [(0, 8), (1, 116), (2, 130), (3, 1)]
wedges [(0, 1), (1, 255), (2, 640), (3, 128)] fibers (1, 1024, [(0, 8), (1, 92), (2, 154), (3, 1)], [(-1, 124), (0, 130), (1, 1)])
blocks (2400, [(0, 9), (8, 6), (16, 1)]) budgets 24
distinct rejections 30
PASS seam 55N
~~~

* Pools count whole slices on 28 prefixes of a ternary three-coordinate box at three weights. The nested sweep checks three orders, reporting first marks, additional marks, private calls and issued inner labels for one order. The entrance tuple gives the three exit indices of the connected counterexample. The grid tuple gives vertices, rank and paths at $n=8$, checking disjoint connected branch sets and all required minor edges.
* The signed chains use both signs of the seed and both imported literals independently. The layers reproduce the three sequences of two-bit OR blocks in 54N through heights one and two. There are three initial ORs. Each bit of a block implies the next OR, and the last blocks forbid respectively $\{11,00\},\{10\},\{01\}$ on two payload bits under either active gate. Only sequences with touched blocks can advance past the required depths in the local argument. In particular, with two gate assumptions at an open stage, at most two sequences need active **last** blocks. Each open stage reports the number of feasible minimal directed triples and new pairs, followed by the terminal failing singles and total feasible antecedents through arity four over all stages. Every literal support is recomputed by binary models. The residual model masks are compared exactly and a live witness decoded for every nonempty mask.
* Width three reports lines, names, extracted distinct words, compressed saturation tests, surviving words and a histogram by trial size and number of passes. The split-input check uses both cofactors and existential projection onto the eleven base bits. All other inferences use their full base masks. The probe checks every cross exclusion and the subsequent resolution through the empty clause.
* The SP regression uses bans $1\bar2,2\bar3,3\bar1,123,\bar1\bar2\bar3$ with two complementary private-bit extensions of each opposite clause. It checks the actual store against every assignment at every visit, the chosen edge, inheritance, all leaf identities and proper-substore half-integral witnesses. For opposite-literal sum $u$ the two input slacks sum to $2u-1$, canceled to $-1$ by twice the store slack $-u$ on 405 half-grid cases. The order test checks 572 exact affine choices including ties, and the VC test checks all 255 nonempty column families on three addresses.
* The wedge test compares induced matching to actual prefix cover for every subdemand on three rows and nine columns. The first fiber control uses whole-column representatives, then the second uses one representative per coordinate value. The last histogram adds a cut reporting the three address bits, with required dimension above one. Value $-1$ means failure even at depth zero. The recursive class partition is checked for coverage and disjointness.
* The block test audits raw violation counts and all selector patterns in (9) at $q=4$, with a separate check of all raw continuations on the relevant bits. At $q=2$ the exact count code $d_0+3d_1$ recovers both block counts. The histogram gives decoded coverage on all sixteen columns and all sixteen rows of the two-free-position box. The 24 ledgers test sample density, description and depth slack, and the sparse example at three powers of two with two choices each of $a,b,\beta$.
* Thirty deliberate changes are made before the corresponding checks. Each must raise its own expected error. These include losing one inherited entrance, reversing supports, dropping negative imports, allowing the current batch into its own residual, losing a symbol's demand on a fiber, and changing store, dictionary, affine penalty or decoded coverage. They test specific failure modes. The asymptotic conclusions rely on the arguments above.
