# Mining past the RL crust · Round 51B

**Recommendation. Give the next agent a way to submit a small mathematical object before it chooses a proof technique.** Return one independently checkable witness and the cost of making it useful. On this map I would deploy two tools, in this order.

| Rank | Trigger in a hunt | What came back in the trials |
|---|---|---|
| **1. Search for indistinguishable inputs** · [margins.py](margins.py), built | Two separately observed histograms should constrain an answer. | A circulation turns the 50I and 50W questions into the same optimization. A chain cover from the geometry of 49N prices missing information in 50I and recovers precisely 50F's translation dimension. |
| **2. Search for a replay and its minimum guards** · [peel.py](peel.py), built | Local exclusions should compose into a contradiction, but some have too many arguments. | Erasure decoding gives an alternative to the two-sign test in 50N. Reversing the deductions preserves the sweep budget even for genuine ternary merges under an explicit hypothesis. On 50S vertex equations the cost becomes the cycle rank. |

**Agent-facing interface** (the only part to put in a tool menu)

> Two views of one bit? Send `margins` rows `[left,right,bit]`. Local impossible assignments? Send `peel` signed forbidden words. Try to break the returned witness on the original model before spending a loop.

Have the existing finite probe emit the rows or words over stdin. The agent need not see the data or pick a theorem name. Four sample replies cost **205, 245, 155 and 168 characters**. The proof objects stay in the Python API. Neither script reads the reports, accepts a seam ID, calls a model or needs a package install. The adapters in [probe.py](probe.py) are deliberately separate.

These are two reusable searches with a small, hand-chosen repertoire of mathematical transformations. They do not mine arbitrary prose. I chose the representations after reading the reports. The evidence below tests the transfers, including where they fail. An improvement in fresh-agent discovery rate remains unmeasured.

## What actually went wrong in prior rounds

I used [HISTORY.md](../../../../HISTORY.md) at `465ed31`, especially lines 283–289, 345–351, 539–554, 651–715 and 890–958, then compared the Stage-1 reports below. Each citation gives the local commit and section of `rhofloor/sketches/blueprints/seam_<id>_*/SEAM_REPORT.md`. For example, `git show c79a9cf:$(git ls-tree -r --full-tree --name-only c79a9cf | grep '/seam_50n_.*/SEAM_REPORT.md$')` works without a checkout. The claims in this ledger are manuscript claims. The reports record attempted arguments, sometimes deliberate stress tests. They cannot tell us an agent's first thought, how long it persisted or whether RL caused it.

| Observable default and its failure | What changed the mathematics |
|---|---|
| Track 19's sharp extraction still leaves the cubic erasure route at $1/2$ because even the erasure constant is sharp (history 671–672). At 48N §9 (`5f6c66b`), multiplying exit costs prices the same descendant repeatedly. | Track 23 used a Reed–Muller weight dichotomy and a **shared** polar span. In 49N §§4,6 (`cb14343`), a single marked set lets one order serve many prefixes. The old probability exponent still failed (5) after thinning. Park–Pham fragments on prescribed cell/color pairs repaired that budget. Replacing Bernoulli bits by one color works because each requirement uses a cell at most once. |
| 50N loop 1 (`c79a9cf`) records the exact break in treating width two as pairwise information. When $t=x\land y$, the impossible $110$ has all pairs realized. | For stored SP, even a fictitious valuation follows a path. Two-sign leaf exclusions therefore give an unsatisfiable 2-CNF. Opposite paths retain just one fixed starting cut and one moving sign. A generic implication cycle would not suffice. |
| 48S §3 (`8ec0163`) subdivides an expander with cheap replay despite high treewidth. The private-copy construction in 49S §4 (`39ee638`) passes sink tests. At an intermediate deletion a short list blocks the child and hits its only parent (50S §3). | 50S §2 (`1f019e2`) counts **edges** between first terminal endpoints after two covers and two density reductions. The Bilardi–De Stefani bound fits because high compressed indegrees are paid for in the original graph. The improved log exponent $1/12\to4/21$ uses the decomposition too. |
| 49I §1 (`c1e1db0`) shows how to merge two lists by CRT at small cost. 50I loop 2 (`f52ddc6`) tests changing the Fourier basis. Independent sign noise still attenuates the signal by $(1-2\epsilon)^D$ before conditioning. | 50I loop 1 uses the OpenAI and Kominers–Thaler spectral geometry with a specific Fourier rectangle aspect ratio to separate rank from support, removing the CQW invocation for 46 tables. Loop 3 separately uses Tomar's nonzero-entry saturation on an **auxiliary** matrix factored through two Disjointness matrices. The zeros prevent direct application. Loops 5–6 change the conditioning. |
| 49F loop 6 (`bd4ce2f`) shows strong answers exposing raw coordinates. 50F loops 2,6 (`129cf14`) show the all-zero profile can be common even at full translation dimension. In 50W loop 1 (`5170e27`), every distinct pair already changes order $n^2\sqrt d$ regular thresholds. | 50F counts translated information through a shared formula description and anchors. 50W loops 3–4 concentrate a **score**, then recover histograms by modular tomography. Arbitrary magnitudes and repeated outer cost still escape. |

### Why this can recur

Suppose a useful proof family has conditional draw probability $p$ after the prompt. Even six independent draws hit it with probability only $1-(1-p)^6$, about 5.85% for $p=.01$. Repeating the last approach in the next prompt can correlate those draws. Shared examples, nearby theorem names and the ease of checking a familiar local inequality all plausibly favor refinements of the same argument. A sharper constant cannot repair a missing quantifier like “every blocked target”.

This is a working hypothesis. [Yue et al.](https://arxiv.org/abs/2504.13837) observed better small-sample success and worse large-sample coverage in their RLVR experiments. [Wen et al.](https://arxiv.org/abs/2506.14245) find gains when intermediate reasoning quality counts. [Liu et al.](https://aclanthology.org/2024.tacl-1.9/) report positional sensitivity on long-context retrieval tasks. None measures these hunts. More randomness can change the vocabulary without preserving an invariant. A paper dump still leaves the agent to identify the right invariant. Here the initial representation suppresses field names, exact search explores alternatives, and an explicit counterexample can veto a popular transfer.

## 1 · Search for indistinguishable inputs

Let $P,Q$ be laws on a common list of records $(L,R,z)$ with equal $L$ marginals and equal $R$ marginals. They need not agree jointly. For positive integer weights $a,b$, minimize
\[
 e=\frac{aP[z=0]+bQ[z=1]}{a+b}.
\]
This is a sharp test of what those two observations **alone** can force. Give each record a forward edge from its left bin to its right bin of cost $a(1-z)$ and a reverse edge of cost $bz$. Retain parallel edges. A feasible pair is a circulation with unit mass each way. Conversely each directed cycle gives uniform positive and negative laws on alternating records. Circulations decompose by repeatedly subtracting the smallest flow on a cycle, so the optimum is twice the minimum cycle mean divided by $a+b$.

`solve` uses [Karp's dynamic program](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1977/29121.html) in $O(VE)$ arithmetic and $O(V^2+E)$ space. `verify` checks both the alternating records and potentials $h$ satisfying $w+h(u)-h(v)\ge (a+b)e/2$ on **every** arc. Telescoping gives the lower bound. For approximate marginal agreement subtract
\[
  (\operatorname{osc}_L h\cdot \mathrm{TV}_L+\operatorname{osc}_R h\cdot \mathrm{TV}_R)/(a+b)
\]
by summing the same inequalities under the two laws. `sensitivity` returns both coefficients. This also exposes a bad quantitative transfer when drift swamps the margin.

**Repair search.** Allow the left observer to see $(L,c(R))$ while the right still sees $R$. The adversary can choose a single color and the constraints separate by color. Thus the worst error is the minimum of the within-color optima. `repair` searches for the fewest colors attaining a requested floor by subset DP, trying groups containing the first remaining bin. At most $2^r$ cycle solves and $O(3^r)$ subset choices for $r$ right bins.

For a complete deterministic table there is a shortcut. Two incomparable column supports give a zero-cost checkerboard. In a nested family a zero cycle would strictly increase supports at every step through a row that changes from failure to success. Hence a color eliminates zero error exactly when its columns form a chain. This is the fixed-order prefix condition of 49N §4 in a different problem. `chains` merges identical columns, uses bipartite matching on strict inclusion, and returns both a partition and an equally large antichain. It abstains on holes and conflicting duplicate cells.

### Results and falsifiers

* **50I.** Set $(a,b)=(1,4)$ for the idealized positive/negative split. Over all 64 tables of shape $2\times3$, the optimum error counts are $18$ at zero, $24$ at $1/10$, $21$ at $1/5$ and one at $4/5$. The 18 are exactly the opposite-switch cases. The optimizer never sees the column classification used by the test oracle. It does not supply a low-rank realization.
* **Reverse OR.** For all subset pairs $A,B\subseteq[t]$, output $[A\cap B\ne\varnothing]$. Column inclusion is exactly inclusion of $B$, tested by singleton rows. At $t=3$, three colors force positive error, **four** force $1/10$. Why the difference? A strict chain $B_1\subsetneq\cdots\subsetneq B_k$ admits error $1/(5k)$. Pair each newly introduced singleton with its new column on positives and the preceding column on negatives. Pair the empty row with the first column on positives and the last on negatives. Only the first positive fails. No smaller error is possible on that chain since a simple cycle uses at most $k$ columns and has positive integral cost. Thus for $t\ge1$ a $1/10$ floor requires at least $2^{t-1}$ colors. Ignoring one fixed bit partitions into that many nested pairs. This prices **one specific joint observation** on the full pattern space. It leaves open cheap conditional tests on the actual distribution in 50I loop 6.
* **50F.** For $z=p(x\oplus y)$ all column supports have the same size. Nesting therefore means equality, and two columns agree exactly when their difference is a period. The required number of colors for positive error is $2^{d(p)}$. The observation budget recovers the known dimension and diagnoses its ceiling. Even an easy point indicator needs all $2^k$ colors. This route cannot distinguish expensive outer formulas from that control at the same dimension.
* **50W.** Let $p<q$ be primes, observe $i\bmod p$ and $i\bmod q$ separately, and test $i\ge p$. At interval length $p+q$ the uniforms on $[0,p)$ and $[q,q+p)$ are indistinguishable yet give opposite answers. At length $p+q-1$ the one-dimensional root count of 50W loop 4 gives uniqueness. The graph at the larger length is connected (the pairs $i,i+q$ link all residues modulo $p$ by the coprime step $q$). It has as many edges as vertices before orienting. Its unique undirected cycle has length $2p$. The $3,5$ case defeats any search confined to four corners.

  These last distributions even have a Boolean-column variant. With $M$ the next power of two at least $p$, uniform binary integer $i<M$ and column bit $b$, use the score
  \[
   \sum_{j=1}^{p-1}[i\ge j]-(p-1)[i\ge p]+q[Mb-i\ge M-p+1].
  \]
  It equals $i+bq$ below $p$ and zero otherwise. Each bracket is an LTF. The histogram collision survives with threshold gap $p/M$. This is a two-prime, unconditioned observation test. A printer can read $b$, use more primes, or condition on its mask. It does not refute the algorithm in 50W.

**Stop rule.** If a witness uses inadmissible records, violates a joint condition, or assumes a free measurement, reject the application. A zero proves a limitation of the relaxation. A positive floor becomes useful only after bounding both drifts at the required scale. I rank this first because one solver provided sharp positive and negative answers across three lines and a price for a repair.

## 2 · Search for a replay and its minimum guards

A guard is a variable whose value we branch on up front. Look for a **single** small set $G$ such that every valuation of $G$ leads to a contradiction by repeatedly inspecting a rule with at most one unknown. If there is no allowed completion, the rule gives a conflict. A unique remaining value forces an assignment. The Boolean forbidden-word version is ordinary [unit propagation](https://arxiv.org/abs/1204.6529). A coding theorist would look at the erasures left when decoding stalls.

Here the signs matter. At a stall, keep the actual partial assignment and the set $U$ of all unresolved variables. Every successful guard set must meet $U$. Otherwise assign its guards according to the partial assignment. Every subsequent force agrees with that assignment by induction. A rule capable of forcing an unresolved variable would also force it at the stall. Similarly a conflict would already have occurred. This rules out an entire family of bad guesses in one step. The search scans by cardinality, skipping sets that miss any learned cut, an [implicit hitting set](https://arxiv.org/abs/1102.1472) method. It checks every reason against the original allowed tuples. It distinguishes a model, a replay, exhaustion through the guard cap, and a work cutoff.

### A conditional extension of the 50N replay

Use exactly the comparison signs and word certificates of 50N loop 2. Each word is impossible on the crossing, fails a specified input there, or is contained in the root of a private one-comparison search of size at most $M$. Suppose words have bounded length $w$ and there are $s$ signs. If $d$ fixed guards suffice for propagation on all branches, a binary search DAG for the crossing uses
\[
 O(2^d(s+1)(w+M+1))
\]
vertices, at most $w$ lists per nonterminal for $w\ge1$, and $d\lceil\log_2(|X|+1)\rceil$ advice bits. This is a paper deduction from the cited sweep. Unrestricted semantic merges remain open.

**Proof.** Split on the guards, then fix a branch $\Gamma$. For each propagated true literal $\ell_i$, store the search state $\Gamma\land\neg\ell_i$. Its reason is a forbidden conjunction of earlier true literals, some guards, and $\neg\ell_i$. Cover the state by the reason's **original** certificate and the union of the earlier states for those antecedents. Indeed either an earlier literal fails or the entire forbidden conjunction holds. Start the same construction at the final conflict with state $\Gamma$. Omit empty sets. A specified input can be a terminal on its whole failure set. Widening to a private certificate root is sound because it solves every point there. Edges go to earlier reasons, so one state per propagated literal suffices.

The subtle cost is binary branching. Give the certificate one child and the union the other. Split that union by a binary tree of subunions. After advice specifies the guard cuts, each antecedent state is one prefix in the order of its sign restricted to a fixed row set. Every subunion uses at most $w$ such lists and at most $(|X|+1)^w$ representations. Guard-tree vertices themselves are fixed row sets. **No conjunction of several moving comparisons is stored.** Charge all branches and their lists, even inactive ones. For 49N's $m=q^a$, $a\ge16$, $k=q+1$, choose $r=q^4$, $w\le4$, $d\le k\log_2 q$, $s,M\le q^{k/2}$. The list charge is $O(q^{2k}(r/m)^k)=o(1)$. Advice costs $O_a(q^2\log^2 q)$ bits and the log description counts per advice are $O_a(q\log q)$, both $o(p)$ for the prescribed-color $p=\Theta(q^3/\log q)$. This contradicts the 49N sweep for large $q$. Thus small proofs must defeat this guard test too.

**Positive control.** The sign $t=[x+y\ge2]$ admits the genuine forbidden triple $(x,y,\neg t)$. Add inputs $x,y,\neg t$ as three separate requirements. Pair projection misses $110$, yet forcing both leaves and then $t$ closes with zero guards. In a complete binary AND tree take one word per gate, unit leaves and a negated root. Each sign is a threshold on the leaves below it. Every ternary rule in this abstract system is essential, since omitting one lets its output and all its ancestors be false. Making every word binary by a fixed syntactic restriction requires hitting the disjoint bottom triples, at least half the leaf count. Propagation still costs zero guards. This separates tests on these presented words, without ruling out alternative encodings. Conversely all eight forbidden triples on three variables need two guards for propagation. Remove one and there is a model. The 50N two-path method can be cheaper than propagation on residual binary systems.

**Independent crossover to 50S.** From allowed tuples alone `incidence` tries all local sign vectors up to row negation, checks completeness, tests that each variable occurs exactly twice, and orients the rows coherently on a connected graph. For equations modulo $q$ with coefficients $\pm1$ and opposite incident signs, zero total charge admits a solution by tree elimination. With nonzero total charge the optimum number of static guards is exactly $|E|-|V|+1$. Guess the chords and peel the tree. Conversely, if a cycle remains unguarded, pick a vertex on it and solve all other equations by putting the entire defect there (tree elimination again). Use those guard values. Every forced value agrees with this near-solution, and every cycle vertex retains at least two unknowns. The defect is never tested.

On an isolated charged $K_2\square K_3$ prism over five symbols, exhaustive guard search and the incidence test agree at four guards, 625 branches. On $K_4\square K_3$ the latter returns 19 guards without materializing $5^{19}$ branches. Flipping one tested coefficient or dropping one tuple blocks that shortcut. Balanced charge is satisfiable on the same shape.

**Stop rule.** This prices a specific local procedure. The 50S calculation concerns vertex equations on whole edge labels. The actual proof game can query affine combinations and forget answers. Cycle rank cannot be booked as distinct line volume. For 50N the tool checks abstract implications only. An agent must justify the sign dictionary, word certificates and list costs on the original crossing. I rank this second because those obligations are substantial and the general guard search is exponential.

## Invocation and verification

Run inside this directory. Both CLIs take a JSON object on stdin. Successful replies use at most 480 characters.

~~~sh
printf '%s\n' '{"rows":[[0,0,0],[0,1,1],[1,0,1],[1,1,0]],"floor":"1/10"}' |
  (ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -W error -B margins.py)
printf '%s\n' '{"words":[[-1],[-2],[1,2,-3],[3]]}' |
  (ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -W error -B peel.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -W error -B probe.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -W error -B -O probe.py)
~~~

* `margins` takes `rows` with integer or string bin IDs and a bit, optional positive integer `prior` weights (default `[1,4]`), and optional exact `floor` as a fraction string. Use `[1,1]` for symmetric ambiguity. Maximum 4,096 rows and 256 bins total. Repair enumeration caps at 256 rows and 10 right bins. `solve(rows, prior)` returns zero-based record IDs and exact potentials. `repair(rows, prior, floor)` returns the partition or `None`.
* `peel` takes `words` of signed integer IDs, positive meaning true, negative false. Alternatively use `{"q":3,"rules":[[[1,2],[[0,0],[1,2],[2,1]]]]}` for scopes with allowed tuples over $0,\ldots,q-1$. Keep separately certified rules separate. Limits are 64 variables, 1,024 rules, arity eight and alphabet 2–16. `search(rules,q,cap=4,limit=100000)` counts candidate sets and branch trials against the work limit. `bans(words)` builds rules. `incidence(rules,q)` returns a spanning tree and chords if applicable. The CLI tries this symbolic route before using `cap`.

Both runs passed with identical stdout SHA-256 `f0b7af14e1afd54df90f393f3a378dc9ea050e01ca12ae6f785d5f504cd5a0bd`. The tests independently enumerate small pairs of laws on the 64 tables, compare matching with the cycle optimizer on all 512 binary $3\times3$ tables, test all 16 two-bit outer predicates, check three prime pairs, and compare guard search with stable partial valuations on 256 Boolean systems. They also reverse the AND reasons on every formal valuation through eight leaves, test 16 leaves forward and reject corrupted certificates. No probe establishes an asymptotic theorem.

## How to tell if this improves hunts

Freeze the tools before seeing the next walls. In a paired trial on unseen problems randomly assign fresh contexts to the normal short prompt, a creativity cue, a random field name, a comparable literature excerpt, or the appropriate callable tool. Match total compute, count adapter time and context, and withhold later reports. Score only the first proposed transfer before loop two. A blinded referee must be able to check the object map, preserved inference, resource inequality at the target scale and a nearby case where the inference fails. Count an early counterexample separately from an advance. Deduplicate equivalent witnesses under relabeling.

Track accepted distinct transfers per compute hour, invalid transfers surviving a loop, abstentions and added tokens. Report paired differences by wall, including failures to encode. Keep a tool only if it raises accepted yield without increasing wasted loops. The strongest objection is selection bias. These five cases were visible when I chose the tools, and future walls may admit neither representation. In that case abstain. Forcing every wall into a circulation or an erasure code would recreate the original problem.
