# Round 51E · Which results actually compose?

**1. Give the researcher a three-result lookup by hypothesis.** Built in [join.py](join.py) and [cards.txt](cards.txt). A search can find a method, a missing premise or a candidate with matching assumptions. Only the requested lines enter the conversation.

**2. Give Paul one line per consequential transfer.** Built in the same tool with [receipts.txt](receipts.txt). Name the local proof step and the change in the conclusion. Keep a failed transfer next to a successful one, even between the same two reports.

> **Round 57 update.** This brief records the original Round 51 snapshot. See the [v2 audit](V2_UPGRADE_REPORT.md) for live ledger discovery, the current catalog and evidence rules. Start with `tools/join coverage` or `tools/join bridges X`.

## The 30-second readout

Actual `demo` output, with Stage 1 referring to the local paper reports. TRY rows are experiments from this round.

```text
15 R48–50 reports  |  34 cards incl. precedents  |  Stage 1
USED 47I → 48S  fair-bit tree on products → decoder bound (9) only. Search lacks decoder + overlap cap.
PORT 48N → 49S  replace rows by blocking lists → disjoint cuts. No-hit alone fails.
PORT 49S → 50S  freeze child lists separately → linear trace rank across levels.
PORT 49S → 50N  downward-close cheap clips → full resets erase diamond profiles.
USED 49N → 50N  two guarded paths fit sweep → exponential two-sign SP. Semantic triples escape.
STOP 49S → 50N  at b wires, DFS O(log b), ball Θ(b log b) → both premises fail.
TRY  50S → 50N  if both graph premises hold → log exponent 1/12 to 4/21, conditional.
TRY  50W → 50I  pack mod 5 and 6 → count errors on bounded candidates, all 64 tables.
NONE 50F  No cross-track counterpart indexed. Citation leads may remain.
```

## Why the distinction matters

[History](../../../../HISTORY.md) at `465ed31`, lines 785–794, 849–868, 882–890 and 934–957, records two changes that defeat a graph of track letters. F once meant IPS. W and the new F replaced P and Q after Round 48. The 15 reports in Rounds 48–50 span 5,030 lines. The useful unit is **one proposed application**.

| Relationship | Evidence and boundary |
|---|---|
| Separate bets | 50W L9–30, 229–235 counts bounded scores and transfers pair approximation via restrictions. 50F L15–28, 605–617 needs the cost of repeated outer occurrences on a single formula. Counting assignments gives no occurrence bound. A translation dimension gives no influence budget. Similarly 48P L217–234 prices proposed machine windows, while 48Q L7–13 tests local PHP operators. Leave P and Q searchable after retirement. |
| Additive | 48N L131–148 can reassemble cheap row slices in one bag. 49S L105–121 needs an independent no-stall proof using blocked positives and hits on earlier siblings. 50S L117–135 freezes each child while maintaining a separate list, enabling a triangular minor across levels. In the other direction, 49S L134–136 inspires 50N L85–105. Enlarging cheap sets downward in the inclusion order makes a full reset disqualify an earlier pivot. |
| A lemma discharges a premise | 47I L248–266 supplies the logarithmic decision depth on fair bits needed in 48S L273–285. Products of failure bits stay conjunctions. The new rectangle calculation then bounds a hypothetical decoder with overlap cap D. False-premise search supplies neither. A second, within-track control is 49N L63–72 into 50N L22–42. Two opposite implication paths meet the sweep's advice and charge bounds. The semantic exclusion (1,1,0) for t = x AND y has every pair realizable. |
| Failed application | 49S L79–85 uses many live names, bounded losses per edge and joint extension. Width two can lose both names in one step. In 50N L109–111 even linear treewidth coexists with small black price and large forward balls. The general closed graph still has **unknown** premises. The open network supplies an actual counterexample to inferring them from treewidth. |

## 1 · Researcher lookup

Run from this directory. All reads use pinned Git objects, with no index server, sibling checkout dependency or third-party Python package.

```bash
run_composition() {
  (ulimit -v 1048576 && nice -n 10 taskset -c 7 python3 -W error -B "$@")
}
run_composition join.py match 50N 49S
run_composition join.py ask volume two proof '?' '?' 1/12
run_composition join.py ask volume two proof linear small 4/21
run_composition join.py show 50S.ball
run_composition join.py find forward balls
run_composition join.py refs 48 49 50
run_composition join.py demo
run_composition probe.py
run_composition test_join.py
run_composition -O test_join.py
```

The first command returns three distinct outcomes for one pair.

```text
ADAPT 49S.filter → 50N.filter  An empty reset invalidates a diamond pivot.  @39ee638:L134
IF 49S.ball → 50N.conditional  Contrapositive of (1) gives log exponent 1/12.  @39ee638:L29
DIFF 49S.ball → 50N.benes  price=sublinear needs linear, balls=large needs small  @39ee638:L29
```

- **During the hunt** use `match 50N` on the predecessor or `ask` for a new obligation. With no peer filter this surfaces 50S too. Use one `show` to fetch the exact path, commit, fields and line ranges before reading a passage. Three results max, preferring distinct outcomes. The 50N query measured 287 characters. Budget about 150 tokens per lookup, no standing dossier.
- **Cold start** with `find`, a literal same-line AND across 99 reports, 119 top-level track briefs and Track 3's history summary. It shows three snippets. Rejected submissions are flagged. `refs` extracts earlier cross-letter citations independently of all cards. Six pairs appeared. Examples beyond the seeded links include 40M L536–548 and 49W L185, 213–219 sharing Nag's incidence averaging, and 50F L114–135 comparing its encoding to 39H L31–44. That comparison alone cannot transfer a matching bound.
- **After review** add one useful offer and optionally one unresolved request to the coordinator's index. No changes to research reports required. In v2, the ledger follows the current history file. Run `coverage` and `demo` after recording new audited tips. `ask` accepts an uncommitted question.

`types` prints the field order. For example, requesting 4/21 accepts 50S and rejects 49S at 1/12. Each card is one line with a local ID, signed operation, input values, output value, pinned ranges with literal cues and a scope note. The graph operation checks indegree, orientation, single-target price and confinement on the **same graph and scale**, then the requested volume gain. `+` offers, `-` requests, `?` before an operation marks a hypothetical use. A field `?` leaves a premise open. The log exponent is compared as an exact rational lower bound. All other fields use literal equality. A complete match gives FIT, hypothetical IF or method-only ADAPT. Unknown fields produce OPEN and conflicting fields produce DIFF with the required values. Different operations never match. These are hand-normalized predicates. Human review must verify quantifiers, constants and the mapping of objects.

## 2 · Coordinator report

Freeze the round, then rerun matching in both directions so parallel work becomes visible. Keep at most one line per consequential application, typically zero or one per agent. The eight rows above cover three rounds. The coordinator writes `tag donor.card receiver.card | local move | effect or remaining obligation` only after reading both spans. The renderer checks type, direction, evidence cues, distinct pairs and a 110-character joint text cap. USED requires FIT, PORT requires ADAPT, STOP requires DIFF. All three require a donor citation in the receiver's anchored text. TRY stays separate. NONE is computed from the latest sample's uncovered operations. No agent needs to claim a connection.

### What trying the matches bought

**50S → 50N, conditional.** In 50N L109 set f = max(1,S/b²), S the order. Suppose price ≥ βb and every forward ball of radius ⌊αb⌋ has size O(bf) in pebbling orientation. Apply 50S L37–43 to an indegree-at-most-two graph. On a violating subsequence f = o((log b)^(4/21)). Shrink α so 2α/50 < β/3. Fix A large enough to make the O(b/A²) cost below βb/3, using independence of the constant from A. Then f^(21/4) = o(log b) and all remaining errors are o(b). This contradicts price and upgrades the conditional log exponent. On the reversed Beneš alone, b = 2^h wires, DFS costs at most 2h+1. After h steps every layer has b reachable vertices. For fixed positive α the ball eventually includes (h+1)b−1 vertices, with f = 1. Both hypotheses fail there.

**50W → 50I, a bounded error-counting experiment.** From 50I L5 write the two scores with native coefficients u,v and absorb biases into the output table. For each term E choose c congruent to 3u+4v modulo six with |c| ≤ 3. Form the single integer score

```text
Z = 6 Σ x_i y_i − 5 Σ c_j E_j .
```

Modulo five this gives the target residue. Modulo two and three it recovers the native scores. One lookup tests disagreement for any of the 64 tables. Each pair product and each AND of affine modular tests (expand a residue set as an OR of at most six equalities) is a basic feature in 50W L66–68. Use a one-input middle threshold if needed, α = 0. Under its explicit description envelope and 6m + 15s ≤ N^(3−ε) for N = 2m and s terms, L9–21, 116–122 and 158–170 give a deterministic exact error count in time 2^(N−Ω(N^a)) for some fixed a > 0. The two-score exact budget alone is only N^(5/2−ε). This tests a supplied bounded candidate. The 18-table lower-bound problem remains open.

**48I → 50S, a fresh negative control.** Try the fair-bit tree on the complement of an OR of short signed tests in 50S L204–210, 246. On four edges take the conjunction that each five-bit label sums to one modulo six. Its fair mass is 625/1,048,576. The constant-zero underestimate has error below 0.001 and fails on every one-hot flow. This defeats transferring the error guarantee into a universal certificate. It leaves room for a different proof under the flow law.

### Checks and adversarial limits

[probe.py](probe.py) checks 11,520 exact table, bias and residue cases, the flow witness and a 262,144-wire example with price upper bound 37 and ball size 4,980,735. [test_join.py](test_join.py) includes explicit layer expansion, a corrupted CRT sign, wrong direction and distribution, missing fields, stale anchors, rejected sources and attempted credit inflation. All 13 tests passed under normal and optimized Python, with identical demo and probe output. These probes test adapters and bookkeeping. They do not certify the source theorems.

The chief risk is encoding the desired answer in a predicate such as “fits.” A citation can be a warning, and two identical tokens can hide different measures. Require a local witness and a falsifier before credit, allow one speculative trial with a cheap test, and retain failed instances with their scope. A blank result says only what is indexed. The 34 hand-written cards are a replay sample, with no measured blind recall. For a prospective check, freeze cards before the next round and compare the three suggestions against independently recorded uses and misses afterward. Count saved proof steps and killed attempts per lookup, never edge totals.
