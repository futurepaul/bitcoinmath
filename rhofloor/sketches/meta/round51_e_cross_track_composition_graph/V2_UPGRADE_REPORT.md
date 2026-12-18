# Round 57E · Cross-track composition audit

**All 25 reports in Rounds 52–56 now have typed coverage.** The Round 51 snapshot had 34 cards and 8 receipts through Round 50. V2 preserves those rows and adds 111 cards and 45 receipts. The [catalog](cards.txt) now has 64 signatures and 145 cards with 238 verified anchors. The [receipts](receipts.txt) comprise 20 USED, 15 PORT, 7 STOP and 11 TRY. These are selected Stage 1 applications. A validated quotation establishes provenance only.

## What hunters actually reported

At base `e6d5d67`, all 25 current reports matched their [ledger](../../../../HISTORY.md) pins. **14/25 (56%)** contained the standalone word `join`. **10/25 (40%)** explicitly described using the tool. This is a lower bound from report text. Command histories and searches omitted from reports were outside the sample. [The probe](probe.py) replays the word count and the manually classified passages.

| Round | Explicit use by report and line | Other word hits | Cards | Receipts received |
|---|---|---|---:|---:|
| 52 | F 85, N 251, S 19, W 303 | — | 13 | 7 |
| 53 | F 674, W 17 | S 232–243, word joins | 17 | 8 |
| 54 | F 693, W 300 | N 100, join two starts · S 197 and 253, proof nodes | 15 | 7 |
| 55 | F 720 | N 120, binary join | 17 | 5 |
| 56 | F 977 | — | 41 | 18 |

F consulted 50F in all five rounds, including `show 50F.repeat` in 56F. The tool highlighted reset risk for 52N and the cost of joint observations for W. No X report explicitly says it used `join`. The pinned snapshot made the entire new X lane invisible to both typed lookup and text search. The five rounds contribute 103 cards, split F 23, N 22, S 17, W 22, X 19. The other eight additions anchor earlier donors.

## Imports, controls and independent parallels

Among the 45 new receipts, 17 cross letters, including tooling. Five are cited uses, two are method adaptations, one is a failed inference and nine are proposed trials. The other 28 record within-lane steps and controls. `refs 52 53 54 55 56` yields 12 earlier cross-letter leads after excluding inline math such as `$32A$`. It finds none in 56 alone. It cannot recover simultaneous independent work.

- **Observed handoffs.** 51B supplied 52F's period-coset count, 52N's guarded UP replay and 52W's first residue collision. 52N L40–53 keeps the original reason after erasure. Its L251 records actual `peel` runs. 51E's fair versus one-hot control returns in 52S L46. 52X L167 uses 39A's bitwise zeta transform and L221–250 adapts 39F's pivot. 53X L12, 142–150 adapts 50I's translated rank decoder and explicitly rules out substituting 52S's Frege size for correlation.
- **N and S.** The 49N → 50N sweep survives in 52N L75–85. 53N adds private marks and SCC replay, 54N weighted prefixes and separators, 55N inherited entrance unions, 56N forced partial traces for arbitrary-width stored SP. The width-three cycle at 56N L134 breaks the two-sign price equality. In S the accounting changes from written occurrences through distinct wires, passive keys, proportional quotas and licensed pair edits. 55S's open queue leaves an unpaid closed side in 56S L281–285.
- **F and N.** The 52F–54F connected cuts lead to the 54F/55F conflict tests and 56F's distinct read-$h$ and two-evaluation results. The explicit shattering counts are 55N L100 and 56F L675–689. Both fit 56N's **total** option. Only 55N is cited there. For partial traces 56N L98–106 halves a potential over shattered sets. Counting all partial columns can fail even on two rows.
- **W, F and X.** 52W–54W transfer checked pair classes under restrictions. 55W L249–259 uses binary inner product on a common split. 56W L257–276 uses a seeded cubic bit and separate splits per monomial. Both latter targets are in P and hence in E^NP. The Chebyshev constructions are different. W integrates an even power of a Chebyshev quotient to smooth a threshold. F filters terminal spectral mass. 56F L938–954 and 56X L234–240 independently bound disjoint changes or sensitivity by interpolation. Tal's restriction tail in 56X is specific to De Morgan formulas.
- **X.** 53X's quadratic/triple and 54X's cubic/four-bit punctures become fixed-degree paired descent in 55X and a quantitative growing-degree estimate in 56X. The OR of nonzero tests cannot be exchanged for arbitrary unions of zero systems (56X L64). On a separate branch 55X's rectangular witness calculation becomes the dual of a Schur square with complementary selectors (56X L138–165). The AG base code and tensor powers at L171–178 supply distance and cost parameters.

## Round 57 trials

These nine mappings remain untested on the target families. The finite checks below exercise ingredients and failure cases. Use `show` on either card for both the contract and the pinned line ranges.

| Donor → request | Missing premise and falsifier |
|---|---|
| `56F.codes → 56N.codes` | Pick one star-free shattered set of $d$ rows. Encode them with $\lceil\log_2 d\rceil$ columns. If two rows share the charged slot transcript, the distinct codes alone cannot price vertices. Start with 56N L243. |
| `56N.complete → 56F.partial` | Unneeded clipping values must be optional **jointly** on one fiber. Exhaust all completions, including flipping multiple stars together. One changed required output kills that erasure. |
| `54X.mean → 56F.light` | For every clipping exhibit De Morgan representations with address average of $\sqrt{\text{leaves}}$ at most $\sqrt N$. Check fiber certificates separately. Test against equal guards with parity off the fiber. |
| `56X.tail → 56F.clips` | For uniform independent restrictions at a common live rate $\rho$, check that mean restricted influence divided by $\rho$ fits $\sqrt N$. A dense full-basis parity can destroy the required degree tail. |
| `56F.blocks → 56X.pairs` | Disjoint sensitive pairs must survive together. Compare $\rho^2$ times their count with $r^2$ on the low-degree event. A restriction that almost never preserves a pair cannot witness the desired tail. |
| `56F.mean → 56S.loads` | Try independent draws with replacement from high indices before reading values. For each prelisted star indicator $B$, compare $4s\,UB+\tau$ to the sample load cap, paying log menu size in $\tau$. Conditional generator values have only limited-order control. |
| `56S.local → 56W.local` | On supports actually used by the expanded $D^2$, price relative atom errors against unsigned mass. Reject if their total exceeds the remaining mean-square allowance. Marginal accuracy per gate is insufficient. |
| `56F.edge → 56W.edge` | Evaluate the endpoint kernel at $1-x^2$ for scaled cutoff distance $x$. Check its minimum on the desired band, mean, degree and outlier cost. At $x=2$ and $b=3$ the kernel exceeds one. |
| `56W.split → 53X.private` | For logarithmically many private orders choose separated positions before seeing input values. Recompute binary cut rank after pins and sum losses over the full old face. A common cut without rank or with excessive total error fails. |

## Using and maintaining v2

From the repository root, run `tools/join bridges N`, `tools/join match 56F 56N` and `tools/join show 56N.complete`. Panels prioritize incoming and newer links, interleave stops and trials, and fit 1,200 UTF-8 bytes. FIT and ADAPT without receipts indicate compatibility only. USED, PORT and STOP require a donor mention in the anchored receiver passage. TRY requires a hypothetical request.

Each CLI invocation reads the current ledger. `coverage` reports all rounds, counts each receipt at its receiver and marks missing eligible seams with `!` and rejected rows with `x`. A question alone cannot cover a seam. Other commands warn on stderr for gaps from the first complete round (48) onward or in the latest five ledger rounds. Round 51 tooling uses the separate consolidation pin `6dd4c0d` in the ledger narrative. Add new reviewed cards and rerun `coverage` and `demo` after each merge.

`find` and `refs` scan the 152 current reports, including 30 earlier unpinned reports, plus two archived rejections and five tooling briefs. `find` also searches 120 track records. Local additions and changed text are labeled WORKTREE. Only pinned Git objects can validate a contract. Track letters can change meaning across eras.

## Reproduction

Run from this directory with Python's standard library and local Git objects.

```bash
for mode in '' -O; do
  for script in 'test_join.py' 'probe.py' 'join.py demo' 'join.py coverage'; do
    taskset -c 7 python3 $mode -B -W error $script || exit 1
  done
done
```

Both modes passed 24 tests, including independent Git replay, simulated future rows, stale/rejected anchors and false-credit controls. The probe checked 11,520 CRT cases, 1,024 partial splits, six orders on the cyclic example and 1,548 rational kernel evaluations. The largest lane panel measured 1,181 bytes. These checks do not certify the underlying paper arguments.
