# Research Agent Superpower Card (Gen-2 · Zero-Dependency)

Run from the repo root (or prepend `tools/` to `PATH` and `PYTHONPATH`). Every tool is pure Python stdlib, `-O`-safe, and verified through Round 56 (`124` audited seams, `60` Round 44–56 gauge seams, `23` `STOP` walls):

```text
1. Pre-hunt cockpit (run all three in <1s before touching a proof):
   tools/gauge briefing <F|N|S|W|X|all>        # active OPEN/MODEL targets, latest anchors, every STOP wall, & GAPs (<=1.3 KB)
   tools/recall lane <F|N|S|W|X>               # latest 3 seams, referee P2 catches, active walls, & files (<60ms, <=1.3 KB)
   tools/join bridges <F|N|S|W|X>              # cross-track donors, live TRY transfer leads, & STOP mismatches (<=1.2 KB)

2. Targeted search & exact checks:
   tools/recall ask '<seam or topic>'          # 860+ local docs + seam body passages + 25 referee audits + frontier leads
   tools/gauge hunt <goal> [--via <premise>]   # check HARD (hidden P!=NP), STOP (counterexample), GAP, or PIVOT
   tools/join match <seam> | show <card> | coverage   # 145 typed cards, 238 git-verified anchors, R52-56 complete

3. Discovery engines (stdin JSON, run `--examples` for copy-paste invocations):
   tools/peel     --examples   # guard cards, SCC, iterated backbone, width-2..6 trials + stall min, partial VC shattering
   tools/margins  --examples   # 2-view cycle/chain cards, multi-view exact LP + duals, zero_sum, davenport, coset
   tools/spectre  --examples   # exact Boolean Walsh spectrum/tails/restriction/blocks, puncture gaps, chebyshev, lagrange
   PYTHONPATH=tools python3 -c "from echelon import rank, solve, basis, intersection, walsh, poly_mul, chebyshev; from peak import peak, seek, verify, slacks, sweep, verify_table"

4. Mandatory pre-commit probe mutation audit (catches silent-survivor P2s before refereeing!):
   tools/mutate <probe_seam*.py> --core <c> --seed 57 --limit 8 [--check-opt]
   # isolated temp copy, checks normal & -O baselines + assert traps, prints KILLED_EXC / KILLED_STDOUT / SURVIVED lines
```

Keep final archived `probe_seam*.py` scripts standalone stdlib (inline any certificates found during discovery) with zero personal-directory or local-URI path leaks.
