# Research Agent Superpower Card (Zero-Dependency)

Run from the repo root (or prepend `tools/` to `PATH` and `PYTHONPATH`):

```text
1. tools/recall ask 'seam or topic' [--via 'field']   # 833 local docs + live Dec 2026 frontier leads (warnings first, <=1.2 KB)
2. tools/gauge hunt <goal> [--via <premise>]          # check HARD (hidden P!=NP), STOP (counterexample), GAP, or PIVOT
3. tools/join match <seam> | ask <op> ...             # top-3 typed cross-track neighbors with FIT/ADAPT/DIFF premises
4. tools/margins  /  tools/peel                       # stdin JSON: min-mean-cycle/chain-cover & erasure-decoding guard search
5. PYTHONPATH=tools python3 -c "from echelon import rank, solve; from peak import peak, seek, verify"
   # exact Q/F_p rank, solve, kernel, left Farkas conflict (58x faster) + exact rational exponent LP & certificates
```

Keep final archived `probe_seam*.py` scripts standalone stdlib (replay/inline any certificates found during discovery).
