# Research Agent Card · Gen-4 · Round 79+

Run all commands from the repository root. This card reflects our active fast-loop complexity & Lean 4 workflow.

## 1. Active Core Workflow (`4 Astra-6.3 + 1 Neon`, Pruned Explorer Mode)

- **Explorer lineup:** 2 `Astra-6.3 (xhigh)` summit lanes + 2 `Astra-6.3 (high)` fast exploration lanes (staged in isolated pure-math `/tmp/work_seam*/` directories) + 1 `Neon (XHigh)` wild-idea / cross-pollination lane.
- **Selective Summit Audits:** Independent `Astra-6.3 (xhigh)` math-only hostile refereeing in an isolated `/tmp/ref_seam*/` mirror whenever a lane claims a genuine breakthrough (skipping mutation-coverage nitpicks; focusing 100% on counterexamples, quantifiers, and proof gaps).
- **Mandatory History & Cross-Pollination Round:** Every 5th round (`R70`, `R75`, `R80`, …) via `tools/sync_round`.
- **Hard Explorer Budgets (every seam):**
  - `SEAM_REPORT.md` `<= 30,000` B, self-contained proofs, explicit quantifiers, zero personal/local paths.
  - `probe_seam*.py` `<= 20,000` B, `< 5 s` runtime, `< 150 MB` RAM, stdlib `int`/`Fraction` only (`0` `assert`s, `0` floats), byte-identical stdout and empty stderr under `python3 -B` and `python3 -O -W error -B`.
  - No finite side-quests (no $d=7$ matrix brute-forcing, no tiny XOR tables, no hypergraph zoo, no decimal-chasing).

## 2. Active Tooling Commands

```sh
# Stage an isolated pure-math explorer workspace in /tmp/ (auto-scans hygiene + prints SHA-256)
tools/round_ctl stage /tmp/work_seam79f \
  --with-mutate --with-cross-poll \
  --ref prev_78f.md=rhofloor/sketches/blueprints/seam_78f_.../SEAM_REPORT.md

# Collect verified outputs back into the repository
tools/round_ctl collect /tmp/work_seam79f rhofloor/sketches/blueprints/seam_79f_...

# Verify hygiene, byte caps, AST (0 assert/float), -O parity, and mutation kills
tools/round_ctl verify rhofloor/sketches/blueprints/seam_79*/ --cores 6,7,5,3,4 --mutate-seed 79

# Fast standalone probe smoke checks
taskset -c 6 python3 -B "$probe" && taskset -c 6 python3 -O -W error -B "$probe"
taskset -c 6 tools/mutate "$probe" --data-checks --check-opt
taskset -c 6 tools/mutate "$probe" --seed 79 --limit 8 --check-opt

# Every-5th-round ledger sync & check
tools/sync_round draft 80
tools/sync_round check
```

## 3. Lean 4 Formalization & PR Verification (`slean` Dev + Stock Lean Ground Truth)

- **Ground-truth kernel:** `rhofloor/lean-toolchain` stays pinned to stock **`leanprover/lean4:v4.36.0`**.
- **Fast dev / tactic loop (`slean`):** When iterating on Lean 4 proofs locally, `vjeux/slean:v4.36.0-slean.1.7.0` (`elan run vjeux/slean:v4.36.0-slean.1.7.0 ...`) gives ~2× faster builds, lower peak RAM, and a shared-Mathlib REPL (`lake env lean repl --serve`). Never pin `slean` in `lean-toolchain`.
- **One-command PR / module acceptance audit (always on stock Lean 4.36.0):**

```sh
tools/verify_lean_pr RhoFloor.ResMod6SuperquadraticBounds RhoFloor.SemanticDAGRCPLowerBounds --core 5
# Optional side-by-side timing check against slean:
tools/verify_lean_pr RhoFloor.ResMod6SuperquadraticBounds --core 5 --bench-slean
```

This checks zero banned tokens (`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `partial`, `opaque`, `extern`, local paths), runs stock `lake build` requiring `0` errors / `0` warnings / `0` `Try this`, and runs a full-module `Lean.CollectAxioms` sweep verifying every declaration depends solely on `{propext, Classical.choice, Quot.sound}`.

## 4. Legacy / Optional Gen-3 Wrappers

The older Round 51–61 CLI helpers in `tools/` (`cockpit`, `recall`, `gauge`, `join`, `peel`, `peak.py`, `synth`, `cert`, `margins`, `spectre`, `echelon.py`) remain available for specialized offline experiments, but are no longer required in the standard Round 79+ explorer loop.
