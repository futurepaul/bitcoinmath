# Track 97 · Lean status

**Verified locally on CPU 2 with Lean 4.36.0 and Mathlib 4.36.0.** The Lean build and audit output below come from `e23e6b9f2fe3927454a4874da61017a68e79463f` on `explore/seam-18a-ports-clockgap-audit-and-matrix-compression`. The verifier and proof draft were revised after that run. The 14 modules, standalone audit, brief, root import and frozen inputs are unchanged.

## Verification scope

* [BRIEF.md](BRIEF.md) records the two frozen SHA-256 values, the referee corrections and 96 exact component signatures. [PROOF_DRAFT.md](PROOF_DRAFT.md) describes the model interfaces and limits. The upstream rank, clock, destination and realization statements remain hypotheses.
* The target built successfully. A strict pass over each library source produced zero bytes of stdout. A second pass over the audit in both modes after completing the brief reproduced the original bytes. The repository foundation checker is [scripts/Axioms.lean](../../../scripts/Axioms.lean), invoked with the explicit module list.
* [Audit.lean](Audit.lean) compares the 96 ordered leaves with direct constants, checks exact types and definitional equality, compares BRIEF text, and checks ordinary, explicit-printer and kernel-expression hashes. Every invocation executes the final elaborator command. It checks the local environment and runs the private import. The executable repeats the private pass. Counts include generated helpers. The table below in the elaboration output also gives the complete module inventory.
* Isolated mutations failed as intended in both modes. Recompiling the exponent theorem with a natural binder and real casts, or with an additional False premise, failed the kernel expression check. Changing the recorded binder failed the signature check. Corrupting a pin failed the type check. An unreferenced private opaque before main failed reachability. Appended private definitions, private opaque declarations and evaluation commands failed the EOF check.
* [verify_track97.py](verify_track97.py) uses CPython 3.14 and the standard library. Its 17 source and prose pins cover the library, standalone audit, brief and proof draft. It checks both frozen inputs separately. A separate digest seals this completed status, including the recorded stdout. The program imports neither the blueprint nor Lean. Its source analysis is a regression check for the tested constructs. The kernel checks and full-file hashes supply independent coverage.
* The initial broad Mathlib import exceeded the memory cap when opening the private environment. The final modules use narrower imports. All successful runs below used the same cap, disabled swap and the same core. The dependency cache was reused with the matching Lake manifest. Build artifacts stay in this worktree's ignored build directory.

## Reproduction

Run from the `rhofloor` directory. Systemd unit identifiers appear on stderr. Each text block contains only stdout, including its final newline when present. The build record is from the final up-to-date target run. A cold build also prints per-job timings.

```bash
set -euo pipefail
function track97_scope() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 2 env LEAN_NUM_THREADS=1 "$@"
}
D=sketches/frontier_tracks/track97_seam18a_rect_mm_ports_and_qp_lower_bound
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
track97_scope lake build RhoFloor.Frontier.Track97
for f in RhoFloor/Frontier/Track97*.lean
do
  track97_scope lake env lean "${strict[@]}" "$f"
done
track97_scope lake env lean "${strict[@]}" "$D/Audit.lean"
track97_scope lake env lean "${strict[@]}" --run "$D/Audit.lean"
track97_scope lake env lean --run scripts/Axioms.lean RhoFloor/Frontier/Track97*.lean
track97_scope python3 -W error -B "$D/verify_track97.py"
```

## Targeted build

```text
Build completed successfully (5049 jobs).
```

## All strict library elaborations

```text
```

## Strict audit elaboration

```text
PASS 96 kernel signatures match BRIEF.md and explicit type hashes
PASS direct proof constants and isDefEq 96/96
PASS 33 kernel definitions reachable from main
PASS 96 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track97 1 0 1 1 0 1 0
RhoFloor.Frontier.Track97Batch 7 0 7 5 0 6 0
RhoFloor.Frontier.Track97Ceiling 3 0 3 3 0 3 0
RhoFloor.Frontier.Track97Charge 23 9 32 12 0 15 9
RhoFloor.Frontier.Track97Derivative 7 5 12 5 2 6 5
RhoFloor.Frontier.Track97Dichotomy 14 2 16 6 0 9 2
RhoFloor.Frontier.Track97Feedback 13 1 14 6 0 8 1
RhoFloor.Frontier.Track97Growth 8 7 15 8 0 8 7
RhoFloor.Frontier.Track97Motif 21 0 21 11 0 17 0
RhoFloor.Frontier.Track97Oracle 8 5 13 4 1 5 5
RhoFloor.Frontier.Track97Padding 9 3 12 4 0 4 3
RhoFloor.Frontier.Track97Processor 11 5 16 11 0 11 5
RhoFloor.Frontier.Track97Scale 17 0 17 10 0 13 0
RhoFloor.Frontier.Track97Selector 17 5 22 11 0 15 5
PASS 14 modules 201 entries 159 public 42 private, 201 distinct kernel names
PASS 96 source components + 1 capstone, 3 private source theorems, 24 public helpers
PASS direct proof constants and isDefEq 96/96
PASS 38 kernel definitions reachable from RhoFloor.Track97.track97_master_capstone
Closure 35541 constants, assumptions #[propext, Classical.choice, Quot.sound]
```

## Strict executable audit

```text
PASS 96 kernel signatures match BRIEF.md and explicit type hashes
PASS direct proof constants and isDefEq 96/96
PASS 33 kernel definitions reachable from main
PASS 96 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track97 1 0 1 1 0 1 0
RhoFloor.Frontier.Track97Batch 7 0 7 5 0 6 0
RhoFloor.Frontier.Track97Ceiling 3 0 3 3 0 3 0
RhoFloor.Frontier.Track97Charge 23 9 32 12 0 15 9
RhoFloor.Frontier.Track97Derivative 7 5 12 5 2 6 5
RhoFloor.Frontier.Track97Dichotomy 14 2 16 6 0 9 2
RhoFloor.Frontier.Track97Feedback 13 1 14 6 0 8 1
RhoFloor.Frontier.Track97Growth 8 7 15 8 0 8 7
RhoFloor.Frontier.Track97Motif 21 0 21 11 0 17 0
RhoFloor.Frontier.Track97Oracle 8 5 13 4 1 5 5
RhoFloor.Frontier.Track97Padding 9 3 12 4 0 4 3
RhoFloor.Frontier.Track97Processor 11 5 16 11 0 11 5
RhoFloor.Frontier.Track97Scale 17 0 17 10 0 13 0
RhoFloor.Frontier.Track97Selector 17 5 22 11 0 15 5
PASS 14 modules 201 entries 159 public 42 private, 201 distinct kernel names
PASS 96 source components + 1 capstone, 3 private source theorems, 24 public helpers
PASS direct proof constants and isDefEq 96/96
PASS 38 kernel definitions reachable from RhoFloor.Track97.track97_master_capstone
Closure 35541 constants, assumptions #[propext, Classical.choice, Quot.sound]
PASS 96 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track97 1 0 1 1 0 1 0
RhoFloor.Frontier.Track97Batch 7 0 7 5 0 6 0
RhoFloor.Frontier.Track97Ceiling 3 0 3 3 0 3 0
RhoFloor.Frontier.Track97Charge 23 9 32 12 0 15 9
RhoFloor.Frontier.Track97Derivative 7 5 12 5 2 6 5
RhoFloor.Frontier.Track97Dichotomy 14 2 16 6 0 9 2
RhoFloor.Frontier.Track97Feedback 13 1 14 6 0 8 1
RhoFloor.Frontier.Track97Growth 8 7 15 8 0 8 7
RhoFloor.Frontier.Track97Motif 21 0 21 11 0 17 0
RhoFloor.Frontier.Track97Oracle 8 5 13 4 1 5 5
RhoFloor.Frontier.Track97Padding 9 3 12 4 0 4 3
RhoFloor.Frontier.Track97Processor 11 5 16 11 0 11 5
RhoFloor.Frontier.Track97Scale 17 0 17 10 0 13 0
RhoFloor.Frontier.Track97Selector 17 5 22 11 0 15 5
PASS 14 modules 201 entries 159 public 42 private, 201 distinct kernel names
PASS 96 source components + 1 capstone, 3 private source theorems, 24 public helpers
PASS direct proof constants and isDefEq 96/96
PASS 38 kernel definitions reachable from RhoFloor.Track97.track97_master_capstone
Closure 35541 constants, assumptions #[propext, Classical.choice, Quot.sound]
```

## Repository foundation audit

```text
RhoFloor.Frontier.Track97: 1 decls checked, bad=0
RhoFloor.Frontier.Track97Batch: 7 decls checked, bad=0
RhoFloor.Frontier.Track97Ceiling: 3 decls checked, bad=0
RhoFloor.Frontier.Track97Charge: 32 decls checked, bad=0
RhoFloor.Frontier.Track97Derivative: 12 decls checked, bad=0
RhoFloor.Frontier.Track97Dichotomy: 16 decls checked, bad=0
RhoFloor.Frontier.Track97Feedback: 14 decls checked, bad=0
RhoFloor.Frontier.Track97Growth: 15 decls checked, bad=0
RhoFloor.Frontier.Track97Motif: 21 decls checked, bad=0
RhoFloor.Frontier.Track97Oracle: 13 decls checked, bad=0
RhoFloor.Frontier.Track97Padding: 12 decls checked, bad=0
RhoFloor.Frontier.Track97Processor: 16 decls checked, bad=0
RhoFloor.Frontier.Track97Scale: 17 decls checked, bad=0
RhoFloor.Frontier.Track97Selector: 22 decls checked, bad=0
TOTAL: 14 modules, 201 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

## Independent verifier

The revised verifier checks recursive constant expressions, sequence aliases, base methods, callable decorators and multiline Lean binder scopes. The proof draft distinguishes the signed processor theorem from the additional clock argument for capped jobs.

* Proof draft SHA-256 `a87f44f9fd8f50fcafad98fc0a4fc4b0fb916eb6ce6e5f436f054a9f644e9b78`
* Verifier stdout SHA-256 `8b0ef5419c930df293a948a339cdb8f58668d014639a1b1d55b4906472801ee5`

```text
PASS CPU 2, 2 frozen inputs, 17 sealed files, 14 modules and Audit
PASS 96 direct components plus capstone, 48 non-entry definitions, no unused functions
PASS 393 negative controls and live counterparts
PASS 948 arithmetic gates only. Separate padded 3x3 graphs, 512 matrices x 64 assignments,
     61 tables including 12 splitters and 17 pins, 69 internal wires + 6 named legs, volume 136
PASS weighted private contractions, triangular feedback, suffix multiplicity and chunk fill
PASS GF(4) selectors on 1365 lists, 49 unpinned and 28 literal odd failures
PASS exact rectangular, rescaling, record, evaluator and polynomial batch budgets
PASS 9604 balanced widths, rational beta, minimax and half-exponent intervals
```
