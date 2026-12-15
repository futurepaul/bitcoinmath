# Track 91 · Lean status

**Verified locally on `explore/leap-16a-return-fare` with Lean 4.36.0.** The Stage 1 base is `81dd2c07ca76f6e4ee0528fdf6e4ff6fb2964e1d`. Only Track 91 files are added. The existing root import list and both blueprint files are unchanged.

| Frozen input under `sketches/blueprints/leap_16a_return_fare` | SHA-256 |
|---|---|
| LEAP_REPORT.md | `1d93d8b7351cdd230284d4ca25e0dfae8f7e3ec697c81b6a838d864e221b1850` |
| probe_leap16a.py | `501078fe48c6badb114eb15737fa203f5a207909b8629271d583f0cbec029a99` |

## Verification scope

* The targeted build and all 19 strict library checks succeeded. Each strict library invocation produced empty stdout and no Lean diagnostics. The standalone audit elaborates with the same strict flags.
* The kernel audit imports all module data with private bodies and zero trust. It checks module membership, each ledger row, canonical types and values, and the distinct name count. It compares every conjunction leaf with the complete component type and requires a direct constant proof. The dependency walker traverses every library declaration, including generated helpers. The separate reachability walks start at the capstone and at the audit's main function.
* The final elaborator command parses the term after the keyword through the end of the file, independently reparses the entire command and checks its end position, then checks the standalone definitions. Temporary tests with an unused preceding definition, an appended declaration and an appended command all failed as intended.
* The independent verifier adapts the Track 86 source scanners. It tracks Python rebinding through comprehensions, guarded patterns, exception handlers, calls that overwrite globals, and destructured aliases. The Lean scanner accounts for nested binder patterns, tactic arms, character literals and receiver shadowing. Both scanners have positive and negative controls. The count of 103 non-entry definitions includes 95 library definitions and 8 audit helpers. The audit reachability count of 9 includes main.
* The verifier checks signature names and order and compares the documents against the recorded signatures using SHA-256. It hashes the exact contents of six fenced blocks, including their final newlines. These are the two Lean drivers and two outputs in [BRIEF.md](BRIEF.md) and the public and private signatures in [PROOF_DRAFT.md](PROOF_DRAFT.md). It neither executes the blueprint nor invokes Lean.
* The finite replays and the kernel results are separate. The model qualifications and the hypotheses for each theorem are recorded in [BRIEF.md](BRIEF.md) and [PROOF_DRAFT.md](PROOF_DRAFT.md).

## Library inventory

The module prefix is `RhoFloor.Frontier.`. Lines include comments and blank lines. Defs counts source definitions and abbreviations. The next two columns count source theorems including the umbrella theorem. The last three columns count all module entries, including generated declarations and the gate relation.

| Module | LOC | Defs | Public proofs | Private proofs | Public entries | Private entries | All entries |
|---|---:|---:|---:|---:|---:|---:|---:|
| Track91 | 303 | 0 | 1 | 0 | 1 | 0 | 1 |
| Track91Blocks | 189 | 12 | 13 | 0 | 34 | 1 | 35 |
| Track91Borrow | 215 | 12 | 6 | 4 | 22 | 18 | 40 |
| Track91Budgets | 159 | 4 | 5 | 4 | 14 | 13 | 27 |
| Track91Copies | 82 | 0 | 5 | 0 | 5 | 0 | 5 |
| Track91Dual | 162 | 4 | 5 | 3 | 13 | 13 | 26 |
| Track91Fourier | 180 | 5 | 12 | 2 | 23 | 10 | 33 |
| Track91Gates | 179 | 9 | 11 | 1 | 36 | 3 | 39 |
| Track91History | 100 | 0 | 3 | 1 | 3 | 8 | 11 |
| Track91Masks | 204 | 7 | 17 | 1 | 49 | 7 | 56 |
| Track91Packing | 149 | 10 | 7 | 1 | 20 | 7 | 27 |
| Track91Plant | 135 | 3 | 7 | 3 | 11 | 9 | 20 |
| Track91Prices | 54 | 2 | 2 | 1 | 4 | 1 | 5 |
| Track91Rank | 172 | 0 | 11 | 0 | 12 | 4 | 16 |
| Track91SlotRank | 100 | 3 | 3 | 0 | 9 | 18 | 27 |
| Track91Spatial | 165 | 20 | 19 | 0 | 54 | 8 | 62 |
| Track91Substitution | 180 | 1 | 8 | 0 | 10 | 3 | 13 |
| Track91Trace | 119 | 3 | 2 | 4 | 5 | 4 | 9 |
| Track91Unequal | 150 | 0 | 2 | 4 | 3 | 6 | 9 |
| Total | 2997 | 95 | 139 | 29 | 328 | 133 | 461 |

## Reproduction

Run from the `rhofloor` directory. The direct strict checks use the search path obtained from the scoped Lake invocation. Systemd's scope identifiers are on stderr. Each output block below contains the complete stdout of the indicated command.

```bash
set -e
function track91_lean_scope() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0 env LEAN_NUM_THREADS=1 "$@"
}
D=sketches/frontier_tracks/track91_leap16a_all_b_mc_and_spatial_repair
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
track91_lean_scope lake build RhoFloor.Frontier.Track91
search_path=$(track91_lean_scope lake env printenv LEAN_PATH)
for f in RhoFloor/Frontier/Track91*.lean
do
  track91_lean_scope env LEAN_PATH="$search_path" lean "${strict[@]}" "$f"
done
track91_lean_scope lake env lean "${strict[@]}" "$D/Audit.lean"
track91_lean_scope lake env lean "${strict[@]}" --run "$D/Audit.lean"
track91_lean_scope lake env lean --run scripts/Axioms.lean RhoFloor/Frontier/Track91*.lean
taskset -c 0 python3 -W error -B "$D/verify_track91.py"
```

## Targeted Lake build

```text
Build completed successfully (18449 jobs).
```

## Strict Audit.lean elaboration

```text
PASS 9 ranged definitions reachable from main
```

## Audit.lean via --run

```text
PASS 9 ranged definitions reachable from main
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track91 1 0 1 1 0 1 0
RhoFloor.Frontier.Track91Blocks 34 1 35 13 0 22 1
RhoFloor.Frontier.Track91Borrow 22 18 40 6 4 13 15
RhoFloor.Frontier.Track91Budgets 14 13 27 5 4 10 13
RhoFloor.Frontier.Track91Copies 5 0 5 5 0 5 0
RhoFloor.Frontier.Track91Dual 13 13 26 5 3 9 13
RhoFloor.Frontier.Track91Fourier 23 10 33 12 2 18 10
RhoFloor.Frontier.Track91Gates 36 3 39 11 1 12 3
RhoFloor.Frontier.Track91History 3 8 11 3 1 3 8
RhoFloor.Frontier.Track91Masks 49 7 56 17 1 31 5
RhoFloor.Frontier.Track91Packing 20 7 27 7 1 10 7
RhoFloor.Frontier.Track91Plant 11 9 20 7 3 8 8
RhoFloor.Frontier.Track91Prices 4 1 5 2 1 2 1
RhoFloor.Frontier.Track91Rank 12 4 16 11 0 12 4
RhoFloor.Frontier.Track91SlotRank 9 18 27 3 0 6 18
RhoFloor.Frontier.Track91Spatial 54 8 62 19 0 34 5
RhoFloor.Frontier.Track91Substitution 10 3 13 8 0 9 3
RhoFloor.Frontier.Track91Trace 5 4 9 2 4 2 4
RhoFloor.Frontier.Track91Unequal 3 6 9 2 4 3 6
PASS 19 modules 461 entries 328 public 133 private, 461 distinct kernel names
PASS 138 source components + 1 capstone, 29 private source theorems, 71 public helpers
PASS direct proof constants and isDefEq 138/138
PASS 95 ranged definitions reachable from RhoFloor.Track91.track91_master_capstone
Closure 21442 constants, assumptions #[propext, Classical.choice, Quot.sound]
```

## scripts/Axioms.lean

```text
RhoFloor.Frontier.Track91: 1 decls checked, bad=0
RhoFloor.Frontier.Track91Blocks: 35 decls checked, bad=0
RhoFloor.Frontier.Track91Borrow: 40 decls checked, bad=0
RhoFloor.Frontier.Track91Budgets: 27 decls checked, bad=0
RhoFloor.Frontier.Track91Copies: 5 decls checked, bad=0
RhoFloor.Frontier.Track91Dual: 26 decls checked, bad=0
RhoFloor.Frontier.Track91Fourier: 33 decls checked, bad=0
RhoFloor.Frontier.Track91Gates: 39 decls checked, bad=0
RhoFloor.Frontier.Track91History: 11 decls checked, bad=0
RhoFloor.Frontier.Track91Masks: 56 decls checked, bad=0
RhoFloor.Frontier.Track91Packing: 27 decls checked, bad=0
RhoFloor.Frontier.Track91Plant: 20 decls checked, bad=0
RhoFloor.Frontier.Track91Prices: 5 decls checked, bad=0
RhoFloor.Frontier.Track91Rank: 16 decls checked, bad=0
RhoFloor.Frontier.Track91SlotRank: 27 decls checked, bad=0
RhoFloor.Frontier.Track91Spatial: 62 decls checked, bad=0
RhoFloor.Frontier.Track91Substitution: 13 decls checked, bad=0
RhoFloor.Frontier.Track91Trace: 9 decls checked, bad=0
RhoFloor.Frontier.Track91Unequal: 9 decls checked, bad=0
TOTAL: 19 modules, 461 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

## verify_track91.py

```text
PASS CPU 0, hashes 2/2, 19 modules plus Audit, raw bans 0, unused Python functions 0
PASS 138 public components plus capstone, 103 non-entry definitions and abbreviations, unused 0
PASS signatures 138 public, 29 private, expanded capstone, 6/6 SHA-256 blocks
PASS 240 category-checked negative controls
PASS B2 all 172, 363 XOR + 180 AND <= 71N, failure 0x15
PASS B3 all 988, 459 XOR + 198 AND <= 89N, failure 0x55
PASS N=9 spatial identity and radius all 262144 words
PASS mask matrices and GF(2) ranks through 64 slots
PASS both Fourier signs, sharp witnesses in dimensions 1 through 7
PASS 5b/6b/4b arithmetic through 64 copies, borrowing truth table and history ranks
PASS rank routing all 65536 masks and labelled edge trap counts
```
