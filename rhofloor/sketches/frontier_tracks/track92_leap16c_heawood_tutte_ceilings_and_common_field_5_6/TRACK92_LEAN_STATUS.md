# Track 92 · Lean status

Verified on the Linux worktree for `explore/leap-16c-echo-atlas`, with the Stage 1 inputs from `74e80ac5cd02f70f102156d4371361c281df2f63` and the library from `860c7abe6bb476808e78f2e3b6a58a6c3ee1f086`. The toolchain is `leanprover/lean4:v4.36.0`. The umbrella is imported explicitly. No existing library file, root import or build setting changed.

| Check | Result |
|---|---|
| Targeted Lake build | Passed for RhoFloor.Frontier.Track92 |
| Strict elaboration | 27 of 27 library files plus Audit.lean passed |
| Component coverage | 124 of 124 direct constants with definitionally equal types and exact matches to the recorded signatures |
| Library reachability | 184 of 184 ranged definitions reached from the capstone |
| Audit reachability | 9 of 9 ranged definitions reached from main |
| Kernel inventory | 1,711 entries across 27 modules, 1,710 distinct names |
| Dependency closure | 28,861 constants and exactly propext, Classical.choice, Quot.sound |
| Independent verification | All four finite replays and 261 negative controls passed |
| Source and document integrity | 27 library modules, Audit.lean and both complete documents match their SHA-256 digests |
| Frozen Stage 1 inputs | Both SHA-256 digests match |

## Reproduction

From the rhofloor directory, use a user scope for each Lean or Lake command. The strict module loop uses the search path obtained from the project. The commands below reproduce the checks. Systemd's scope announcements go to stderr. The four stdout sections below preserve the original bytes between the fences, including the final newline.

```bash
set -e
T=sketches/frontier_tracks/track92_leap16c_heawood_tutte_ceilings_and_common_field_5_6
limitedLean() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 "$@"
}
limitedLean lake build RhoFloor.Frontier.Track92
LEAN_PATH="$(limitedLean lake env printenv LEAN_PATH)"
export LEAN_PATH
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
for module in RhoFloor/Frontier/Track92*.lean
do
  limitedLean lean "${strict[@]}" "$module"
done
limitedLean lake env lean "${strict[@]}" "$T/Audit.lean"
limitedLean lake env lean "${strict[@]}" --run "$T/Audit.lean"
limitedLean lake env lean --run scripts/Axi"oms".lean RhoFloor/Frontier/Track92*.lean
taskset -c 1 python3 -W error -B "$T/verify_track92.py"
```

## Inventory

LOC counts physical lines including blank lines. The entry counts come from module data with private imports enabled. The two theorem columns count source theorems, excluding generated projections. The final two columns count all theorem entries. The public source count includes the umbrella. Module names omit the common RhoFloor.Frontier prefix.

| Module | LOC | Public | Private | Entries | Public source theorems | Private source theorems | Public theorem entries | Private theorem entries |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Track92 | 284 | 1 | 0 | 1 | 1 | 0 | 1 | 0 |
| Track92Binary | 101 | 34 | 6 | 40 | 2 | 2 | 27 | 6 |
| Track92Boards | 24 | 3 | 0 | 3 | 0 | 0 | 0 | 0 |
| Track92Cages | 98 | 13 | 9 | 22 | 8 | 0 | 8 | 9 |
| Track92Causal | 262 | 55 | 13 | 68 | 4 | 2 | 21 | 12 |
| Track92Characteristic | 183 | 12 | 7 | 19 | 8 | 1 | 9 | 7 |
| Track92Geometry | 424 | 41 | 3 | 44 | 3 | 0 | 12 | 3 |
| Track92Heawood | 375 | 3 | 78 | 81 | 3 | 56 | 3 | 78 |
| Track92History | 163 | 42 | 10 | 52 | 7 | 0 | 18 | 10 |
| Track92Incidence | 78 | 21 | 3 | 24 | 3 | 0 | 3 | 3 |
| Track92Linear | 111 | 27 | 0 | 27 | 2 | 0 | 10 | 0 |
| Track92Masks | 176 | 28 | 6 | 34 | 12 | 0 | 15 | 6 |
| Track92Ordinary | 83 | 21 | 3 | 24 | 1 | 0 | 18 | 3 |
| Track92Packing | 122 | 35 | 3 | 38 | 6 | 0 | 13 | 3 |
| Track92Pad | 122 | 17 | 11 | 28 | 8 | 0 | 11 | 11 |
| Track92Pairs | 100 | 15 | 5 | 20 | 6 | 0 | 10 | 5 |
| Track92Point | 130 | 14 | 11 | 25 | 7 | 1 | 7 | 11 |
| Track92Quartets | 145 | 76 | 12 | 88 | 1 | 6 | 11 | 12 |
| Track92Rank | 236 | 11 | 9 | 20 | 4 | 4 | 8 | 9 |
| Track92Reduce | 756 | 2 | 808 | 810 | 1 | 369 | 2 | 808 |
| Track92Residual | 131 | 12 | 7 | 19 | 6 | 0 | 7 | 7 |
| Track92Scalar | 181 | 34 | 10 | 44 | 6 | 7 | 16 | 9 |
| Track92Spaces | 127 | 88 | 3 | 91 | 7 | 0 | 36 | 3 |
| Track92Symmetry | 126 | 27 | 1 | 28 | 2 | 1 | 9 | 1 |
| Track92Tutte | 105 | 10 | 3 | 13 | 6 | 0 | 8 | 3 |
| Track92Twist | 101 | 19 | 16 | 35 | 6 | 0 | 6 | 16 |
| Track92Views | 126 | 13 | 0 | 13 | 5 | 0 | 6 | 0 |
| Total | 4870 | 674 | 1037 | 1711 | 125 | 449 | 295 | 1035 |

Lean records the generated equation `RhoFloor.Track92.block.eq_1` twice. The audit compares every entry with the canonical kernel declaration and requires this single duplicate with identical type and body. It checks a fixed inventory for each module, discovers all source theorem leaves by declaration range, and follows the precise capstone proof tree. Its reachability pass includes type and body dependencies, private intermediates, and ranged nonprojection definitions. The larger dependency traversal starts from all entries and also visits recursor rules and constructors.

During elaboration, the audit imports the umbrella and walks the capstone proof from left to right. It renders each component name and kernel type with the brief's namespace and printer settings. The 124 signatures must consume the entire component section of the recorded stdout in BRIEF.md byte for byte. After a scratch rebuild of the cages module and umbrella with an extra False premise, the audit failed at heawood_shannon. Changing the recorded 5/6 to 7/6 in a separate test failed at vector_capacity.

The final elaborator command enforces end of input by parsing the final body from the reference tail and checking the complete command against the source file. It then checks the audit program's own definitions. In separate test copies the elaborator rejected both an extra definition before main and a trailing command after the final check.

Before running the finite checks, Python verifies the exact source set and hashes all 28 Lean files and the full bytes of BRIEF.md and PROOF_DRAFT.md. The full documents include the expanded conjunction and all theorem blocks. Independent scratch copies of the weakened source and both altered documents each failed the corresponding digest check.

The Python scanner separately counts explicit def and abbrev declarations other than main, including those of Audit.lean. It checks imports, lexical scope, sequential rebinding and literal masks. Both Lean lambda arrows introduce local bindings. The Python analysis follows unpacked aliases and bound methods, keeps per-instance writes separate from class attributes, and merges caller-visible writes across ordinary return paths. It carries loop and return exits through finalizers and accounts for filter evaluation, failed guards and exception prefixes. Its count differs from Lean's ranged definition count, which also covers instances. The independent finite verifier reads the two frozen Python tuple constants with literal evaluation. It executes neither the probe nor Lean. It reconstructs incidences, orbits, connected components, weighted rows, slot spans and window laws. The scanner is a source check for these files. The kernel pass checks the actual imported declarations.

## Frozen inputs

| File in sketches/blueprints/leap_16c_echo_atlas | SHA-256 |
|---|---|
| LEAP_REPORT.md | `c4052a185c76639a39b02e8359887e2f83277316e86dc81b15476fbdd381b3c1` |
| probe_leap16c.py | `9dfbf62d5926ddf8b30fb6fccbfd1c5891415867bc221a2e3301ba0064adf80a` |

## Strict Audit.lean elaboration stdout

```text
PASS 124 kernel signatures match BRIEF.md
PASS 9 ranged definitions reachable from main
```

## Audit.lean with --run stdout

```text
PASS 124 kernel signatures match BRIEF.md
PASS 9 ranged definitions reachable from main
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track92 1 0 1 1 0 1 0
RhoFloor.Frontier.Track92Binary 34 6 40 2 2 27 6
RhoFloor.Frontier.Track92Boards 3 0 3 0 0 0 0
RhoFloor.Frontier.Track92Cages 13 9 22 8 0 8 9
RhoFloor.Frontier.Track92Causal 55 13 68 4 2 21 12
RhoFloor.Frontier.Track92Characteristic 12 7 19 8 1 9 7
RhoFloor.Frontier.Track92Geometry 41 3 44 3 0 12 3
RhoFloor.Frontier.Track92Heawood 3 78 81 3 56 3 78
RhoFloor.Frontier.Track92History 42 10 52 7 0 18 10
RhoFloor.Frontier.Track92Incidence 21 3 24 3 0 3 3
RhoFloor.Frontier.Track92Linear 27 0 27 2 0 10 0
RhoFloor.Frontier.Track92Masks 28 6 34 12 0 15 6
RhoFloor.Frontier.Track92Ordinary 21 3 24 1 0 18 3
RhoFloor.Frontier.Track92Packing 35 3 38 6 0 13 3
RhoFloor.Frontier.Track92Pad 17 11 28 8 0 11 11
RhoFloor.Frontier.Track92Pairs 15 5 20 6 0 10 5
RhoFloor.Frontier.Track92Point 14 11 25 7 1 7 11
RhoFloor.Frontier.Track92Quartets 76 12 88 1 6 11 12
RhoFloor.Frontier.Track92Rank 11 9 20 4 4 8 9
RhoFloor.Frontier.Track92Reduce 2 808 810 1 369 2 808
RhoFloor.Frontier.Track92Residual 12 7 19 6 0 7 7
RhoFloor.Frontier.Track92Scalar 34 10 44 6 7 16 9
RhoFloor.Frontier.Track92Spaces 88 3 91 7 0 36 3
RhoFloor.Frontier.Track92Symmetry 27 1 28 2 1 9 1
RhoFloor.Frontier.Track92Tutte 10 3 13 6 0 8 3
RhoFloor.Frontier.Track92Twist 19 16 35 6 0 6 16
RhoFloor.Frontier.Track92Views 13 0 13 5 0 6 0
PASS 27 modules 1711 entries 674 public 1037 private, 1710 distinct kernel names
Repeated RhoFloor.Track92.block.eq_1 ×2 with identical types and bodies
PASS 124 source components + 1 capstone, 449 private source theorems, 170 public helpers
PASS direct proof constants and isDefEq 124/124
PASS 184 ranged definitions reachable from RhoFloor.Track92.track92_master_capstone
Closure 28861 constants, assumptions #[propext, Classical.choice, Quot.sound]
```

## Dependency scan stdout

```text
RhoFloor.Frontier.Track92: 1 decls checked, bad=0
RhoFloor.Frontier.Track92Binary: 40 decls checked, bad=0
RhoFloor.Frontier.Track92Boards: 3 decls checked, bad=0
RhoFloor.Frontier.Track92Cages: 22 decls checked, bad=0
RhoFloor.Frontier.Track92Causal: 68 decls checked, bad=0
RhoFloor.Frontier.Track92Characteristic: 19 decls checked, bad=0
RhoFloor.Frontier.Track92Geometry: 44 decls checked, bad=0
RhoFloor.Frontier.Track92Heawood: 81 decls checked, bad=0
RhoFloor.Frontier.Track92History: 52 decls checked, bad=0
RhoFloor.Frontier.Track92Incidence: 24 decls checked, bad=0
RhoFloor.Frontier.Track92Linear: 27 decls checked, bad=0
RhoFloor.Frontier.Track92Masks: 34 decls checked, bad=0
RhoFloor.Frontier.Track92Ordinary: 24 decls checked, bad=0
RhoFloor.Frontier.Track92Packing: 38 decls checked, bad=0
RhoFloor.Frontier.Track92Pad: 28 decls checked, bad=0
RhoFloor.Frontier.Track92Pairs: 20 decls checked, bad=0
RhoFloor.Frontier.Track92Point: 25 decls checked, bad=0
RhoFloor.Frontier.Track92Quartets: 88 decls checked, bad=0
RhoFloor.Frontier.Track92Rank: 20 decls checked, bad=0
RhoFloor.Frontier.Track92Reduce: 810 decls checked, bad=0
RhoFloor.Frontier.Track92Residual: 19 decls checked, bad=0
RhoFloor.Frontier.Track92Scalar: 44 decls checked, bad=0
RhoFloor.Frontier.Track92Spaces: 91 decls checked, bad=0
RhoFloor.Frontier.Track92Symmetry: 28 decls checked, bad=0
RhoFloor.Frontier.Track92Tutte: 13 decls checked, bad=0
RhoFloor.Frontier.Track92Twist: 35 decls checked, bad=0
RhoFloor.Frontier.Track92Views: 13 decls checked, bad=0
TOTAL: 27 modules, 1711 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

## verify_track92.py stdout

```text
PASS 336 permutations, 146 orbits, old point gaps 30/256, 9/256 and 432/256
PASS 47 rows, 168*(36900499 B - 9942840 M)
PASS 10 cuts, 30 quartets, 180 pair replays, 60 stars, 120 triples twice, 108/883
PASS F3 45 pairs, 120 triples, identical 8192-byte ranks, twisted cycle impossible
PASS F2 code B=5 M=6, all local spans and receivers on both boards
PASS F11 window ranks and common marginals, 0 versus 11 starting pads at difference 1
PASS CPU 1, hashes 2/2 frozen + 30 pinned, 27 modules plus Audit, raw bans 0, unused Python functions 0
PASS 124 public components plus capstone, 178 non-entry definitions and abbreviations, unused 0
PASS 261 category-checked negative controls
```
