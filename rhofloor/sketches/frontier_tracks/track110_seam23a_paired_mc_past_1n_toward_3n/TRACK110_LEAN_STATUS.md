# Track 110 · Lean status

The target is `RhoFloor.Frontier.Track110` on Lean 4.36.0 with the pinned
Mathlib release. Run from `rhofloor` inside the worktree. Each command below
uses the same scope. The verifier checks the CPU affinity, thread count,
cgroup memory limit and swap setting before launching any child processes.

```bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 2 env LEAN_NUM_THREADS=1 bash -lc 'lake build RhoFloor.Frontier.Track110'
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 2 env LEAN_NUM_THREADS=1 bash -lc 'python3 -W error -B sketches/frontier_tracks/track110_seam23a_paired_mc_past_1n_toward_3n/verify_track110.py'
```

The verifier elaborates every module with `-DautoImplicit=false`,
`-DrelaxedAutoImplicit=false` and `-DwarningAsError=true`. It runs Audit.lean
as a module and with `--run`. The extra runtime pass imports private
declarations at trust level zero. The audit independently enumerates kernel
names in `RhoFloor.Track110` after removing private prefixes. All 500 names
must belong to the 34 audited modules. The foundation traversal starts from
that complete namespace. The direct components and explicit kernel type
hashes are checked against the [signature record](BRIEF.md).

Full acceptance requires both the verifier's external SHA-256 source seal
with its audit token checks and the exact PASS transcripts below for module
elaboration and standalone execution. A `#exit` before `checkedSource` can
stop Lean before any in-file guard runs. A successful exit code alone cannot
establish that the audit ran.

The first command after imports checks the entire audit source. The final
command checks the parser position and end of input. The executable compares
the file with the validated source before importing modules. Both audit modes
reject eleven isolated mutations. These cover local and imported opaque
declarations, a prefix edit, two commands inserted after main, two trailing
commands, real powers in `low_example`, a namespace declaration from an
unlisted module and early exits before main and before the final command.
The separate foundation query is
`#print axioms RhoFloor.Track110.track110_master_capstone`.

For positive lengths, `unary_gap` reserves $\lceil\log_2 m\rceil$ via
`Nat.clog 2 m`. Lean checks valid instances at lengths 15 and 16. At
$m=N=16$ and $ε=3/8$, cost 10 and overhead 3 satisfy the first two bounds
but fail the reserve, and $13>16-4$. Scanner controls cover binding sites,
structure fields in braces and `where` blocks, match arms and their local
bindings, computed subscript keys, global and nonlocal resets, eager
comprehensions, collection mutations through aliases and decorator replacements.
The probe counts for `all one`, `all two` and
`random` must be 4096, 16384 and 2500 before the verifier reports their sum.

The sealed inventory uses POSIX paths relative to the Lean project.
The verifier normalizes only its own digest field to 64 zeroes.
The [verifier](verify_track110.py) records all 40 source digests and
the unchanged SHA-256 digests of the two Stage 1 inputs.
Stage 1 is executed unchanged with a 1 GiB address-space cap and niceness 10.
Its timing and memory output are checked for completion and omitted from the
deterministic report. The two verifier runs have empty stderr inside the
scope. The scope launcher writes its own transient unit ID outside the capture.

| Frozen input | SHA-256 |
| --- | --- |
| `SEAM_REPORT.md` | `55da1f858929f8ecc367fe1db6ed0ef1aef559c1029db0b953b1bd52d38bd154` |
| `probe_seam23a.py` | `8ff774ad4050690e2537c3913f3e779d2c17920a7f03a02787d007dd44671b90` |

### Module audit

```text
PASS 200 kernel signatures match BRIEF.md and explicit type hashes
PASS direct proof constants and isDefEq 200/200
PASS 39 kernel definitions reachable from main
PASS 200 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track110 1 0 1 1 0 1 0
RhoFloor.Frontier.Track110Assembly 7 5 12 7 0 7 4
RhoFloor.Frontier.Track110Base 4 1 5 4 0 4 1
RhoFloor.Frontier.Track110Benchmark 9 2 11 5 0 7 2
RhoFloor.Frontier.Track110Clock 21 6 27 11 0 17 6
RhoFloor.Frontier.Track110Coding 6 6 12 3 0 4 6
RhoFloor.Frontier.Track110Compiler 15 9 24 13 0 14 9
RhoFloor.Frontier.Track110Connections 9 0 9 8 0 9 0
RhoFloor.Frontier.Track110Cover 4 8 12 3 0 4 8
RhoFloor.Frontier.Track110Cyclic 10 2 12 10 0 10 2
RhoFloor.Frontier.Track110Descriptions 5 2 7 4 0 4 2
RhoFloor.Frontier.Track110Dispatch 7 3 10 7 0 7 3
RhoFloor.Frontier.Track110Filtration 23 7 30 7 0 8 7
RhoFloor.Frontier.Track110Guess 12 1 13 7 0 10 1
RhoFloor.Frontier.Track110Holder 10 9 19 7 0 9 9
RhoFloor.Frontier.Track110Images 9 7 16 6 0 6 7
RhoFloor.Frontier.Track110Isolation 9 8 17 3 0 5 8
RhoFloor.Frontier.Track110Mass 6 0 6 3 0 5 0
RhoFloor.Frontier.Track110Moment 29 1 30 5 0 10 1
RhoFloor.Frontier.Track110Pair 7 2 9 7 0 7 2
RhoFloor.Frontier.Track110Parity 8 9 17 7 0 7 9
RhoFloor.Frontier.Track110Return 16 20 36 10 0 12 20
RhoFloor.Frontier.Track110Reverse 10 4 14 4 0 6 4
RhoFloor.Frontier.Track110Routing 13 3 16 8 0 10 3
RhoFloor.Frontier.Track110Scan 4 1 5 2 0 3 1
RhoFloor.Frontier.Track110Splice 12 3 15 4 0 8 3
RhoFloor.Frontier.Track110Splits 11 3 14 7 0 10 3
RhoFloor.Frontier.Track110Trace 6 4 10 4 0 4 4
RhoFloor.Frontier.Track110Transfer 7 0 7 3 0 4 0
RhoFloor.Frontier.Track110Transform 5 4 9 5 0 5 4
RhoFloor.Frontier.Track110Unary 19 7 26 12 0 14 7
RhoFloor.Frontier.Track110Walsh 10 7 17 5 0 7 7
RhoFloor.Frontier.Track110Weights 21 2 23 4 0 7 2
RhoFloor.Frontier.Track110Width 6 3 9 5 0 6 3
PASS 500/500 namespace declarations, 0 outsiders
PASS 34 modules 500 entries 351 public 149 private, 500 distinct kernel names
PASS 200 source components + 1 capstone, 0 private source theorems, 50 public helpers
PASS direct proof constants and isDefEq 200/200
PASS 65 kernel definitions reachable from RhoFloor.Track110.track110_master_capstone
Closure 30105 constants, assumptions #[propext, Classical.choice, Quot.sound]
```

### Standalone audit

```text
PASS 200 kernel signatures match BRIEF.md and explicit type hashes
PASS direct proof constants and isDefEq 200/200
PASS 39 kernel definitions reachable from main
PASS 200 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track110 1 0 1 1 0 1 0
RhoFloor.Frontier.Track110Assembly 7 5 12 7 0 7 4
RhoFloor.Frontier.Track110Base 4 1 5 4 0 4 1
RhoFloor.Frontier.Track110Benchmark 9 2 11 5 0 7 2
RhoFloor.Frontier.Track110Clock 21 6 27 11 0 17 6
RhoFloor.Frontier.Track110Coding 6 6 12 3 0 4 6
RhoFloor.Frontier.Track110Compiler 15 9 24 13 0 14 9
RhoFloor.Frontier.Track110Connections 9 0 9 8 0 9 0
RhoFloor.Frontier.Track110Cover 4 8 12 3 0 4 8
RhoFloor.Frontier.Track110Cyclic 10 2 12 10 0 10 2
RhoFloor.Frontier.Track110Descriptions 5 2 7 4 0 4 2
RhoFloor.Frontier.Track110Dispatch 7 3 10 7 0 7 3
RhoFloor.Frontier.Track110Filtration 23 7 30 7 0 8 7
RhoFloor.Frontier.Track110Guess 12 1 13 7 0 10 1
RhoFloor.Frontier.Track110Holder 10 9 19 7 0 9 9
RhoFloor.Frontier.Track110Images 9 7 16 6 0 6 7
RhoFloor.Frontier.Track110Isolation 9 8 17 3 0 5 8
RhoFloor.Frontier.Track110Mass 6 0 6 3 0 5 0
RhoFloor.Frontier.Track110Moment 29 1 30 5 0 10 1
RhoFloor.Frontier.Track110Pair 7 2 9 7 0 7 2
RhoFloor.Frontier.Track110Parity 8 9 17 7 0 7 9
RhoFloor.Frontier.Track110Return 16 20 36 10 0 12 20
RhoFloor.Frontier.Track110Reverse 10 4 14 4 0 6 4
RhoFloor.Frontier.Track110Routing 13 3 16 8 0 10 3
RhoFloor.Frontier.Track110Scan 4 1 5 2 0 3 1
RhoFloor.Frontier.Track110Splice 12 3 15 4 0 8 3
RhoFloor.Frontier.Track110Splits 11 3 14 7 0 10 3
RhoFloor.Frontier.Track110Trace 6 4 10 4 0 4 4
RhoFloor.Frontier.Track110Transfer 7 0 7 3 0 4 0
RhoFloor.Frontier.Track110Transform 5 4 9 5 0 5 4
RhoFloor.Frontier.Track110Unary 19 7 26 12 0 14 7
RhoFloor.Frontier.Track110Walsh 10 7 17 5 0 7 7
RhoFloor.Frontier.Track110Weights 21 2 23 4 0 7 2
RhoFloor.Frontier.Track110Width 6 3 9 5 0 6 3
PASS 500/500 namespace declarations, 0 outsiders
PASS 34 modules 500 entries 351 public 149 private, 500 distinct kernel names
PASS 200 source components + 1 capstone, 0 private source theorems, 50 public helpers
PASS direct proof constants and isDefEq 200/200
PASS 65 kernel definitions reachable from RhoFloor.Track110.track110_master_capstone
Closure 30105 constants, assumptions #[propext, Classical.choice, Quot.sound]
PASS 200 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track110 1 0 1 1 0 1 0
RhoFloor.Frontier.Track110Assembly 7 5 12 7 0 7 4
RhoFloor.Frontier.Track110Base 4 1 5 4 0 4 1
RhoFloor.Frontier.Track110Benchmark 9 2 11 5 0 7 2
RhoFloor.Frontier.Track110Clock 21 6 27 11 0 17 6
RhoFloor.Frontier.Track110Coding 6 6 12 3 0 4 6
RhoFloor.Frontier.Track110Compiler 15 9 24 13 0 14 9
RhoFloor.Frontier.Track110Connections 9 0 9 8 0 9 0
RhoFloor.Frontier.Track110Cover 4 8 12 3 0 4 8
RhoFloor.Frontier.Track110Cyclic 10 2 12 10 0 10 2
RhoFloor.Frontier.Track110Descriptions 5 2 7 4 0 4 2
RhoFloor.Frontier.Track110Dispatch 7 3 10 7 0 7 3
RhoFloor.Frontier.Track110Filtration 23 7 30 7 0 8 7
RhoFloor.Frontier.Track110Guess 12 1 13 7 0 10 1
RhoFloor.Frontier.Track110Holder 10 9 19 7 0 9 9
RhoFloor.Frontier.Track110Images 9 7 16 6 0 6 7
RhoFloor.Frontier.Track110Isolation 9 8 17 3 0 5 8
RhoFloor.Frontier.Track110Mass 6 0 6 3 0 5 0
RhoFloor.Frontier.Track110Moment 29 1 30 5 0 10 1
RhoFloor.Frontier.Track110Pair 7 2 9 7 0 7 2
RhoFloor.Frontier.Track110Parity 8 9 17 7 0 7 9
RhoFloor.Frontier.Track110Return 16 20 36 10 0 12 20
RhoFloor.Frontier.Track110Reverse 10 4 14 4 0 6 4
RhoFloor.Frontier.Track110Routing 13 3 16 8 0 10 3
RhoFloor.Frontier.Track110Scan 4 1 5 2 0 3 1
RhoFloor.Frontier.Track110Splice 12 3 15 4 0 8 3
RhoFloor.Frontier.Track110Splits 11 3 14 7 0 10 3
RhoFloor.Frontier.Track110Trace 6 4 10 4 0 4 4
RhoFloor.Frontier.Track110Transfer 7 0 7 3 0 4 0
RhoFloor.Frontier.Track110Transform 5 4 9 5 0 5 4
RhoFloor.Frontier.Track110Unary 19 7 26 12 0 14 7
RhoFloor.Frontier.Track110Walsh 10 7 17 5 0 7 7
RhoFloor.Frontier.Track110Weights 21 2 23 4 0 7 2
RhoFloor.Frontier.Track110Width 6 3 9 5 0 6 3
PASS 500/500 namespace declarations, 0 outsiders
PASS 34 modules 500 entries 351 public 149 private, 500 distinct kernel names
PASS 200 source components + 1 capstone, 0 private source theorems, 50 public helpers
PASS direct proof constants and isDefEq 200/200
PASS 65 kernel definitions reachable from RhoFloor.Track110.track110_master_capstone
Closure 30105 constants, assumptions #[propext, Classical.choice, Quot.sound]
```

### Verifier run 1

```text
PASS CPU 2, one thread, 8 GiB, no swap, 2 frozen inputs, 40 sealed files
PASS 200 direct components, 67 non-entry definitions and 68 reachable Python functions
PASS 774 scanner controls and live counterparts, 44 path and hash controls
PASS 9610 unary projections, both obstructions, 401 cutoff checks and exact savings
PASS 4800 genuine joint affine images, 220 off-diagonal splices, 11 query branches
PASS unmodified frozen probe on CPU 2, all eight groups including 22980 translated pairs
PASS zeroed translated pair counts rejected
PASS strict modules, elaboration and --run, kernel types, reachability and standard foundations
PASS 11 isolated Lean mutations rejected in both modes and binary ceiling examples checked
```

### Verifier run 2

```text
PASS CPU 2, one thread, 8 GiB, no swap, 2 frozen inputs, 40 sealed files
PASS 200 direct components, 67 non-entry definitions and 68 reachable Python functions
PASS 774 scanner controls and live counterparts, 44 path and hash controls
PASS 9610 unary projections, both obstructions, 401 cutoff checks and exact savings
PASS 4800 genuine joint affine images, 220 off-diagonal splices, 11 query branches
PASS unmodified frozen probe on CPU 2, all eight groups including 22980 translated pairs
PASS zeroed translated pair counts rejected
PASS strict modules, elaboration and --run, kernel types, reachability and standard foundations
PASS 11 isolated Lean mutations rejected in both modes and binary ceiling examples checked
```
