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
declarations at trust level zero. The audit traverses the complete module
pool, including the compiler's tagged eliminators for the three inductive
families. The direct components and explicit kernel type hashes are checked
against the [signature record](BRIEF.md).

Eight isolated mutations test the local and imported opaque declarations,
a prefix edit, two commands inserted after main, two trailing commands
and a change from natural to real powers in `low_example`. Both audit modes
must reject every mutation. The separate foundation query is
`#print axioms RhoFloor.Track110.track110_master_capstone`.

The sealed inventory uses POSIX paths relative to the Lean project.
The verifier normalizes only its own digest field to 64 zeroes.
Stage 1 is executed unchanged with a 1 GiB address-space cap and niceness 10.
Its timing and memory output are checked for completion and omitted from the
deterministic report. The two verifier runs have empty stderr inside the
scope. The scope launcher writes its own transient unit ID outside the capture.

### Module audit

```text
PASS 200 kernel signatures match BRIEF.md and explicit type hashes
PASS direct proof constants and isDefEq 200/200
PASS 37 kernel definitions reachable from main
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
PASS 34 modules 500 entries 351 public 149 private, 500 distinct kernel names
PASS 200 source components + 1 capstone, 0 private source theorems, 50 public helpers
PASS direct proof constants and isDefEq 200/200
PASS 65 kernel definitions reachable from RhoFloor.Track110.track110_master_capstone
Closure 30100 constants, assumptions #[propext, Classical.choice, Quot.sound]
```

### Standalone audit

```text
PASS 200 kernel signatures match BRIEF.md and explicit type hashes
PASS direct proof constants and isDefEq 200/200
PASS 37 kernel definitions reachable from main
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
PASS 34 modules 500 entries 351 public 149 private, 500 distinct kernel names
PASS 200 source components + 1 capstone, 0 private source theorems, 50 public helpers
PASS direct proof constants and isDefEq 200/200
PASS 65 kernel definitions reachable from RhoFloor.Track110.track110_master_capstone
Closure 30100 constants, assumptions #[propext, Classical.choice, Quot.sound]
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
PASS 34 modules 500 entries 351 public 149 private, 500 distinct kernel names
PASS 200 source components + 1 capstone, 0 private source theorems, 50 public helpers
PASS direct proof constants and isDefEq 200/200
PASS 65 kernel definitions reachable from RhoFloor.Track110.track110_master_capstone
Closure 30100 constants, assumptions #[propext, Classical.choice, Quot.sound]
```

### Verifier run 1

```text
PASS CPU 2, one thread, 8 GiB, no swap, 2 frozen inputs, 40 sealed files
PASS 200 direct components, 66 non-entry definitions and 60 reachable Python functions
PASS 691 scanner controls and live counterparts, 44 path and hash controls
PASS 9610 unary projections, both obstructions, 401 cutoff checks and exact savings
PASS 4800 genuine joint affine images, 220 off-diagonal splices, 11 query branches
PASS unmodified frozen probe on CPU 2, all eight groups including 22980 translated pairs
PASS strict modules, elaboration and --run, kernel types, reachability and standard foundations
PASS 8 isolated Lean mutations rejected in both modes
```

### Verifier run 2

```text
PASS CPU 2, one thread, 8 GiB, no swap, 2 frozen inputs, 40 sealed files
PASS 200 direct components, 66 non-entry definitions and 60 reachable Python functions
PASS 691 scanner controls and live counterparts, 44 path and hash controls
PASS 9610 unary projections, both obstructions, 401 cutoff checks and exact savings
PASS 4800 genuine joint affine images, 220 off-diagonal splices, 11 query branches
PASS unmodified frozen probe on CPU 2, all eight groups including 22980 translated pairs
PASS strict modules, elaboration and --run, kernel types, reachability and standard foundations
PASS 8 isolated Lean mutations rejected in both modes
```
