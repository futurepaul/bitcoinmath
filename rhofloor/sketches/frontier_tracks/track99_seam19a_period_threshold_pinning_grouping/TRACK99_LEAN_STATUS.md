# Track 99 · Lean status

Verified on Linux with Lean 4.36.0, branch
`explore/seam-19a-adaptive-period-summaries-3n-influence`, using Stage 1
base `226f172e1d6f3010dd36a05c5c20de41909bbcef`. The root import list and
project settings are unchanged. The entry point is
`RhoFloor.Track99.track99_master_capstone`.

| Check | Observed result |
|---|---|
| Targeted build | Passed |
| Strict elaboration | 20 library files and Audit.lean, zero warnings |
| Proof coverage | 153 distinct components, each a direct constant with the expected conjunct type |
| Source agreement | All 153 printed signatures and kernel type hashes matched |
| Reachability | 25 library definitions from the capstone and 34 audit definitions from main |
| Foundation | 307 declarations across 20 modules, 26,790 constants in the closure |
| Independent check | Four finite replays, 411 negative controls, plus positive scope controls |
| Integrity | Two frozen files and all 23 pinned sources and documents matched SHA-256 |

Read the [brief](BRIEF.md) and [proof draft](PROOF_DRAFT.md) for the scope.
The finite theorems retain explicit hypotheses on sampler counts, padding and
the grouping construction. The audit validates the statements as printed.
It does not establish the unbounded sampler hypotheses or constitute a Stage 3 review.

## Reproduction

Run from the rhofloor directory. The Python checker uses the standard library
and the Python 3.14 AST and bytecode interfaces. Each command runs on CPU 3
in a user scope with 8 GiB of memory, no swap and one Lean thread. The
foundation script is the repository script, targeted at every Track 99 file.

```bash
set -eu
T=sketches/frontier_tracks/track99_seam19a_period_threshold_pinning_grouping
track99Limited() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 3 env LEAN_NUM_THREADS=1 "$@"
}
track99Limited lake build RhoFloor.Frontier.Track99
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
for module in RhoFloor/Frontier/Track99*.lean
do
  track99Limited lake env lean "${strict[@]}" "$module"
done
track99Limited lake env lean "${strict[@]}" "$T/Audit.lean"
track99Limited lake env lean "${strict[@]}" --run "$T/Audit.lean"
track99Limited lake env lean --run scripts/Axioms.lean RhoFloor/Frontier/Track99*.lean
track99Limited python3 -W error -B "$T/verify_track99.py"
```

The final build was incremental. Lake's per-job progress can change on a cold build.
The scope announcements go to stderr. Each stdout fence below contains the
original bytes through the final newline. The per-file library loop had empty stdout.

## Checks on altered copies

The audit reads each kernel type and hashes its complete constructor representation,
including implicit arguments and universes. It checks the paired text length and
hash, reproduces the printed signature in the elaborator, walks the proof and
compares all conjuncts by definitional equality. The runtime also checks the
signature and kernel pins after reimporting the modules at private visibility
and trust level zero. The elaborator checks local definitions from main and
requires the parsed final command to consume the file.

In an isolated copy, both strict elaboration and execution rejected each of
the ten alterations below. The library changes were built successfully before
testing the audit. The original worktree remained unchanged by these tests.

| Alteration | Observed guard in both modes |
|---|---|
| Change bad from real to natural in fit_correlation | Explicit kernel type mismatch |
| Insert an extra False premise in fit_correlation | Explicit kernel type mismatch |
| Alter one recorded signature | BRIEF.md signature mismatch |
| Insert an unused private definition or opaque constant before main | Unreachable definition |
| Append a private definition, private opaque constant or evaluation command | Final body parser required end of input |
| Append a private definition or opaque constant to the moments library | Module inventory mismatch |

Python checks whole-file digests before scanning. Its static analysis covers the
specified binder and control-flow cases. The fixtures exercise shadowing, aliases,
imports, writes through calls, guarded patterns, short-circuit evaluation,
finalizers and live receivers. The scanners are checks for the source conventions
in this track. The Lean dependency traversal uses the kernel declarations.

## Frozen files

| Input | SHA-256 |
|---|---|
| SEAM_REPORT.md | `dc980f1b74f6d1e149a7bd70288b9de6ebd8ebe51201010d3bc18156ed46c05f` |
| probe_seam19a.py | `49caa328f5a44ebb3a0dda45ec41e179f0360c70ac1829f4fde8165fba803fd8` |

## Module inventory

The source columns count ranged theorem declarations excluding projections.
The final two columns count all theorem entries, including generated helpers.
Physical line counts include blank lines.

| Module | Lines | Public | Private | Total | Public source | Private source | Public theorem entries | Private theorem entries |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Track99 | 335 | 1 | 0 | 1 | 1 | 0 | 1 | 0 |
| Track99Checks | 90 | 11 | 0 | 11 | 11 | 0 | 11 | 0 |
| Track99Circuit | 131 | 13 | 7 | 20 | 5 | 0 | 9 | 7 |
| Track99Cover | 174 | 10 | 3 | 13 | 8 | 1 | 9 | 3 |
| Track99Flats | 94 | 10 | 1 | 11 | 4 | 0 | 7 | 1 |
| Track99Fourier | 170 | 13 | 6 | 19 | 11 | 0 | 12 | 6 |
| Track99Growth | 182 | 14 | 11 | 25 | 10 | 0 | 11 | 11 |
| Track99History | 136 | 10 | 5 | 15 | 10 | 0 | 10 | 5 |
| Track99Mixture | 89 | 9 | 10 | 19 | 4 | 1 | 7 | 10 |
| Track99Moments | 121 | 7 | 5 | 12 | 7 | 0 | 7 | 5 |
| Track99Periods | 139 | 13 | 5 | 18 | 9 | 0 | 12 | 5 |
| Track99Pinning | 181 | 16 | 6 | 22 | 13 | 0 | 13 | 6 |
| Track99Potential | 145 | 16 | 1 | 17 | 12 | 0 | 15 | 1 |
| Track99Rank | 101 | 6 | 1 | 7 | 6 | 0 | 6 | 1 |
| Track99Readout | 100 | 4 | 4 | 8 | 4 | 0 | 4 | 4 |
| Track99Tensor | 106 | 7 | 9 | 16 | 7 | 0 | 7 | 9 |
| Track99Threshold | 128 | 11 | 11 | 22 | 10 | 0 | 10 | 11 |
| Track99Tree | 152 | 10 | 6 | 16 | 6 | 0 | 6 | 6 |
| Track99Wedge | 166 | 11 | 10 | 21 | 4 | 2 | 10 | 10 |
| Track99Witnesses | 164 | 12 | 2 | 14 | 12 | 0 | 12 | 2 |

## Targeted build stdout

```text
Build completed successfully (6409 jobs).
```

## Strict library elaboration stdout

```text
```

## Strict Audit.lean elaboration stdout

```text
PASS 153 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track99 1 0 1 1 0 1 0
RhoFloor.Frontier.Track99Checks 11 0 11 11 0 11 0
RhoFloor.Frontier.Track99Circuit 13 7 20 5 0 9 7
RhoFloor.Frontier.Track99Cover 10 3 13 8 1 9 3
RhoFloor.Frontier.Track99Flats 10 1 11 4 0 7 1
RhoFloor.Frontier.Track99Fourier 13 6 19 11 0 12 6
RhoFloor.Frontier.Track99Growth 14 11 25 10 0 11 11
RhoFloor.Frontier.Track99History 10 5 15 10 0 10 5
RhoFloor.Frontier.Track99Mixture 9 10 19 4 1 7 10
RhoFloor.Frontier.Track99Moments 7 5 12 7 0 7 5
RhoFloor.Frontier.Track99Periods 13 5 18 9 0 12 5
RhoFloor.Frontier.Track99Pinning 16 6 22 13 0 13 6
RhoFloor.Frontier.Track99Potential 16 1 17 12 0 15 1
RhoFloor.Frontier.Track99Rank 6 1 7 6 0 6 1
RhoFloor.Frontier.Track99Readout 4 4 8 4 0 4 4
RhoFloor.Frontier.Track99Tensor 7 9 16 7 0 7 9
RhoFloor.Frontier.Track99Threshold 11 11 22 10 0 10 11
RhoFloor.Frontier.Track99Tree 10 6 16 6 0 6 6
RhoFloor.Frontier.Track99Wedge 11 10 21 4 2 10 10
RhoFloor.Frontier.Track99Witnesses 12 2 14 12 0 12 2
PASS 20 modules 307 entries 204 public 103 private, 307 distinct kernel names
PASS 153 source components + 1 capstone, 4 private source theorems, 25 public helpers
PASS direct proof constants and isDefEq 153/153
PASS 25 kernel definitions reachable from RhoFloor.Track99.track99_master_capstone
Closure 26790 constants, assumptions #[propext, Classical.choice, Quot.sound]
PASS 34 kernel definitions reachable from main
```

## Audit.lean with --run stdout

```text
PASS 153 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track99 1 0 1 1 0 1 0
RhoFloor.Frontier.Track99Checks 11 0 11 11 0 11 0
RhoFloor.Frontier.Track99Circuit 13 7 20 5 0 9 7
RhoFloor.Frontier.Track99Cover 10 3 13 8 1 9 3
RhoFloor.Frontier.Track99Flats 10 1 11 4 0 7 1
RhoFloor.Frontier.Track99Fourier 13 6 19 11 0 12 6
RhoFloor.Frontier.Track99Growth 14 11 25 10 0 11 11
RhoFloor.Frontier.Track99History 10 5 15 10 0 10 5
RhoFloor.Frontier.Track99Mixture 9 10 19 4 1 7 10
RhoFloor.Frontier.Track99Moments 7 5 12 7 0 7 5
RhoFloor.Frontier.Track99Periods 13 5 18 9 0 12 5
RhoFloor.Frontier.Track99Pinning 16 6 22 13 0 13 6
RhoFloor.Frontier.Track99Potential 16 1 17 12 0 15 1
RhoFloor.Frontier.Track99Rank 6 1 7 6 0 6 1
RhoFloor.Frontier.Track99Readout 4 4 8 4 0 4 4
RhoFloor.Frontier.Track99Tensor 7 9 16 7 0 7 9
RhoFloor.Frontier.Track99Threshold 11 11 22 10 0 10 11
RhoFloor.Frontier.Track99Tree 10 6 16 6 0 6 6
RhoFloor.Frontier.Track99Wedge 11 10 21 4 2 10 10
RhoFloor.Frontier.Track99Witnesses 12 2 14 12 0 12 2
PASS 20 modules 307 entries 204 public 103 private, 307 distinct kernel names
PASS 153 source components + 1 capstone, 4 private source theorems, 25 public helpers
PASS direct proof constants and isDefEq 153/153
PASS 25 kernel definitions reachable from RhoFloor.Track99.track99_master_capstone
Closure 26790 constants, assumptions #[propext, Classical.choice, Quot.sound]
PASS 34 kernel definitions reachable from main
PASS 153 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track99 1 0 1 1 0 1 0
RhoFloor.Frontier.Track99Checks 11 0 11 11 0 11 0
RhoFloor.Frontier.Track99Circuit 13 7 20 5 0 9 7
RhoFloor.Frontier.Track99Cover 10 3 13 8 1 9 3
RhoFloor.Frontier.Track99Flats 10 1 11 4 0 7 1
RhoFloor.Frontier.Track99Fourier 13 6 19 11 0 12 6
RhoFloor.Frontier.Track99Growth 14 11 25 10 0 11 11
RhoFloor.Frontier.Track99History 10 5 15 10 0 10 5
RhoFloor.Frontier.Track99Mixture 9 10 19 4 1 7 10
RhoFloor.Frontier.Track99Moments 7 5 12 7 0 7 5
RhoFloor.Frontier.Track99Periods 13 5 18 9 0 12 5
RhoFloor.Frontier.Track99Pinning 16 6 22 13 0 13 6
RhoFloor.Frontier.Track99Potential 16 1 17 12 0 15 1
RhoFloor.Frontier.Track99Rank 6 1 7 6 0 6 1
RhoFloor.Frontier.Track99Readout 4 4 8 4 0 4 4
RhoFloor.Frontier.Track99Tensor 7 9 16 7 0 7 9
RhoFloor.Frontier.Track99Threshold 11 11 22 10 0 10 11
RhoFloor.Frontier.Track99Tree 10 6 16 6 0 6 6
RhoFloor.Frontier.Track99Wedge 11 10 21 4 2 10 10
RhoFloor.Frontier.Track99Witnesses 12 2 14 12 0 12 2
PASS 20 modules 307 entries 204 public 103 private, 307 distinct kernel names
PASS 153 source components + 1 capstone, 4 private source theorems, 25 public helpers
PASS direct proof constants and isDefEq 153/153
PASS 25 kernel definitions reachable from RhoFloor.Track99.track99_master_capstone
Closure 26790 constants, assumptions #[propext, Classical.choice, Quot.sound]
```

## Repository foundation audit stdout

```text
RhoFloor.Frontier.Track99: 1 decls checked, bad=0
RhoFloor.Frontier.Track99Checks: 11 decls checked, bad=0
RhoFloor.Frontier.Track99Circuit: 20 decls checked, bad=0
RhoFloor.Frontier.Track99Cover: 13 decls checked, bad=0
RhoFloor.Frontier.Track99Flats: 11 decls checked, bad=0
RhoFloor.Frontier.Track99Fourier: 19 decls checked, bad=0
RhoFloor.Frontier.Track99Growth: 25 decls checked, bad=0
RhoFloor.Frontier.Track99History: 15 decls checked, bad=0
RhoFloor.Frontier.Track99Mixture: 19 decls checked, bad=0
RhoFloor.Frontier.Track99Moments: 12 decls checked, bad=0
RhoFloor.Frontier.Track99Periods: 18 decls checked, bad=0
RhoFloor.Frontier.Track99Pinning: 22 decls checked, bad=0
RhoFloor.Frontier.Track99Potential: 17 decls checked, bad=0
RhoFloor.Frontier.Track99Rank: 7 decls checked, bad=0
RhoFloor.Frontier.Track99Readout: 8 decls checked, bad=0
RhoFloor.Frontier.Track99Tensor: 16 decls checked, bad=0
RhoFloor.Frontier.Track99Threshold: 22 decls checked, bad=0
RhoFloor.Frontier.Track99Tree: 16 decls checked, bad=0
RhoFloor.Frontier.Track99Wedge: 21 decls checked, bad=0
RhoFloor.Frontier.Track99Witnesses: 14 decls checked, bad=0
TOTAL: 20 modules, 307 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

## Independent verifier stdout

```text
PASS 0x1e44e8482877f45c, all 26323 fibers, six minima triples and direction counts
PASS four-variable wedge, 46 zero and 35 nonzero values of multiplicity six
PASS 60 Gauss sums and 120 single/paired DAG sums against exhaustive truth tables
PASS greedy potentials for m=3,4 and 4094 syndrome rows through width 11
PASS CPU 3, hashes 2/2 frozen + 23 pinned, 20 modules plus Audit, raw bans 0, unused Python functions 0
PASS 153 public components plus capstone, 36 non-entry definitions and abbreviations, unused 0
PASS 411 category-checked negative controls
```
