# Track 101 · Lean verification record

Verified from the `rhofloor` directory with Lean and Mathlib 4.36.0 on CPU 2.
The Stage 1 base was `705ead488b819fb33e956d17f77c2ce1ad897d08`.
The local implementation branch is `explore/seam-20b-compressor-wall-and-qp-clock`.
The original checkout had the same commit on the longer branch name containing
`breaking-18a`. That reference was retained.

The [capstone](../../../RhoFloor/Frontier/Track101.lean) covers 120 components
in 14 library modules including the umbrella. All strict library elaborations
were silent. The repository foundation checker audited all declarations in
those modules, including private definitions and generated helpers. The
standalone audit additionally checks reachability from the capstone and
from its own entry point. Its elaborator command runs in both modes.
The executable repeats the private import, so its output has a second table.

The [brief](BRIEF.md) records the exact signatures. The [draft](PROOF_DRAFT.md)
explains the cost hypotheses, the explicit finite models and the boundary
between the Lean inequalities and the network construction. In particular,
the result for charged Boolean size is conditional on implementing the
stated cost interfaces.

## Reproduction

The dependency cache was copied locally with a matching manifest. Run the
following from `rhofloor` with the pinned dependencies available. Each output
block is the literal standard output, including the final newline, of the
indicated command or loop. The transient scope identifier goes to standard
error. The build transcript is the up-to-date run after compiling the target.
A rebuild also prints job progress and timings. Python used CPython 3.14.

```bash
set -e
D=sketches/frontier_tracks/track101_seam20b_tree_parity_descent_and_p_predicate
track101_scope() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 \
    taskset -c 2 env LEAN_NUM_THREADS=1 "$@"
}
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
track101_scope lake build RhoFloor.Frontier.Track101
for source in RhoFloor/Frontier/Track101*.lean; do
  track101_scope lake env lean "${strict[@]}" "$source"
done
track101_scope lake env lean "${strict[@]}" "$D/Audit.lean"
track101_scope lake env lean "${strict[@]}" --run "$D/Audit.lean"
track101_scope lake env lean --run scripts/Axioms.lean RhoFloor/Frontier/Track101*.lean
track101_scope python3 -W error -B "$D/verify_track101.py"
```

## Negative controls

Strict elaboration and executable mode both rejected the following
mutations in disposable copies.

* The parser rejected an evaluation command or a private theorem between
  `main` and the final `run_cmd`, and rejected either one after that command.
  An interposed `#eval` can print before the final guard reports the error.
  Additional comments in both positions preserved the recorded output.
* The kernel traversal from `main` rejected an unused private theorem
  declared before `main`. It checks every local kernel declaration.
* A single changed character in the first recorded signature failed the
  signature comparison.
* Adding a false premise or changing the exponent theorem's real binder to
  a natural binder, rebuilding the umbrella in each case, failed the
  constructor-hash comparison at `RhoFloor.Track101.exponent`.

The independent verifier checks the full contents of both frozen inputs
and all files it seals. It also hashes this status file. Its own digest is
excluded to avoid a self-reference. The Python and Lean source scanners
are static checks for the tested syntax. The Lean kernel check supplies
the authoritative declaration coverage. The verifier never executes
candidate fragments from its control suite.

## Targeted build

```text
Build completed successfully (5077 jobs).
```

## Strict elaboration of the 14 library files

```text
```

## Strict elaboration of the audit

```text
PASS 120 kernel signatures match BRIEF.md and explicit type hashes
PASS direct proof constants and isDefEq 120/120
PASS 33 kernel definitions reachable from main
PASS 120 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track101 1 0 1 1 0 1 0
RhoFloor.Frontier.Track101Certificate 11 0 11 9 0 9 0
RhoFloor.Frontier.Track101Descent 27 4 31 15 0 21 4
RhoFloor.Frontier.Track101Endpoint 27 9 36 7 1 15 9
RhoFloor.Frontier.Track101Energy 13 23 36 13 0 13 23
RhoFloor.Frontier.Track101Examples 8 1 9 8 0 8 1
RhoFloor.Frontier.Track101Forest 19 3 22 13 0 15 3
RhoFloor.Frontier.Track101Fourier 15 8 23 8 0 11 8
RhoFloor.Frontier.Track101Metric 17 0 17 8 0 14 0
RhoFloor.Frontier.Track101Packing 10 17 27 6 4 9 17
RhoFloor.Frontier.Track101Retention 21 2 23 11 2 20 2
RhoFloor.Frontier.Track101Schedule 24 3 27 7 1 18 3
RhoFloor.Frontier.Track101Transfer 12 1 13 8 0 9 1
RhoFloor.Frontier.Track101Transport 9 4 13 7 1 8 4
PASS 14 modules 289 entries 214 public 75 private, 289 distinct kernel names
PASS 120 source components + 1 capstone, 9 private source theorems, 50 public helpers
PASS direct proof constants and isDefEq 120/120
PASS 43 kernel definitions reachable from RhoFloor.Track101.track101_master_capstone
Closure 30679 constants, assumptions #[propext, Classical.choice, Quot.sound]
```

## Executable audit

```text
PASS 120 kernel signatures match BRIEF.md and explicit type hashes
PASS direct proof constants and isDefEq 120/120
PASS 33 kernel definitions reachable from main
PASS 120 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track101 1 0 1 1 0 1 0
RhoFloor.Frontier.Track101Certificate 11 0 11 9 0 9 0
RhoFloor.Frontier.Track101Descent 27 4 31 15 0 21 4
RhoFloor.Frontier.Track101Endpoint 27 9 36 7 1 15 9
RhoFloor.Frontier.Track101Energy 13 23 36 13 0 13 23
RhoFloor.Frontier.Track101Examples 8 1 9 8 0 8 1
RhoFloor.Frontier.Track101Forest 19 3 22 13 0 15 3
RhoFloor.Frontier.Track101Fourier 15 8 23 8 0 11 8
RhoFloor.Frontier.Track101Metric 17 0 17 8 0 14 0
RhoFloor.Frontier.Track101Packing 10 17 27 6 4 9 17
RhoFloor.Frontier.Track101Retention 21 2 23 11 2 20 2
RhoFloor.Frontier.Track101Schedule 24 3 27 7 1 18 3
RhoFloor.Frontier.Track101Transfer 12 1 13 8 0 9 1
RhoFloor.Frontier.Track101Transport 9 4 13 7 1 8 4
PASS 14 modules 289 entries 214 public 75 private, 289 distinct kernel names
PASS 120 source components + 1 capstone, 9 private source theorems, 50 public helpers
PASS direct proof constants and isDefEq 120/120
PASS 43 kernel definitions reachable from RhoFloor.Track101.track101_master_capstone
Closure 30679 constants, assumptions #[propext, Classical.choice, Quot.sound]
PASS 120 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track101 1 0 1 1 0 1 0
RhoFloor.Frontier.Track101Certificate 11 0 11 9 0 9 0
RhoFloor.Frontier.Track101Descent 27 4 31 15 0 21 4
RhoFloor.Frontier.Track101Endpoint 27 9 36 7 1 15 9
RhoFloor.Frontier.Track101Energy 13 23 36 13 0 13 23
RhoFloor.Frontier.Track101Examples 8 1 9 8 0 8 1
RhoFloor.Frontier.Track101Forest 19 3 22 13 0 15 3
RhoFloor.Frontier.Track101Fourier 15 8 23 8 0 11 8
RhoFloor.Frontier.Track101Metric 17 0 17 8 0 14 0
RhoFloor.Frontier.Track101Packing 10 17 27 6 4 9 17
RhoFloor.Frontier.Track101Retention 21 2 23 11 2 20 2
RhoFloor.Frontier.Track101Schedule 24 3 27 7 1 18 3
RhoFloor.Frontier.Track101Transfer 12 1 13 8 0 9 1
RhoFloor.Frontier.Track101Transport 9 4 13 7 1 8 4
PASS 14 modules 289 entries 214 public 75 private, 289 distinct kernel names
PASS 120 source components + 1 capstone, 9 private source theorems, 50 public helpers
PASS direct proof constants and isDefEq 120/120
PASS 43 kernel definitions reachable from RhoFloor.Track101.track101_master_capstone
Closure 30679 constants, assumptions #[propext, Classical.choice, Quot.sound]
```

## Repository foundation audit

```text
RhoFloor.Frontier.Track101: 1 decls checked, bad=0
RhoFloor.Frontier.Track101Certificate: 11 decls checked, bad=0
RhoFloor.Frontier.Track101Descent: 31 decls checked, bad=0
RhoFloor.Frontier.Track101Endpoint: 36 decls checked, bad=0
RhoFloor.Frontier.Track101Energy: 36 decls checked, bad=0
RhoFloor.Frontier.Track101Examples: 9 decls checked, bad=0
RhoFloor.Frontier.Track101Forest: 22 decls checked, bad=0
RhoFloor.Frontier.Track101Fourier: 23 decls checked, bad=0
RhoFloor.Frontier.Track101Metric: 17 decls checked, bad=0
RhoFloor.Frontier.Track101Packing: 27 decls checked, bad=0
RhoFloor.Frontier.Track101Retention: 23 decls checked, bad=0
RhoFloor.Frontier.Track101Schedule: 27 decls checked, bad=0
RhoFloor.Frontier.Track101Transfer: 13 decls checked, bad=0
RhoFloor.Frontier.Track101Transport: 13 decls checked, bad=0
TOTAL: 14 modules, 289 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

## Independent verifier

```text
PASS CPU 2, 2 frozen inputs, 17 sealed files, 14 modules and Audit
PASS 120 direct components plus capstone, 53 non-entry definitions, no unused functions
PASS 605 negative controls and live counterparts
PASS 288 strict ledgers and boundaries, corrected H = 3/2 at K = 160
PASS H* 1.901387818866, 9856 shifted pairs, relaxed 0.0020776602 -> 0.0060422013
PASS retention 0.9747005536 equal, 0.9739142159 unequal
PASS 36 irregular forest exposures with adjacent heavy nodes and one shared edge pin
PASS 1024 unique next-fit traces, 256 replica streams
PASS 81 Fourier basis translations on nine sites, inversion over GF(4)
```
