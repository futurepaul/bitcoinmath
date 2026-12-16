# Track 95 · Stage 2 verification

The base is `3282131890a5ff5df34dec259e9cb1a7280bd651` on
`explore/seam-17b-williams-6n-grouped-walsh-and-codesign`.
The changes add 27 library modules and five companion files.
The entry point is [track95_master_capstone](../../../RhoFloor/Frontier/Track95.lean).
The [brief](BRIEF.md) fixes the public signatures. The [proof draft](PROOF_DRAFT.md)
describes the finite results and the hypotheses for each complexity conclusion.

## How to read the record

Each shell block is a release check run from `rhofloor` in Bash. The following
text block contains the full stdout, including its final newline when present.
Each check exited successfully. The strict loop stops at the first failure.
The rejection tests capture the expected Lean errors internally and print
one line per confirmed rejection. They modify only temporary copies.

Every Lean invocation ran in a user scope with an 8 GiB memory limit,
no swap, one Lean thread and affinity to CPU 1. The scope manager printed
its transient unit identifier to stderr. No warning or error appeared in
the positive checks. Build cache state and the peak memory line of the
frozen probe may differ on another run.

The two Lean audits inspect 461 kernel declarations. The Python inventory
counts source declarations separately, including private theorem statements.
The standalone audit also visits the definitions of its own program from
`main`. It reads the public signature contract from disk on every run.
The Python verifier pins the two frozen inputs and all 30 files in its
implementation manifest. Its own digest is recorded separately below.

## Frozen Stage 1 inputs

~~~bash
sha256sum sketches/blueprints/seam_17b_williams_6n_codesign/SEAM_REPORT.md sketches/blueprints/seam_17b_williams_6n_codesign/probe_seam17b.py
~~~

Standard output (264 bytes)

~~~text
6b794b2c1cf45560f96bbb6ba95c3821bce2d998203138d96748e82cd5b1d109  sketches/blueprints/seam_17b_williams_6n_codesign/SEAM_REPORT.md
84aea176715f330db4af1862a920cca30a96d427bf54c4ffd5b6af11bc7e5388  sketches/blueprints/seam_17b_williams_6n_codesign/probe_seam17b.py
~~~

## Lean toolchain

~~~bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 lake env lean --version
~~~

Standard output (106 bytes)

~~~text
Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
~~~

## Targeted build

~~~bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 lake build RhoFloor.Frontier.Track95
~~~

Standard output (42 bytes)

~~~text
Build completed successfully (5133 jobs).
~~~

## Strict check of every source file

~~~bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 lake env bash -ec 'for f in RhoFloor/Frontier/Track95*.lean sketches/frontier_tracks/track95*/Audit.lean; do lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true "$f"; printf "PASS %s\n" "$f"; done'
~~~

Standard output (1299 bytes)

~~~text
PASS RhoFloor/Frontier/Track95.lean
PASS RhoFloor/Frontier/Track95Addition.lean
PASS RhoFloor/Frontier/Track95Boundary.lean
PASS RhoFloor/Frontier/Track95Bucket.lean
PASS RhoFloor/Frontier/Track95Capacity.lean
PASS RhoFloor/Frontier/Track95Choice.lean
PASS RhoFloor/Frontier/Track95Circuit.lean
PASS RhoFloor/Frontier/Track95Coefficient.lean
PASS RhoFloor/Frontier/Track95Compiler.lean
PASS RhoFloor/Frontier/Track95Counts.lean
PASS RhoFloor/Frontier/Track95Cover.lean
PASS RhoFloor/Frontier/Track95Distance.lean
PASS RhoFloor/Frontier/Track95Embedding.lean
PASS RhoFloor/Frontier/Track95Exponents.lean
PASS RhoFloor/Frontier/Track95Heap.lean
PASS RhoFloor/Frontier/Track95Influence.lean
PASS RhoFloor/Frontier/Track95Moments.lean
PASS RhoFloor/Frontier/Track95Penalty.lean
PASS RhoFloor/Frontier/Track95Phase.lean
PASS RhoFloor/Frontier/Track95Pivots.lean
PASS RhoFloor/Frontier/Track95Route.lean
PASS RhoFloor/Frontier/Track95Slices.lean
PASS RhoFloor/Frontier/Track95Solver.lean
PASS RhoFloor/Frontier/Track95Threshold.lean
PASS RhoFloor/Frontier/Track95Translate.lean
PASS RhoFloor/Frontier/Track95Vector.lean
PASS RhoFloor/Frontier/Track95Walk.lean
PASS main reaches 17/17 audit definitions (4 source)
PASS sketches/frontier_tracks/track95_seam17b_unit_shift_influence_and_slicerank/Audit.lean
~~~

## Kernel dependency, signature and capstone audit

~~~bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --run sketches/frontier_tracks/track95_seam17b_unit_shift_influence_and_slicerank/Audit.lean
~~~

Standard output (2232 bytes)

~~~text
PASS main reaches 17/17 audit definitions (4 source)
RhoFloor.Frontier.Track95Capacity 13 public 29 private 42 total
RhoFloor.Frontier.Track95Addition 4 public 1 private 5 total
RhoFloor.Frontier.Track95Heap 25 public 16 private 41 total
RhoFloor.Frontier.Track95Pivots 9 public 10 private 19 total
RhoFloor.Frontier.Track95Translate 15 public 14 private 29 total
RhoFloor.Frontier.Track95Boundary 4 public 36 private 40 total
RhoFloor.Frontier.Track95Bucket 17 public 2 private 19 total
RhoFloor.Frontier.Track95Cover 12 public 2 private 14 total
RhoFloor.Frontier.Track95Exponents 6 public 6 private 12 total
RhoFloor.Frontier.Track95Choice 5 public 2 private 7 total
RhoFloor.Frontier.Track95Slices 12 public 5 private 17 total
RhoFloor.Frontier.Track95Influence 17 public 2 private 19 total
RhoFloor.Frontier.Track95Circuit 4 public 3 private 7 total
RhoFloor.Frontier.Track95Coefficient 8 public 5 private 13 total
RhoFloor.Frontier.Track95Walk 9 public 4 private 13 total
RhoFloor.Frontier.Track95Penalty 12 public 3 private 15 total
RhoFloor.Frontier.Track95Route 16 public 3 private 19 total
RhoFloor.Frontier.Track95Compiler 20 public 3 private 23 total
RhoFloor.Frontier.Track95Counts 9 public 2 private 11 total
RhoFloor.Frontier.Track95Phase 6 public 3 private 9 total
RhoFloor.Frontier.Track95Distance 9 public 0 private 9 total
RhoFloor.Frontier.Track95Moments 10 public 3 private 13 total
RhoFloor.Frontier.Track95Embedding 3 public 0 private 3 total
RhoFloor.Frontier.Track95Solver 6 public 0 private 6 total
RhoFloor.Frontier.Track95Threshold 16 public 13 private 29 total
RhoFloor.Frontier.Track95Vector 16 public 10 private 26 total
RhoFloor.Frontier.Track95 1 public 0 private 1 total
PASS 27 modules 461 module entries 284 public 177 private
PASS completeness 139 component source theorems + 1 capstone = 140, 68 generated helpers
PASS 461 distinct kernel names
Closure 29276 constants, assumptions #[propext, Classical.choice, Quot.sound]
Closure 29239 constants, assumptions #[propext, Classical.choice, Quot.sound]
PASS 79 kernel definitions
PASS capstone reaches 75/75 source definitions and abbreviations
PASS exact BRIEF signatures 139 theorems and 75 definitions
PASS isDefEq and proof constants 139/139
~~~

## Independent repository audit

~~~bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 lake env lean --run scripts/Axioms.lean RhoFloor/Frontier/Track95.lean RhoFloor/Frontier/Track95Addition.lean RhoFloor/Frontier/Track95Boundary.lean RhoFloor/Frontier/Track95Bucket.lean RhoFloor/Frontier/Track95Capacity.lean RhoFloor/Frontier/Track95Choice.lean RhoFloor/Frontier/Track95Circuit.lean RhoFloor/Frontier/Track95Coefficient.lean RhoFloor/Frontier/Track95Compiler.lean RhoFloor/Frontier/Track95Counts.lean RhoFloor/Frontier/Track95Cover.lean RhoFloor/Frontier/Track95Distance.lean RhoFloor/Frontier/Track95Embedding.lean RhoFloor/Frontier/Track95Exponents.lean RhoFloor/Frontier/Track95Heap.lean RhoFloor/Frontier/Track95Influence.lean RhoFloor/Frontier/Track95Moments.lean RhoFloor/Frontier/Track95Penalty.lean RhoFloor/Frontier/Track95Phase.lean RhoFloor/Frontier/Track95Pivots.lean RhoFloor/Frontier/Track95Route.lean RhoFloor/Frontier/Track95Slices.lean RhoFloor/Frontier/Track95Solver.lean RhoFloor/Frontier/Track95Threshold.lean RhoFloor/Frontier/Track95Translate.lean RhoFloor/Frontier/Track95Vector.lean RhoFloor/Frontier/Track95Walk.lean
~~~

Standard output (1695 bytes)

~~~text
RhoFloor.Frontier.Track95: 1 decls checked, bad=0
RhoFloor.Frontier.Track95Addition: 5 decls checked, bad=0
RhoFloor.Frontier.Track95Boundary: 40 decls checked, bad=0
RhoFloor.Frontier.Track95Bucket: 19 decls checked, bad=0
RhoFloor.Frontier.Track95Capacity: 42 decls checked, bad=0
RhoFloor.Frontier.Track95Choice: 7 decls checked, bad=0
RhoFloor.Frontier.Track95Circuit: 7 decls checked, bad=0
RhoFloor.Frontier.Track95Coefficient: 13 decls checked, bad=0
RhoFloor.Frontier.Track95Compiler: 23 decls checked, bad=0
RhoFloor.Frontier.Track95Counts: 11 decls checked, bad=0
RhoFloor.Frontier.Track95Cover: 14 decls checked, bad=0
RhoFloor.Frontier.Track95Distance: 9 decls checked, bad=0
RhoFloor.Frontier.Track95Embedding: 3 decls checked, bad=0
RhoFloor.Frontier.Track95Exponents: 12 decls checked, bad=0
RhoFloor.Frontier.Track95Heap: 41 decls checked, bad=0
RhoFloor.Frontier.Track95Influence: 19 decls checked, bad=0
RhoFloor.Frontier.Track95Moments: 13 decls checked, bad=0
RhoFloor.Frontier.Track95Penalty: 15 decls checked, bad=0
RhoFloor.Frontier.Track95Phase: 9 decls checked, bad=0
RhoFloor.Frontier.Track95Pivots: 19 decls checked, bad=0
RhoFloor.Frontier.Track95Route: 19 decls checked, bad=0
RhoFloor.Frontier.Track95Slices: 17 decls checked, bad=0
RhoFloor.Frontier.Track95Solver: 6 decls checked, bad=0
RhoFloor.Frontier.Track95Threshold: 29 decls checked, bad=0
RhoFloor.Frontier.Track95Translate: 29 decls checked, bad=0
RhoFloor.Frontier.Track95Vector: 26 decls checked, bad=0
RhoFloor.Frontier.Track95Walk: 13 decls checked, bad=0
TOTAL: 27 modules, 461 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
~~~

## Stage 1 replay

~~~bash
taskset -c 1 python3 -W error -B sketches/blueprints/seam_17b_williams_6n_codesign/probe_seam17b.py
~~~

Standard output (703 bytes)

~~~text
LowMC: n, boxes, rounds, vector, equality, rounds in 3n/6n
128 10 20 600 727 12 25
192 10 30 900 1091 19 38
256 10 38 1140 1395 25 51
129 43 4 516 644 3 6
192 64 4 768 959 3 6
255 85 4 1020 1274 3 6
short parity tests, sampled assignments, max bill at n=100 48 1152 274
tree boundary tests, max boundary, forward evaluations 95 10 301824
n=6 sweep: gates, min raw both-mixed (3+3, 4+2), max affine helper flat, max all-coset quadratic dimension
6 0 0 3 2
9 0 0 3 3
12 0 0 2 3
18 2 1 2 3
36 8 6 1 3
F,G tests, flat tests, ungrouped-key bucket calls, matched tiles 8 25 628 524
projection maps, route edges, influence calls, proof positions, honest/corrupt tables 512 20 1178 3412 256 3612
peak KiB 15260
~~~

## Verifier digest

~~~bash
sha256sum sketches/frontier_tracks/track95_seam17b_unit_shift_influence_and_slicerank/verify_track95.py
~~~

Standard output (160 bytes)

~~~text
0485555cefadc24999bcddf6260333feedf817a1137f32f817ccfff319dd5564  sketches/frontier_tracks/track95_seam17b_unit_shift_influence_and_slicerank/verify_track95.py
~~~

## Pinned source checks, controls and finite calculations

~~~bash
taskset -c 1 python3 -W error -B sketches/frontier_tracks/track95_seam17b_unit_shift_influence_and_slicerank/verify_track95.py
~~~

Standard output (466 bytes)

~~~text
PASS 27 modules, 240 Lean declarations, 75 definitions
PASS 62 reachable Python functions and methods
PASS 16 penalty rows and 32768 signed two-rail walks
PASS 160 signed integer buckets and 7 exact binomial bills
PASS 36 biased moments, rate 2.9570171875 and 6 schedules
PASS 2/2 frozen inputs and 30/30 implementation pins
PASS mutation rejections {'audit': 6, 'coverage': 3, 'frozen': 2, 'length': 1, 'pin': 30, 'python': 71, 'token': 10, 'unused': 31, 'uri': 1}
~~~

## Lean rejection tests on temporary copies

~~~bash
set -euo pipefail
P=sketches/frontier_tracks/track95_seam17b_unit_shift_influence_and_slicerank
D=$(mktemp -d .lake/track95-XXXXXXXX)
trap 'rm -rf "$D"' EXIT
sed '/^def main :/i opaque unusedProbe : Nat := 37' "$P/Audit.lean" >"$D/Unused.lean"
cp "$P/Audit.lean" "$D/Trailing.lean"
printf '\ndef afterGuard := 0\n' >>"$D/Trailing.lean"
sed 's/^RhoFloor.Track95.ripple_chain : /RhoFloor.Track95.ripple_chain : False → /' "$P/BRIEF.md" >"$D/Weak.md"
sed "s|$P/BRIEF.md|$D/Weak.md|" "$P/Audit.lean" >"$D/Weak.lean"
negative95() {
  local name=$1 expected=$2
  if systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --run "$D/$name.lean" >"$D/log" 2>&1; then
    printf 'unexpected acceptance of %s\n' "$name"
    exit 1
  fi
  grep -Fq "$expected" "$D/log" || { cat "$D/log"; exit 1; }
  printf 'PASS rejected %s with %s\n' "$name" "$expected"
}
negative95 Unused 'Unreachable audit definition'
negative95 Trailing 'Trailing code after final audit command'
negative95 Weak 'BRIEF signature mismatch'
~~~

Standard output (172 bytes)

~~~text
PASS rejected Unused with Unreachable audit definition
PASS rejected Trailing with Trailing code after final audit command
PASS rejected Weak with BRIEF signature mismatch
~~~

## Whitespace checks

~~~bash
git diff --cached --check && git diff --check
~~~

Standard output (0 bytes)

~~~text
~~~
