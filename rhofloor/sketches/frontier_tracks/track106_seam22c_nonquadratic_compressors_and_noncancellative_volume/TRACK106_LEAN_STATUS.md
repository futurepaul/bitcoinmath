# Track 106 · Stage 2 verification record

The parent commit is `b8ba7eae8b4f1192a9f34a07d91fab5da2c5e4a4` on
`explore/seam-22c-nonquadratic-compressors-and-noncancellative-volume`.
The following paths are relative to the `rhofloor` directory.
Both frozen Stage 1 files retain their original SHA-256 values.

```text
8c9ce5befde6377d64df0e4ac2675164665d76b5ef4d88c4556f860e14eb75a7  sketches/blueprints/seam_22c_nonquadratic_compressors_and_noncancellative_volume/SEAM_REPORT.md
7f30b6299fc465c56e36bab528bf050894e1df990c4a0b0f8b4caacbfe4b53e1  sketches/blueprints/seam_22c_nonquadratic_compressors_and_noncancellative_volume/probe_seam22c.py
```

The 17 library modules contain 162 direct components and one master
theorem. There are 310 distinct kernel declarations, 200 public and
110 private, with 14 generated public theorem helpers. The library
closure visits 55,951 constants. The audit follows 23 kernel definitions
from the master and 36 local kernel definitions from its own main.
The source scanner counts 34 non-entry definitions across the Lean sources
and 54 reachable Python functions. These inventories use different roots
and count generated declarations differently.

The verifier checks 23 Stage 2 files and both frozen inputs. The 714
negative controls include 681 scanner cases, 25 hash changes and eight
Lean rejections across two modes. Live fixtures are additional checks.
The [scanner contract](BRIEF.md#audit-and-scanner-contract) explains
the scope of the reachability tests. The [proof draft](PROOF_DRAFT.md)
separates model arguments from checked implications, including the
designated-advice convention and the non-unique minimum of the power floor.

## Reproduction

Run from `rhofloor` with the pinned Lean 4.36.0 toolchain and resolved
Mathlib dependencies. The target build supplies the imported modules.
The verifier inherits the limits below, checks its actual cgroup and
affinity, and invokes the two audit modes and their mutation controls
in that same scope. It imports the hash-checked Stage 1 probe under
a library name. Its standalone entry point requires Core 6 and is never
called here. Mutation trees are temporary and do not replace the original
sources or library objects.

```bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0 env LEAN_NUM_THREADS=1 bash -lc 'source /dev/stdin' <<'TRACK106'
  set -e
  T=sketches/frontier_tracks/track106_seam22c_nonquadratic_compressors_and_noncancellative_volume
  lake build RhoFloor.Frontier.Track106
  LEAN_PATH=$(lake env printenv LEAN_PATH)
  export LEAN_PATH
  flags=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
  for f in RhoFloor/Frontier/Track106*.lean; do
    lean "${flags[@]}" "$f"
  done
  lean --run scripts/Axioms.lean RhoFloor/Frontier/Track106*.lean
  lean "${flags[@]}" "$T/Audit.lean"
  lean "${flags[@]}" --run "$T/Audit.lean"
  tmp=$(mktemp -d)
  trap "rm -rf -- \"$tmp\"" EXIT
  for i in 1 2; do
    python3 -W error -B "$T/verify_track106.py" >"$tmp/out$i" 2>"$tmp/err$i"
    test ! -s "$tmp/err$i"
  done
  cmp "$tmp/out1" "$tmp/out2"
  cat "$tmp/out1"
TRACK106
```

The targeted build completed successfully. All individual strict library
elaborations had empty stdout and stderr. Both strict audit modes had
empty stderr. The standalone run first performs the elaborator checks,
then imports the modules again with private declarations for the runtime
check. A separate import of the master yielded the following foundation
report. The systemd launcher message is outside the captured processes.

## Master foundation

```text
'RhoFloor.Track106.track106_master_capstone' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Library foundation

```text
RhoFloor.Frontier.Track106: 1 decls checked, bad=0
RhoFloor.Frontier.Track106Advice: 27 decls checked, bad=0
RhoFloor.Frontier.Track106Cuts: 34 decls checked, bad=0
RhoFloor.Frontier.Track106Degree: 10 decls checked, bad=0
RhoFloor.Frontier.Track106Dual: 26 decls checked, bad=0
RhoFloor.Frontier.Track106Embedding: 19 decls checked, bad=0
RhoFloor.Frontier.Track106Fractional: 20 decls checked, bad=0
RhoFloor.Frontier.Track106Gram: 15 decls checked, bad=0
RhoFloor.Frontier.Track106Isolation: 24 decls checked, bad=0
RhoFloor.Frontier.Track106Matrix: 20 decls checked, bad=0
RhoFloor.Frontier.Track106Orientation: 27 decls checked, bad=0
RhoFloor.Frontier.Track106Projection: 15 decls checked, bad=0
RhoFloor.Frontier.Track106Range: 6 decls checked, bad=0
RhoFloor.Frontier.Track106Split: 25 decls checked, bad=0
RhoFloor.Frontier.Track106Stream: 7 decls checked, bad=0
RhoFloor.Frontier.Track106Tickets: 15 decls checked, bad=0
RhoFloor.Frontier.Track106Uniform: 19 decls checked, bad=0
TOTAL: 17 modules, 310 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

## Audit elaboration stdout

```text
PASS 162 kernel signatures match BRIEF.md and explicit type hashes
PASS direct proof constants and isDefEq 162/162
PASS 36 kernel definitions reachable from main
PASS 162 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track106 1 0 1 1 0 1 0
RhoFloor.Frontier.Track106Advice 24 3 27 18 0 18 3
RhoFloor.Frontier.Track106Cuts 20 14 34 18 0 19 14
RhoFloor.Frontier.Track106Degree 10 0 10 9 0 9 0
RhoFloor.Frontier.Track106Dual 11 15 26 10 0 11 15
RhoFloor.Frontier.Track106Embedding 12 7 19 7 0 9 7
RhoFloor.Frontier.Track106Fractional 9 11 20 7 0 8 11
RhoFloor.Frontier.Track106Gram 11 4 15 11 0 11 4
RhoFloor.Frontier.Track106Isolation 18 6 24 15 0 17 6
RhoFloor.Frontier.Track106Matrix 13 7 20 13 0 13 7
RhoFloor.Frontier.Track106Orientation 18 9 27 8 0 13 9
RhoFloor.Frontier.Track106Projection 5 10 15 5 0 5 10
RhoFloor.Frontier.Track106Range 6 0 6 4 0 5 0
RhoFloor.Frontier.Track106Split 13 12 25 11 0 12 12
RhoFloor.Frontier.Track106Stream 6 1 7 6 0 6 1
RhoFloor.Frontier.Track106Tickets 12 3 15 12 0 12 3
RhoFloor.Frontier.Track106Uniform 11 8 19 8 0 8 8
PASS 17 modules 310 entries 200 public 110 private, 310 distinct kernel names
PASS 162 source components + 1 capstone, 0 private source theorems, 14 public helpers
PASS direct proof constants and isDefEq 162/162
PASS 23 kernel definitions reachable from RhoFloor.Track106.track106_master_capstone
Closure 55951 constants, assumptions #[propext, Classical.choice, Quot.sound]
```

## Audit --run stdout

```text
PASS 162 kernel signatures match BRIEF.md and explicit type hashes
PASS direct proof constants and isDefEq 162/162
PASS 36 kernel definitions reachable from main
PASS 162 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track106 1 0 1 1 0 1 0
RhoFloor.Frontier.Track106Advice 24 3 27 18 0 18 3
RhoFloor.Frontier.Track106Cuts 20 14 34 18 0 19 14
RhoFloor.Frontier.Track106Degree 10 0 10 9 0 9 0
RhoFloor.Frontier.Track106Dual 11 15 26 10 0 11 15
RhoFloor.Frontier.Track106Embedding 12 7 19 7 0 9 7
RhoFloor.Frontier.Track106Fractional 9 11 20 7 0 8 11
RhoFloor.Frontier.Track106Gram 11 4 15 11 0 11 4
RhoFloor.Frontier.Track106Isolation 18 6 24 15 0 17 6
RhoFloor.Frontier.Track106Matrix 13 7 20 13 0 13 7
RhoFloor.Frontier.Track106Orientation 18 9 27 8 0 13 9
RhoFloor.Frontier.Track106Projection 5 10 15 5 0 5 10
RhoFloor.Frontier.Track106Range 6 0 6 4 0 5 0
RhoFloor.Frontier.Track106Split 13 12 25 11 0 12 12
RhoFloor.Frontier.Track106Stream 6 1 7 6 0 6 1
RhoFloor.Frontier.Track106Tickets 12 3 15 12 0 12 3
RhoFloor.Frontier.Track106Uniform 11 8 19 8 0 8 8
PASS 17 modules 310 entries 200 public 110 private, 310 distinct kernel names
PASS 162 source components + 1 capstone, 0 private source theorems, 14 public helpers
PASS direct proof constants and isDefEq 162/162
PASS 23 kernel definitions reachable from RhoFloor.Track106.track106_master_capstone
Closure 55951 constants, assumptions #[propext, Classical.choice, Quot.sound]
PASS 162 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track106 1 0 1 1 0 1 0
RhoFloor.Frontier.Track106Advice 24 3 27 18 0 18 3
RhoFloor.Frontier.Track106Cuts 20 14 34 18 0 19 14
RhoFloor.Frontier.Track106Degree 10 0 10 9 0 9 0
RhoFloor.Frontier.Track106Dual 11 15 26 10 0 11 15
RhoFloor.Frontier.Track106Embedding 12 7 19 7 0 9 7
RhoFloor.Frontier.Track106Fractional 9 11 20 7 0 8 11
RhoFloor.Frontier.Track106Gram 11 4 15 11 0 11 4
RhoFloor.Frontier.Track106Isolation 18 6 24 15 0 17 6
RhoFloor.Frontier.Track106Matrix 13 7 20 13 0 13 7
RhoFloor.Frontier.Track106Orientation 18 9 27 8 0 13 9
RhoFloor.Frontier.Track106Projection 5 10 15 5 0 5 10
RhoFloor.Frontier.Track106Range 6 0 6 4 0 5 0
RhoFloor.Frontier.Track106Split 13 12 25 11 0 12 12
RhoFloor.Frontier.Track106Stream 6 1 7 6 0 6 1
RhoFloor.Frontier.Track106Tickets 12 3 15 12 0 12 3
RhoFloor.Frontier.Track106Uniform 11 8 19 8 0 8 8
PASS 17 modules 310 entries 200 public 110 private, 310 distinct kernel names
PASS 162 source components + 1 capstone, 0 private source theorems, 14 public helpers
PASS direct proof constants and isDefEq 162/162
PASS 23 kernel definitions reachable from RhoFloor.Track106.track106_master_capstone
Closure 55951 constants, assumptions #[propext, Classical.choice, Quot.sound]
```

## Verifier stdout

Two consecutive verifier runs produced these same bytes, including the final
newline, with empty stderr. The SHA-256 of this record is part of the seal.

```text
PASS CPU 0, one Lean thread, 8 GiB, no swap, 2 frozen inputs, 23 sealed files
PASS 162 direct components, 34 non-entry definitions, 54 reachable Python functions
PASS 681 scanner controls and live counterparts, 25 hash controls
PASS Gram minimum 65025/2 at (-255/2, -255/2), 16822703 tickets per path, dyadic total 16822703/16777216
PASS independent 2/51, K3,3, Gram, ticket, zero-hash, petal and 512 degree witnesses
fractional: 83681 thin sets, 24 pullbacks, 288 sampling tests, split theta <= 2/51, diffuse theta = 0
powers: 2240 Holder, 84 caps, 36 excess loads, 12 subcritical truncations
rank: 65,536 orientations x 35 partitions, max-min |imbalance|=2, 16 rank-256 bundle permutations
trivalent: 16 exterior assignments each, volumes {'count': 20, 'weighted': 20, 'signed': 15, 'disjoint': 9}, signed isolation volume 37
isolation: 28 exact collision laws, 576 fixed masks, 256 subsets x 4096 fingerprints, min nonzero 343/512
positive paths: 16 extreme log scales, 16 factorial moments, 2187 recombination checks, 1272 petal subsets
matrix: 256 Strassen + 240 powered products, 246 field scalars, 120 optimal orders, 24 synthetic triples
histories: 512 affine maps, 4,096 streaming evaluations, 32,768 feedback tests, 262144 balanced pairs
tree: 1024 conditioned sums, 33 invalid independent products
PASS nine frozen finite routines on CPU 0, seed 220326
PASS Audit elaboration and --run, Closure 55951 constants, assumptions #[propext, Classical.choice, Quot.sound]
PASS 8 kernel controls in both modes covering opaque, interposed, trailing and Nat/Real mutations
```
