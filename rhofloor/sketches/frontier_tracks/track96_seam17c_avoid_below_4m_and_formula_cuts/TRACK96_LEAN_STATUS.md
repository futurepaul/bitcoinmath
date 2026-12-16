# Track 96 Lean verification

Run the following Bash commands from the rhofloor directory of this worktree.
The branch and parent identify the input to this Stage 2B audit revision.
Each text block contains the complete stdout from the corresponding validation
command. All exit codes were zero. Systemd scope identifiers were written to
stderr. Lake may report different build times or reuse cached modules on replay.

The [brief](BRIEF.md) records the 170 component types in proof order.
The [guide](PROOF_DRAFT.md) explains the finite statements and the bounds
derived from them. The standalone audit checks the final command at elaboration
and reimports all 31 library modules at trust level zero. Both passes check a
64-bit hash of each recorded signature and a separate 64-bit hash of the
corresponding kernel expression, including implicit arguments and instances.
Elaboration also compares the complete printer output with the brief. The independent
repository check includes private and generated declarations.

Only the Track 96 build target was requested. All 31 library modules, the
brief, the proof guide and both Stage 1 inputs are unchanged.

In scratch copies, replacing the rational literal in `threshold` with either
a natural or a real literal failed at that component in strict elaboration
and with `--run`. Skipping the elaboration check in a separate scratch audit
confirmed that the reimport also rejected each change. Both passes rejected
a one-character change to the first recorded signature. All 137 independent
Python and Lean scanner cases passed.

## Branch and parent before the local commit

```bash
git branch --show-current && git rev-parse HEAD
```

```text
explore/seam-17c-avoid-chasm-16d-shared-tables-and-below-3m
ea9599a913411979a94290fa3b37cd0251415e88
```

## Toolchain

```bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 3 env LEAN_NUM_THREADS=1 lake env lean --version
```

```text
Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
```

## Frozen inputs

```bash
sha256sum sketches/blueprints/seam_17c_avoid_chasm/{SEAM_REPORT.md,probe_seam17c.py}
```

```text
40215c7cd89bc4f4f705da974f98b8a0f116b5a9630546626e92ad6b09bdbd00  sketches/blueprints/seam_17c_avoid_chasm/SEAM_REPORT.md
af5cb85eb222eae04b50ba21364699eff58b91718a4154b02d6960af18d0ae26  sketches/blueprints/seam_17c_avoid_chasm/probe_seam17c.py
```

## Audit, verifier and document hashes

```bash
sha256sum sketches/frontier_tracks/track96_seam17c_avoid_below_4m_and_formula_cuts/{Audit.lean,verify_track96.py,BRIEF.md,PROOF_DRAFT.md}
```

```text
317c83af013df4cf032b6421cf16adb9dc754ec346f90015ce2714ae7af2d90a  sketches/frontier_tracks/track96_seam17c_avoid_below_4m_and_formula_cuts/Audit.lean
f18216126525aedc5831f6cb7e78eaf20b10f8f4c9c3f62b546106d7142917ba  sketches/frontier_tracks/track96_seam17c_avoid_below_4m_and_formula_cuts/verify_track96.py
e39c4e0faa12dc1d606e38efe70241e12e89606b82fa09283f63be2951e627ce  sketches/frontier_tracks/track96_seam17c_avoid_below_4m_and_formula_cuts/BRIEF.md
c63acc719d112abf029af5d7ae8d84c07dad7b6105c3a80908a7434b2cf2e064  sketches/frontier_tracks/track96_seam17c_avoid_below_4m_and_formula_cuts/PROOF_DRAFT.md
```

## Targeted library build

```bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 3 env LEAN_NUM_THREADS=1 lake build RhoFloor.Frontier.Track96
```

```text
Build completed successfully (4573 jobs).
```

## Strict per-module checks

```bash
for file in RhoFloor/Frontier/Track96*.lean; do
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 3 env LEAN_NUM_THREADS=1 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true "$file" || exit 1
  printf 'PASS %s\n' "$file"
done
```

```text
PASS RhoFloor/Frontier/Track96.lean
PASS RhoFloor/Frontier/Track96Adversary.lean
PASS RhoFloor/Frontier/Track96Blocks.lean
PASS RhoFloor/Frontier/Track96Centroid.lean
PASS RhoFloor/Frontier/Track96Chart.lean
PASS RhoFloor/Frontier/Track96Constants.lean
PASS RhoFloor/Frontier/Track96Elimination.lean
PASS RhoFloor/Frontier/Track96Error.lean
PASS RhoFloor/Frontier/Track96Fibers.lean
PASS RhoFloor/Frontier/Track96Floor.lean
PASS RhoFloor/Frontier/Track96Fourier.lean
PASS RhoFloor/Frontier/Track96Law.lean
PASS RhoFloor/Frontier/Track96Local.lean
PASS RhoFloor/Frontier/Track96Matching.lean
PASS RhoFloor/Frontier/Track96Minimum.lean
PASS RhoFloor/Frontier/Track96Moments.lean
PASS RhoFloor/Frontier/Track96Packing.lean
PASS RhoFloor/Frontier/Track96Pads.lean
PASS RhoFloor/Frontier/Track96Pass.lean
PASS RhoFloor/Frontier/Track96Pivots.lean
PASS RhoFloor/Frontier/Track96Prices.lean
PASS RhoFloor/Frontier/Track96Rectangle.lean
PASS RhoFloor/Frontier/Track96Restriction.lean
PASS RhoFloor/Frontier/Track96Schur.lean
PASS RhoFloor/Frontier/Track96Signed.lean
PASS RhoFloor/Frontier/Track96Squares.lean
PASS RhoFloor/Frontier/Track96Transport.lean
PASS RhoFloor/Frontier/Track96Tree.lean
PASS RhoFloor/Frontier/Track96TreeRank.lean
PASS RhoFloor/Frontier/Track96Triangular.lean
PASS RhoFloor/Frontier/Track96Triples.lean
```

## Strict standalone elaboration

```bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 3 env LEAN_NUM_THREADS=1 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true sketches/frontier_tracks/track96_seam17c_avoid_below_4m_and_formula_cuts/Audit.lean
```

```text
PASS 170 kernel signatures match BRIEF.md and explicit type hashes
PASS 33 kernel definitions reachable from main
```

## Kernel inventory, signatures, dependencies and reachability

```bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 3 env LEAN_NUM_THREADS=1 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --run sketches/frontier_tracks/track96_seam17c_avoid_below_4m_and_formula_cuts/Audit.lean
```

```text
PASS 170 kernel signatures match BRIEF.md and explicit type hashes
PASS 33 kernel definitions reachable from main
PASS 170 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track96 1 0 1 1 0 1 0
RhoFloor.Frontier.Track96Adversary 7 2 9 3 1 5 2
RhoFloor.Frontier.Track96Blocks 7 8 15 3 0 6 8
RhoFloor.Frontier.Track96Centroid 11 9 20 5 2 6 9
RhoFloor.Frontier.Track96Chart 31 4 35 7 0 21 4
RhoFloor.Frontier.Track96Constants 11 5 16 6 0 9 5
RhoFloor.Frontier.Track96Elimination 10 2 12 6 0 8 2
RhoFloor.Frontier.Track96Error 6 21 27 3 2 5 21
RhoFloor.Frontier.Track96Fibers 9 1 10 4 0 7 1
RhoFloor.Frontier.Track96Floor 6 0 6 4 0 5 0
RhoFloor.Frontier.Track96Fourier 4 18 22 3 6 3 18
RhoFloor.Frontier.Track96Law 41 3 44 13 2 25 3
RhoFloor.Frontier.Track96Local 9 2 11 5 1 7 2
RhoFloor.Frontier.Track96Matching 16 4 20 7 0 13 4
RhoFloor.Frontier.Track96Minimum 19 2 21 6 2 12 2
RhoFloor.Frontier.Track96Moments 21 3 24 10 2 14 3
RhoFloor.Frontier.Track96Packing 14 19 33 5 0 9 19
RhoFloor.Frontier.Track96Pads 10 7 17 7 1 8 7
RhoFloor.Frontier.Track96Pass 30 4 34 7 3 17 4
RhoFloor.Frontier.Track96Pivots 17 13 30 7 0 12 13
RhoFloor.Frontier.Track96Prices 27 1 28 7 1 16 1
RhoFloor.Frontier.Track96Rectangle 23 9 32 10 1 17 9
RhoFloor.Frontier.Track96Restriction 14 15 29 9 2 11 15
RhoFloor.Frontier.Track96Schur 10 2 12 6 2 8 2
RhoFloor.Frontier.Track96Signed 19 4 23 4 1 12 4
RhoFloor.Frontier.Track96Squares 8 2 10 4 1 7 2
RhoFloor.Frontier.Track96Transport 12 2 14 7 0 10 2
RhoFloor.Frontier.Track96Tree 10 4 14 5 0 7 4
RhoFloor.Frontier.Track96TreeRank 9 4 13 3 1 7 4
RhoFloor.Frontier.Track96Triangular 4 14 18 2 2 2 14
RhoFloor.Frontier.Track96Triples 2 6 8 2 1 2 6
PASS 31 modules 608 entries 418 public 190 private, 608 distinct kernel names
PASS 170 source components + 1 capstone, 34 private source theorems, 121 public helpers
PASS direct proof constants and isDefEq 170/170
PASS 126 kernel definitions reachable from RhoFloor.Track96.track96_master_capstone
Closure 25915 constants, assumptions #[propext, Classical.choice, Quot.sound]
```

## Repository foundation check

```bash
modules=()
for file in RhoFloor/Frontier/Track96*.lean; do
  name=${file%.lean}
  modules+=("${name//\//.}")
done
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 3 env LEAN_NUM_THREADS=1 lake env lean --run scripts/Axioms.lean "${modules[@]}"
```

```text
RhoFloor.Frontier.Track96: 1 decls checked, bad=0
RhoFloor.Frontier.Track96Adversary: 9 decls checked, bad=0
RhoFloor.Frontier.Track96Blocks: 15 decls checked, bad=0
RhoFloor.Frontier.Track96Centroid: 20 decls checked, bad=0
RhoFloor.Frontier.Track96Chart: 35 decls checked, bad=0
RhoFloor.Frontier.Track96Constants: 16 decls checked, bad=0
RhoFloor.Frontier.Track96Elimination: 12 decls checked, bad=0
RhoFloor.Frontier.Track96Error: 27 decls checked, bad=0
RhoFloor.Frontier.Track96Fibers: 10 decls checked, bad=0
RhoFloor.Frontier.Track96Floor: 6 decls checked, bad=0
RhoFloor.Frontier.Track96Fourier: 22 decls checked, bad=0
RhoFloor.Frontier.Track96Law: 44 decls checked, bad=0
RhoFloor.Frontier.Track96Local: 11 decls checked, bad=0
RhoFloor.Frontier.Track96Matching: 20 decls checked, bad=0
RhoFloor.Frontier.Track96Minimum: 21 decls checked, bad=0
RhoFloor.Frontier.Track96Moments: 24 decls checked, bad=0
RhoFloor.Frontier.Track96Packing: 33 decls checked, bad=0
RhoFloor.Frontier.Track96Pads: 17 decls checked, bad=0
RhoFloor.Frontier.Track96Pass: 34 decls checked, bad=0
RhoFloor.Frontier.Track96Pivots: 30 decls checked, bad=0
RhoFloor.Frontier.Track96Prices: 28 decls checked, bad=0
RhoFloor.Frontier.Track96Rectangle: 32 decls checked, bad=0
RhoFloor.Frontier.Track96Restriction: 29 decls checked, bad=0
RhoFloor.Frontier.Track96Schur: 12 decls checked, bad=0
RhoFloor.Frontier.Track96Signed: 23 decls checked, bad=0
RhoFloor.Frontier.Track96Squares: 10 decls checked, bad=0
RhoFloor.Frontier.Track96Transport: 14 decls checked, bad=0
RhoFloor.Frontier.Track96Tree: 14 decls checked, bad=0
RhoFloor.Frontier.Track96TreeRank: 13 decls checked, bad=0
RhoFloor.Frontier.Track96Triangular: 18 decls checked, bad=0
RhoFloor.Frontier.Track96Triples: 8 decls checked, bad=0
TOTAL: 31 modules, 608 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

## Frozen examples

```bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 3 env LEAN_NUM_THREADS=1 python3 -W error -B sketches/blueprints/seam_17c_avoid_chasm/probe_seam17c.py
```

```text
price regions 4 exact ratio 951301/256909 3.7028714447528115
signed sweeps 30, all three branches, no hits
projected rectangle words 94092 first hole 0x4
mixed dimensions 1023 1767 (2046, 3069, 4092) matching triple keys 465775
16D m,Q,L,dim,distinct 30077616128 15051259904 15034220544 15043395584 30061359104
rank chart 65536 round trips, low rank 226
centroid contexts, affine pad slot counts ok
unused top-level functions 0 of 16
```

## Independent verifier

```bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 3 env LEAN_NUM_THREADS=1 python3 -W error -B sketches/frontier_tracks/track96_seam17c_avoid_below_4m_and_formula_cuts/verify_track96.py
```

```text
PASS rational minima x 10^6 floored [58165, 108334, 10485, 87, 16348, 296837, 24, 4478], thresholds 951301/256909 and 1208210/256909
PASS 31 matchings, 1767 independent outputs, densities 2046/3069/4092, rectangle 94092, first hole 4
PASS seven-shift overlap and both-sign Fourier tests on 8771 unordered triples
PASS path and tree masks through 40 free leaves, 16D counts (30077616128, 15051259904, 15034220544, 15043395584, 30061359104)
PASS 65536 chart round trips, 226 rank-at-most-one matrices, side-16 one-bit escape
PASS CPU 3, hashes 2/2 frozen + 34 pinned, 31 modules plus Audit, raw bans 0, unused Python functions 0
PASS 170 public components plus capstone, 136 non-entry definitions and abbreviations, unused 0
PASS 368 category-checked negative controls
```

## Whitespace check

```bash
git diff --check && git diff --cached --check
```

```text
```
