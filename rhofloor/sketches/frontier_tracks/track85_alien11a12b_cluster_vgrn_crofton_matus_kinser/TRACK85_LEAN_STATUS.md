# Track 85 Lean status

The target `RhoFloor.Frontier.Track85` built successfully. All 30 Track 85 modules also passed individual elaboration with warnings promoted to errors. The standalone audit and repository checker passed on all 986 module declaration entries (984 distinct kernel names, since `Cuts.blocks.eq_1` and `Cuts.leaves.eq_1` each occur in both `Track85Incidence` and `Track85Duads` with identical kernel types and proof bodies). All 117 public component theorems appear in the capstone with their original types and direct proof constants, and all 161 kernel-registered source definitions (including the 146 named `def`/`abbrev` items, 3 instances, and structure projections with source ranges) are transitively reached from the capstone. The dependency traversal covers the types and bodies of public and private roots, inductive blocks, constructors and recursor rules.

## Source inventory

LOC counts physical lines, including blank lines and comments. The source columns distinguish named declarations from the three anonymous instances. The last two columns count per-module constant entries from private-level Lean imports, including generated helpers (986 module entries totaling 984 distinct kernel names). The umbrella's single public theorem is the capstone.

| Module | LOC | Public proofs | Private proofs | Public defs | Private defs | Abbrevs | Structures | Inductives | Instances | Public constants | Private constants |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Track85 | 273 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 |
| Track85And | 131 | 7 | 0 | 3 | 0 | 2 | 0 | 0 | 0 | 14 | 0 |
| Track85Average | 116 | 3 | 3 | 2 | 0 | 1 | 0 | 0 | 0 | 8 | 6 |
| Track85Benchmarks | 87 | 7 | 0 | 1 | 8 | 0 | 0 | 0 | 0 | 14 | 29 |
| Track85Chromatic | 107 | 2 | 1 | 5 | 0 | 1 | 0 | 0 | 0 | 15 | 17 |
| Track85Cluster | 131 | 7 | 0 | 5 | 0 | 3 | 0 | 0 | 0 | 20 | 1 |
| Track85Contracted | 52 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 2 | 25 |
| Track85Crofton | 114 | 6 | 2 | 6 | 0 | 0 | 0 | 0 | 1 | 19 | 13 |
| Track85Cuts | 102 | 10 | 0 | 11 | 0 | 2 | 0 | 0 | 0 | 36 | 2 |
| Track85Cycle | 108 | 5 | 0 | 7 | 0 | 1 | 0 | 0 | 0 | 18 | 5 |
| Track85Deletion | 106 | 3 | 0 | 6 | 0 | 3 | 1 | 0 | 0 | 37 | 1 |
| Track85Duads | 70 | 1 | 2 | 1 | 0 | 0 | 0 | 0 | 0 | 5 | 29 |
| Track85Flow | 219 | 4 | 8 | 14 | 0 | 2 | 0 | 0 | 1 | 53 | 23 |
| Track85Heawood | 373 | 1 | 42 | 1 | 0 | 0 | 0 | 0 | 0 | 2 | 170 |
| Track85Incidence | 97 | 1 | 3 | 1 | 0 | 0 | 0 | 0 | 0 | 6 | 30 |
| Track85Kinser | 126 | 6 | 3 | 5 | 0 | 0 | 1 | 0 | 0 | 25 | 3 |
| Track85Markov | 127 | 5 | 0 | 3 | 0 | 0 | 0 | 0 | 0 | 10 | 3 |
| Track85Masks | 147 | 5 | 0 | 6 | 0 | 2 | 1 | 0 | 0 | 40 | 4 |
| Track85Matus | 89 | 8 | 0 | 5 | 0 | 0 | 0 | 0 | 0 | 37 | 0 |
| Track85Meet | 103 | 3 | 0 | 2 | 0 | 1 | 0 | 0 | 0 | 7 | 1 |
| Track85Partition | 89 | 4 | 0 | 3 | 0 | 0 | 0 | 0 | 1 | 8 | 2 |
| Track85Petersen | 52 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 2 | 25 |
| Track85Planar | 43 | 1 | 3 | 1 | 0 | 0 | 0 | 0 | 0 | 2 | 10 |
| Track85Plane | 45 | 1 | 3 | 1 | 0 | 0 | 0 | 0 | 0 | 2 | 12 |
| Track85Product | 151 | 6 | 1 | 10 | 0 | 2 | 1 | 1 | 0 | 89 | 7 |
| Track85Rates | 48 | 7 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 7 | 1 |
| Track85Routing | 194 | 5 | 0 | 3 | 8 | 1 | 0 | 0 | 0 | 21 | 13 |
| Track85Rows | 59 | 2 | 1 | 3 | 0 | 0 | 1 | 0 | 0 | 23 | 1 |
| Track85Tutte | 44 | 1 | 3 | 1 | 0 | 0 | 0 | 0 | 0 | 2 | 11 |
| Track85Window | 90 | 4 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 5 | 12 |
| **Total** | 3493 | 118 | 79 | 109 | 16 | 21 | 5 | 1 | 3 | 530 | 456 |

`Audit.lean` is a standalone executable with four definitions. It is outside the library inventory and serves as the authoritative kernel reachability check for all source definitions (161/161 reached from the capstone). `verify_track85.py` reads source without invoking Lean. Its 349 named declarations comprise the theorem, definition, abbreviation, structure and inductive columns. The verifier checks Python lexical-scope reachability by declaration identity, Lean character literals, source order, import visibility, position-scoped local bindings, recursive patterns, and sub-block typed method calls. It rejects unmatched proof and definition keywords. Kernel elaboration, reachability, and proof constants are checked by Lean.

## Reproduction

Run in Bash from the specified worktree with its prepared package cache. The build target imports every new module. The repository's default root does not import the frontier track. The warning pass reuses the search path obtained from the wrapped Lake environment. The saved outputs below are standard output only. Systemd scope announcements on standard error are excluded.

```bash
set -euo pipefail
cd /home/futurepaul/dev/bitcoinmath-wt-alien11a/rhofloor
D=sketches/frontier_tracks/track85_alien11a12b_cluster_vgrn_crofton_matus_kinser
F=RhoFloor/Frontier
run85() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 2 env LEAN_NUM_THREADS=1 "$@"
}
run85 lake build RhoFloor.Frontier.Track85
LEAN_PATH="$(run85 lake env printenv LEAN_PATH)"
export LEAN_PATH
modules=()
for f in "$F"/Track85*.lean
do
  run85 lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true "$f"
  modules+=("RhoFloor.Frontier.$(basename "$f" .lean)")
done
run85 lake env lean -DwarningAsError=true --run "$D/Audit.lean"
run85 lake env lean --run scripts/Axioms.lean "${modules[@]}"
taskset -c 2 python3 -W error -B "$D/verify_track85.py"
git diff --check
git diff --cached --check
```

The following regenerates the exact type listing used in the brief. It writes only to the local build directory.

```bash
mkdir -p .lake/t85
{
  echo 'import RhoFloor.Frontier.Track85'
  echo 'set_option pp.proofs true'
  echo 'set_option format.width 110'
  sed -n 's/^ *(type_of% @\([^)]*\)).*/#check RhoFloor.Track85.\1/p' "$F/Track85.lean"
} >.lake/t85/Types.lean
run85 lake env lean .lake/t85/Types.lean
```

## Audit.lean stdout

```text
RhoFloor.Frontier.Track85Cluster 20 public 1 private 21 total
RhoFloor.Frontier.Track85Masks 40 public 4 private 44 total
RhoFloor.Frontier.Track85Partition 8 public 2 private 10 total
RhoFloor.Frontier.Track85Rows 23 public 1 private 24 total
RhoFloor.Frontier.Track85Contracted 2 public 25 private 27 total
RhoFloor.Frontier.Track85Petersen 2 public 25 private 27 total
RhoFloor.Frontier.Track85Heawood 2 public 170 private 172 total
RhoFloor.Frontier.Track85Plane 2 public 12 private 14 total
RhoFloor.Frontier.Track85Tutte 2 public 11 private 13 total
RhoFloor.Frontier.Track85Planar 2 public 10 private 12 total
RhoFloor.Frontier.Track85Chromatic 15 public 17 private 32 total
RhoFloor.Frontier.Track85Routing 21 public 13 private 34 total
RhoFloor.Frontier.Track85Matus 37 public 0 private 37 total
RhoFloor.Frontier.Track85And 14 public 0 private 14 total
RhoFloor.Frontier.Track85Deletion 37 public 1 private 38 total
RhoFloor.Frontier.Track85Product 89 public 7 private 96 total
RhoFloor.Frontier.Track85Window 5 public 12 private 17 total
RhoFloor.Frontier.Track85Rates 7 public 1 private 8 total
RhoFloor.Frontier.Track85Average 8 public 6 private 14 total
RhoFloor.Frontier.Track85Cuts 36 public 2 private 38 total
RhoFloor.Frontier.Track85Incidence 6 public 30 private 36 total
RhoFloor.Frontier.Track85Duads 5 public 29 private 34 total
RhoFloor.Frontier.Track85Benchmarks 14 public 29 private 43 total
RhoFloor.Frontier.Track85Crofton 19 public 13 private 32 total
RhoFloor.Frontier.Track85Cycle 18 public 5 private 23 total
RhoFloor.Frontier.Track85Flow 53 public 23 private 76 total
RhoFloor.Frontier.Track85Kinser 25 public 3 private 28 total
RhoFloor.Frontier.Track85Markov 10 public 3 private 13 total
RhoFloor.Frontier.Track85Meet 7 public 1 private 8 total
RhoFloor.Frontier.Track85 1 public 0 private 1 total
PASS 30 modules 986 module entries (984 distinct kernel names) 530 public 456 private
PASS completeness 117 component source theorems + 1 capstone = 118, 178 generated helpers
PASS kernel reachability 161/161 source definitions reached from capstone
Closure 54519 constants, assumptions #[propext, Classical.choice, Quot.sound]
PASS isDefEq and proof constants 117/117
```

## scripts/Axioms.lean stdout

```text
RhoFloor.Frontier.Track85: 1 decls checked, bad=0
RhoFloor.Frontier.Track85And: 14 decls checked, bad=0
RhoFloor.Frontier.Track85Average: 14 decls checked, bad=0
RhoFloor.Frontier.Track85Benchmarks: 43 decls checked, bad=0
RhoFloor.Frontier.Track85Chromatic: 32 decls checked, bad=0
RhoFloor.Frontier.Track85Cluster: 21 decls checked, bad=0
RhoFloor.Frontier.Track85Contracted: 27 decls checked, bad=0
RhoFloor.Frontier.Track85Crofton: 32 decls checked, bad=0
RhoFloor.Frontier.Track85Cuts: 38 decls checked, bad=0
RhoFloor.Frontier.Track85Cycle: 23 decls checked, bad=0
RhoFloor.Frontier.Track85Deletion: 38 decls checked, bad=0
RhoFloor.Frontier.Track85Duads: 34 decls checked, bad=0
RhoFloor.Frontier.Track85Flow: 76 decls checked, bad=0
RhoFloor.Frontier.Track85Heawood: 172 decls checked, bad=0
RhoFloor.Frontier.Track85Incidence: 36 decls checked, bad=0
RhoFloor.Frontier.Track85Kinser: 28 decls checked, bad=0
RhoFloor.Frontier.Track85Markov: 13 decls checked, bad=0
RhoFloor.Frontier.Track85Masks: 44 decls checked, bad=0
RhoFloor.Frontier.Track85Matus: 37 decls checked, bad=0
RhoFloor.Frontier.Track85Meet: 8 decls checked, bad=0
RhoFloor.Frontier.Track85Partition: 10 decls checked, bad=0
RhoFloor.Frontier.Track85Petersen: 27 decls checked, bad=0
RhoFloor.Frontier.Track85Planar: 12 decls checked, bad=0
RhoFloor.Frontier.Track85Plane: 14 decls checked, bad=0
RhoFloor.Frontier.Track85Product: 96 decls checked, bad=0
RhoFloor.Frontier.Track85Rates: 8 decls checked, bad=0
RhoFloor.Frontier.Track85Routing: 34 decls checked, bad=0
RhoFloor.Frontier.Track85Rows: 24 decls checked, bad=0
RhoFloor.Frontier.Track85Tutte: 13 decls checked, bad=0
RhoFloor.Frontier.Track85Window: 17 decls checked, bad=0
TOTAL: 30 modules, 986 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

## verify_track85.py stdout

```text
PASS 3 frozen hashes, hygiene, 30 Lean files, 349 named declarations, 117 public components, 146 live definitions
PASS 112 negative controls with 17 checked failure categories
PASS Heawood 9/32 < cut 1/3 (128 rank rows, comparison 9/28)
PASS Plane 34/171 < cut 16/69 (9 rank rows, comparison 1795/9018)
PASS Tutte 11/89 < cut 1/8 (8 rank rows, comparison 81/652)
PASS Planar 8/7 < cut 4/3 (7 rank rows, attained)
PASS Petersen 13/8 < cut 5/3 (24 rank rows, comparison 48/29, attained)
PASS Contracted 13/8 < cut 5/3 (24 rank rows, comparison 48/29, attained)
PASS Chromatic 3/2 < cut 2 (three colors, attained)
PASS Kinser telescope n=4..54, Shannon I5=-1, all 923521 nonempty subset Ingletons
PASS Matus 14 rows coefficientwise, Vamos equality, 34/33 sharp at s=1
PASS 625 four-site projections x 15 hyperedges, rectangles, AND d! for d=0..4
PASS product loads and basis decoding n=3..17, cycle MAIS 3 and 6
PASS C5 binary rank 6, all 15 targets modulo known rows, 225 decoder entries
PASS Track 85
```
