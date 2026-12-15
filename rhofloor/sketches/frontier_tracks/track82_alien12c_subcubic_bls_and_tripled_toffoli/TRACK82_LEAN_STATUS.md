# Track 82 Lean status

**Verified locally with Lean 4.36.0.** The parent commit is `4aec9c086997a6106c7d697e5e03ec643d70274c`. The branch is `explore/alien-hunter-12c-catalytic-wires-reversible-diagonalization`. The change adds only Track 82 sources and this directory. The Stage 1 byte digests match. No prior-track file was edited.

`RhoFloor.Frontier.Track82` builds successfully. The 39 modules and the stand-alone audit all passed strict elaboration with warnings treated as errors. The capstone `RhoFloor.Track82.track82_master_capstone` contains 264 component theorem leaves. The 38 component modules and the umbrella together have 265 public and 29 private source theorems. All 123 ranged definitions and abbreviations occur in the transitive dependencies of the capstone. The independent scanner checks their use outside their own declaration bodies.

The results include a refutation of the unrestricted ceiling. The valid budget restrictions, finite logarithmic correction, choice of the code parameters and basis, affine-product model, conditional field bound and scope of the time estimates are specified in `BRIEF.md`. The elementary batching proof uses no sorting-network theorem. Neither a machine running time for the reversible construction nor a general fan-in-two circuit bound is certified.

## Inventory

LOC counts physical lines including blanks. Declaration counts use all constants in the private-level module data. The two source columns count user-written theorem or lemma declarations. The last two columns include every kernel `thmInfo`, including generated helpers and proof-valued projections. The 155-line stand-alone `Audit.lean` has one public and seven private source definitions and no source theorems. It is a verification program separate from the 39 audited modules.

| Module | LOC | Public decls | Private decls | Total decls | Public source | Private source | Public thmInfo | Private thmInfo |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Track82 | 577 | 1 | 0 | 1 | 1 | 0 | 1 | 0 |
| Track82AffineProducts | 55 | 32 | 0 | 32 | 2 | 0 | 12 | 0 |
| Track82Asymmetric | 130 | 5 | 2 | 7 | 5 | 0 | 5 | 2 |
| Track82Batch | 115 | 22 | 7 | 29 | 6 | 0 | 16 | 7 |
| Track82Capacity | 99 | 5 | 14 | 19 | 5 | 3 | 5 | 14 |
| Track82Catalytic | 125 | 14 | 2 | 16 | 5 | 0 | 7 | 2 |
| Track82Chart | 82 | 2 | 5 | 7 | 2 | 1 | 2 | 5 |
| Track82Code | 64 | 12 | 2 | 14 | 1 | 0 | 11 | 2 |
| Track82Cubic | 188 | 24 | 4 | 28 | 9 | 1 | 16 | 3 |
| Track82Decoder | 115 | 21 | 1 | 22 | 7 | 0 | 13 | 1 |
| Track82Direct | 117 | 12 | 6 | 18 | 7 | 0 | 10 | 6 |
| Track82Dirty | 175 | 10 | 2 | 12 | 8 | 0 | 8 | 2 |
| Track82Duality | 173 | 21 | 14 | 35 | 14 | 0 | 18 | 14 |
| Track82Encoding | 161 | 75 | 5 | 80 | 11 | 0 | 39 | 5 |
| Track82Family | 118 | 56 | 31 | 87 | 4 | 0 | 54 | 31 |
| Track82Five | 189 | 1 | 30 | 31 | 1 | 15 | 1 | 29 |
| Track82Hops | 103 | 22 | 2 | 24 | 9 | 0 | 10 | 2 |
| Track82Idempotence | 109 | 32 | 10 | 42 | 8 | 0 | 17 | 10 |
| Track82Interpolate | 137 | 15 | 2 | 17 | 12 | 0 | 12 | 2 |
| Track82Kronecker | 126 | 20 | 8 | 28 | 11 | 0 | 16 | 8 |
| Track82Leading | 158 | 15 | 22 | 37 | 4 | 3 | 7 | 22 |
| Track82Mixed | 64 | 4 | 0 | 4 | 3 | 0 | 4 | 0 |
| Track82Moore | 90 | 5 | 2 | 7 | 4 | 0 | 4 | 2 |
| Track82Newton | 97 | 6 | 6 | 12 | 6 | 0 | 6 | 6 |
| Track82Parity | 105 | 9 | 4 | 13 | 6 | 0 | 7 | 4 |
| Track82Plane | 193 | 8 | 21 | 29 | 5 | 3 | 7 | 21 |
| Track82Plotkin | 185 | 36 | 3 | 39 | 8 | 0 | 18 | 3 |
| Track82Power | 86 | 13 | 2 | 15 | 9 | 0 | 12 | 2 |
| Track82Prescription | 117 | 16 | 11 | 27 | 4 | 1 | 12 | 11 |
| Track82Rates | 154 | 19 | 32 | 51 | 10 | 1 | 13 | 32 |
| Track82Raw | 113 | 11 | 1 | 12 | 10 | 0 | 10 | 1 |
| Track82Routing | 101 | 12 | 16 | 28 | 9 | 0 | 10 | 16 |
| Track82Savings | 105 | 12 | 23 | 35 | 11 | 0 | 11 | 23 |
| Track82Separation | 121 | 8 | 1 | 9 | 8 | 1 | 8 | 1 |
| Track82Shift | 136 | 18 | 8 | 26 | 9 | 0 | 14 | 8 |
| Track82Signals | 96 | 23 | 2 | 25 | 11 | 0 | 12 | 2 |
| Track82Swaps | 92 | 22 | 0 | 22 | 8 | 0 | 17 | 0 |
| Track82Tellegen | 109 | 10 | 7 | 17 | 3 | 0 | 6 | 7 |
| Track82Tree | 107 | 54 | 5 | 59 | 9 | 0 | 19 | 5 |
| **Total** | 5187 | 703 | 313 | 1016 | 265 | 29 | 470 | 311 |

## Reproduction

Run from the `rhofloor` directory in the worktree with the repository's dependencies available. The shell function wraps each invocation separately. The successful build reported `Build completed successfully (5639 jobs).` Each of the 40 strict checks exited with status zero. The wrapper's changing scope IDs are written to standard error. The transcripts below give the tools' standard output.

```bash
set -euo pipefail
function track82_resource_scope() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 "$@"
}
D=sketches/frontier_tracks/track82_alien12c_subcubic_bls_and_tripled_toffoli
F=RhoFloor/Frontier
track82_resource_scope lake build RhoFloor.Frontier.Track82
search_path=$(track82_resource_scope lake env printenv LEAN_PATH)
for source in "$F"/Track82*.lean "$D"/Audit.lean
do
  track82_resource_scope env LEAN_PATH="$search_path" lean -DautoImplicit=false -DwarningAsError=true "$source"
done
track82_resource_scope lake env lean -DwarningAsError=true --run "$D/Audit.lean"
track82_resource_scope lake env lean --run scripts/Axioms.lean "$F"/Track82*.lean
taskset -c 1 python3 "$D/verify_track82.py"
git diff --check
git diff --cached --check
```

## Audit method

The audit discovers files on disk, imports each with `importAll` and private-level data, and rejects imported Track 82 modules missing from the inventory. It traverses declaration types and bodies, including proof bodies, opaque bodies, inductive constructors and recursor rules. It accepts only the three displayed foundational assumptions. The additional reachability traversal starts at the capstone itself.

Public `thmInfo` entries with `Lean.declRangeExt` source ranges are collected independently of the capstone. Proof projections are identified by Lean's projection metadata. The audit classifies range-free generated theorem names explicitly and fails closed on unknown helpers. It recursively separates conjunctions by their `And.intro` proofs, checks both set inclusions, rejects duplicate witnesses, compares each leaf type using `Meta.isDefEq` and requires a direct reference to the very same theorem constant. Conjunction-valued theorem leaves are kept intact.

The Python program requires only the standard library and Linux CPU affinity. It scans raw strings for the requested exclusions, removes nested comments and strings for the declaration scan (supporting stacked attributes, multi-modifier combinations, guillemet-quoted identifiers, and failing closed on unrecognized `theorem`/`lemma` syntax), checks type and proof tree structure and labels, runs a file-scoped lexical cross-reference heuristic for definitions (complementing `Audit.lean`'s exact kernel reachability proof), and recomputes the Stage 1 SHA-256 digests. Its numerical checks use integer arithmetic, truth tables and binary elimination. The 32 in-memory negative controls cover all ten forbidden substrings, excessive length, local URLs, missing imports, altered types and proofs, missing theorem and lemma entries (including combined modifiers, quoted identifiers, and unrecognized declaration syntax), unused declarations (including private, public, and same-file names colliding with a field projection), changed Stage 1 bytes and a damaged multiplier. These tests leave the worktree untouched.

## Stand-alone audit output

```text
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track82 1 0 1 1 0 1 0
RhoFloor.Frontier.Track82AffineProducts 32 0 32 2 0 12 0
RhoFloor.Frontier.Track82Asymmetric 5 2 7 5 0 5 2
RhoFloor.Frontier.Track82Batch 22 7 29 6 0 16 7
RhoFloor.Frontier.Track82Capacity 5 14 19 5 3 5 14
RhoFloor.Frontier.Track82Catalytic 14 2 16 5 0 7 2
RhoFloor.Frontier.Track82Chart 2 5 7 2 1 2 5
RhoFloor.Frontier.Track82Code 12 2 14 1 0 11 2
RhoFloor.Frontier.Track82Cubic 24 4 28 9 1 16 3
RhoFloor.Frontier.Track82Decoder 21 1 22 7 0 13 1
RhoFloor.Frontier.Track82Direct 12 6 18 7 0 10 6
RhoFloor.Frontier.Track82Dirty 10 2 12 8 0 8 2
RhoFloor.Frontier.Track82Duality 21 14 35 14 0 18 14
RhoFloor.Frontier.Track82Encoding 75 5 80 11 0 39 5
RhoFloor.Frontier.Track82Family 56 31 87 4 0 54 31
RhoFloor.Frontier.Track82Five 1 30 31 1 15 1 29
RhoFloor.Frontier.Track82Hops 22 2 24 9 0 10 2
RhoFloor.Frontier.Track82Idempotence 32 10 42 8 0 17 10
RhoFloor.Frontier.Track82Interpolate 15 2 17 12 0 12 2
RhoFloor.Frontier.Track82Kronecker 20 8 28 11 0 16 8
RhoFloor.Frontier.Track82Leading 15 22 37 4 3 7 22
RhoFloor.Frontier.Track82Mixed 4 0 4 3 0 4 0
RhoFloor.Frontier.Track82Moore 5 2 7 4 0 4 2
RhoFloor.Frontier.Track82Newton 6 6 12 6 0 6 6
RhoFloor.Frontier.Track82Parity 9 4 13 6 0 7 4
RhoFloor.Frontier.Track82Plane 8 21 29 5 3 7 21
RhoFloor.Frontier.Track82Plotkin 36 3 39 8 0 18 3
RhoFloor.Frontier.Track82Power 13 2 15 9 0 12 2
RhoFloor.Frontier.Track82Prescription 16 11 27 4 1 12 11
RhoFloor.Frontier.Track82Rates 19 32 51 10 1 13 32
RhoFloor.Frontier.Track82Raw 11 1 12 10 0 10 1
RhoFloor.Frontier.Track82Routing 12 16 28 9 0 10 16
RhoFloor.Frontier.Track82Savings 12 23 35 11 0 11 23
RhoFloor.Frontier.Track82Separation 8 1 9 8 1 8 1
RhoFloor.Frontier.Track82Shift 18 8 26 9 0 14 8
RhoFloor.Frontier.Track82Signals 23 2 25 11 0 12 2
RhoFloor.Frontier.Track82Swaps 22 0 22 8 0 17 0
RhoFloor.Frontier.Track82Tellegen 10 7 17 3 0 6 7
RhoFloor.Frontier.Track82Tree 54 5 59 9 0 19 5
PASS 39 modules 1016 declarations 703 public 313 private
PASS 264 source components + 1 capstone, 29 private source theorems, 205 public helpers
PASS direct proof constants and isDefEq 264/264
PASS 123 ranged definitions reachable from the capstone
Closure 38931 constants, assumptions #[propext, Classical.choice, Quot.sound]
```

## Repository audit output for Track 82

```text
RhoFloor.Frontier.Track82: 1 decls checked, bad=0
RhoFloor.Frontier.Track82AffineProducts: 32 decls checked, bad=0
RhoFloor.Frontier.Track82Asymmetric: 7 decls checked, bad=0
RhoFloor.Frontier.Track82Batch: 29 decls checked, bad=0
RhoFloor.Frontier.Track82Capacity: 19 decls checked, bad=0
RhoFloor.Frontier.Track82Catalytic: 16 decls checked, bad=0
RhoFloor.Frontier.Track82Chart: 7 decls checked, bad=0
RhoFloor.Frontier.Track82Code: 14 decls checked, bad=0
RhoFloor.Frontier.Track82Cubic: 28 decls checked, bad=0
RhoFloor.Frontier.Track82Decoder: 22 decls checked, bad=0
RhoFloor.Frontier.Track82Direct: 18 decls checked, bad=0
RhoFloor.Frontier.Track82Dirty: 12 decls checked, bad=0
RhoFloor.Frontier.Track82Duality: 35 decls checked, bad=0
RhoFloor.Frontier.Track82Encoding: 80 decls checked, bad=0
RhoFloor.Frontier.Track82Family: 87 decls checked, bad=0
RhoFloor.Frontier.Track82Five: 31 decls checked, bad=0
RhoFloor.Frontier.Track82Hops: 24 decls checked, bad=0
RhoFloor.Frontier.Track82Idempotence: 42 decls checked, bad=0
RhoFloor.Frontier.Track82Interpolate: 17 decls checked, bad=0
RhoFloor.Frontier.Track82Kronecker: 28 decls checked, bad=0
RhoFloor.Frontier.Track82Leading: 37 decls checked, bad=0
RhoFloor.Frontier.Track82Mixed: 4 decls checked, bad=0
RhoFloor.Frontier.Track82Moore: 7 decls checked, bad=0
RhoFloor.Frontier.Track82Newton: 12 decls checked, bad=0
RhoFloor.Frontier.Track82Parity: 13 decls checked, bad=0
RhoFloor.Frontier.Track82Plane: 29 decls checked, bad=0
RhoFloor.Frontier.Track82Plotkin: 39 decls checked, bad=0
RhoFloor.Frontier.Track82Power: 15 decls checked, bad=0
RhoFloor.Frontier.Track82Prescription: 27 decls checked, bad=0
RhoFloor.Frontier.Track82Rates: 51 decls checked, bad=0
RhoFloor.Frontier.Track82Raw: 12 decls checked, bad=0
RhoFloor.Frontier.Track82Routing: 28 decls checked, bad=0
RhoFloor.Frontier.Track82Savings: 35 decls checked, bad=0
RhoFloor.Frontier.Track82Separation: 9 decls checked, bad=0
RhoFloor.Frontier.Track82Shift: 26 decls checked, bad=0
RhoFloor.Frontier.Track82Signals: 25 decls checked, bad=0
RhoFloor.Frontier.Track82Swaps: 22 decls checked, bad=0
RhoFloor.Frontier.Track82Tellegen: 17 decls checked, bad=0
RhoFloor.Frontier.Track82Tree: 59 decls checked, bad=0
TOTAL: 39 modules, 1016 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

## Independent verifier output

```text
PASS CPU 1, three Stage 1 SHA-256 digests
PASS 39 modules plus Audit, LOC < 1500, raw bans and local URL checks
PASS 264 public component theorems/lemmas + capstone, 29 private
PASS 123 definitions/abbreviations, 0 unused (file-scoped lexical heuristic; Audit.lean certifies kernel reachability)
PASS 1024 five-bit products, cost and code parameters, ranks, ceilings, replay
PASS rejected 32/32 negative controls
```
