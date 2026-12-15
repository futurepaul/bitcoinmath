# Track 84 Lean status

The Track 84 Lake target built successfully (18,407 jobs including dependencies). All 43 library modules and the standalone driver passed individually with warnings promoted to errors. Both audits and the independent finite verifier exited successfully. The [brief](BRIEF.md) contains all 221 component signatures. The [proof guide](PROOF_DRAFT.md) explains the cyclic degree obstruction and the exterior-mask qualification.

## Inventory

LOC counts physical lines. The next four columns count source declarations. Public and private refer to source theorems and lemmas in those two columns. The last three count per-module kernel declaration entries, including compiler-generated helpers (690 module declaration entries corresponding to **687 distinct kernel names**, since `vars.eq_1` appears in three modules and `dataBit.eq_1` in two modules with identical kernel types and bodies). The sole theorem of the umbrella is the capstone. The standalone audit driver has 378 lines and is outside the library.

| Module | LOC | Public proofs | Private proofs | Defs | Abbrevs | Kernel public | Kernel private | Kernel total |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| [Track84](../../../RhoFloor/Frontier/Track84.lean) | 493 | 1 | 0 | 0 | 0 | 1 | 0 | 1 |
| [Track84Balance](../../../RhoFloor/Frontier/Track84Balance.lean) | 56 | 3 | 0 | 0 | 0 | 3 | 5 | 8 |
| [Track84Batch](../../../RhoFloor/Frontier/Track84Batch.lean) | 101 | 4 | 0 | 1 | 0 | 5 | 1 | 6 |
| [Track84Bias](../../../RhoFloor/Frontier/Track84Bias.lean) | 90 | 6 | 1 | 0 | 0 | 6 | 1 | 7 |
| [Track84Breaker](../../../RhoFloor/Frontier/Track84Breaker.lean) | 158 | 8 | 0 | 3 | 1 | 18 | 10 | 28 |
| [Track84Budget](../../../RhoFloor/Frontier/Track84Budget.lean) | 35 | 3 | 0 | 0 | 0 | 3 | 0 | 3 |
| [Track84Ceilings](../../../RhoFloor/Frontier/Track84Ceilings.lean) | 122 | 6 | 0 | 3 | 0 | 21 | 13 | 34 |
| [Track84Chi](../../../RhoFloor/Frontier/Track84Chi.lean) | 108 | 5 | 1 | 6 | 2 | 22 | 6 | 28 |
| [Track84ChiRank](../../../RhoFloor/Frontier/Track84ChiRank.lean) | 153 | 6 | 1 | 3 | 0 | 13 | 13 | 26 |
| [Track84Cliff](../../../RhoFloor/Frontier/Track84Cliff.lean) | 174 | 6 | 1 | 1 | 0 | 10 | 9 | 19 |
| [Track84CodeBias](../../../RhoFloor/Frontier/Track84CodeBias.lean) | 92 | 3 | 0 | 1 | 0 | 9 | 1 | 10 |
| [Track84Core](../../../RhoFloor/Frontier/Track84Core.lean) | 92 | 6 | 0 | 0 | 0 | 6 | 8 | 14 |
| [Track84Cost](../../../RhoFloor/Frontier/Track84Cost.lean) | 117 | 9 | 0 | 3 | 1 | 13 | 1 | 14 |
| [Track84Cyclic](../../../RhoFloor/Frontier/Track84Cyclic.lean) | 101 | 4 | 0 | 1 | 0 | 7 | 6 | 13 |
| [Track84DAG](../../../RhoFloor/Frontier/Track84DAG.lean) | 189 | 4 | 1 | 3 | 0 | 10 | 3 | 13 |
| [Track84Dispatch](../../../RhoFloor/Frontier/Track84Dispatch.lean) | 114 | 5 | 0 | 3 | 0 | 13 | 1 | 14 |
| [Track84Faces](../../../RhoFloor/Frontier/Track84Faces.lean) | 119 | 5 | 1 | 5 | 0 | 11 | 1 | 12 |
| [Track84Garbage](../../../RhoFloor/Frontier/Track84Garbage.lean) | 152 | 7 | 1 | 2 | 0 | 10 | 9 | 19 |
| [Track84Glue](../../../RhoFloor/Frontier/Track84Glue.lean) | 123 | 6 | 0 | 1 | 0 | 7 | 1 | 8 |
| [Track84Gold](../../../RhoFloor/Frontier/Track84Gold.lean) | 121 | 5 | 0 | 0 | 0 | 5 | 5 | 10 |
| [Track84GoldInverse](../../../RhoFloor/Frontier/Track84GoldInverse.lean) | 96 | 3 | 0 | 0 | 0 | 4 | 10 | 14 |
| [Track84Keccak](../../../RhoFloor/Frontier/Track84Keccak.lean) | 110 | 5 | 1 | 2 | 0 | 9 | 8 | 17 |
| [Track84MDS](../../../RhoFloor/Frontier/Track84MDS.lean) | 107 | 5 | 2 | 3 | 1 | 12 | 18 | 30 |
| [Track84Masks](../../../RhoFloor/Frontier/Track84Masks.lean) | 60 | 2 | 0 | 1 | 0 | 4 | 1 | 5 |
| [Track84Midpoint](../../../RhoFloor/Frontier/Track84Midpoint.lean) | 146 | 6 | 4 | 2 | 0 | 13 | 14 | 27 |
| [Track84Pairs](../../../RhoFloor/Frontier/Track84Pairs.lean) | 72 | 4 | 0 | 1 | 0 | 6 | 2 | 8 |
| [Track84Parity](../../../RhoFloor/Frontier/Track84Parity.lean) | 129 | 9 | 0 | 6 | 2 | 19 | 3 | 22 |
| [Track84Pieces](../../../RhoFloor/Frontier/Track84Pieces.lean) | 94 | 3 | 1 | 1 | 0 | 4 | 2 | 6 |
| [Track84Pivot](../../../RhoFloor/Frontier/Track84Pivot.lean) | 103 | 6 | 0 | 5 | 0 | 14 | 4 | 18 |
| [Track84Powers](../../../RhoFloor/Frontier/Track84Powers.lean) | 107 | 6 | 0 | 4 | 0 | 20 | 4 | 24 |
| [Track84Prefixes](../../../RhoFloor/Frontier/Track84Prefixes.lean) | 83 | 5 | 0 | 1 | 0 | 6 | 2 | 8 |
| [Track84Quartic](../../../RhoFloor/Frontier/Track84Quartic.lean) | 78 | 3 | 0 | 1 | 0 | 5 | 0 | 5 |
| [Track84Ranks](../../../RhoFloor/Frontier/Track84Ranks.lean) | 144 | 6 | 0 | 5 | 0 | 13 | 4 | 17 |
| [Track84SL2](../../../RhoFloor/Frontier/Track84SL2.lean) | 112 | 7 | 0 | 1 | 0 | 8 | 1 | 9 |
| [Track84Scale](../../../RhoFloor/Frontier/Track84Scale.lean) | 88 | 5 | 0 | 0 | 0 | 5 | 13 | 18 |
| [Track84Scan](../../../RhoFloor/Frontier/Track84Scan.lean) | 140 | 5 | 0 | 5 | 1 | 19 | 5 | 24 |
| [Track84Search](../../../RhoFloor/Frontier/Track84Search.lean) | 119 | 5 | 1 | 1 | 0 | 8 | 8 | 16 |
| [Track84Slices](../../../RhoFloor/Frontier/Track84Slices.lean) | 143 | 5 | 0 | 7 | 2 | 17 | 0 | 17 |
| [Track84Spacing](../../../RhoFloor/Frontier/Track84Spacing.lean) | 106 | 5 | 0 | 4 | 0 | 14 | 14 | 28 |
| [Track84Support](../../../RhoFloor/Frontier/Track84Support.lean) | 129 | 6 | 0 | 1 | 0 | 8 | 3 | 11 |
| [Track84Synthesis](../../../RhoFloor/Frontier/Track84Synthesis.lean) | 88 | 2 | 2 | 0 | 0 | 2 | 5 | 7 |
| [Track84Truth](../../../RhoFloor/Frontier/Track84Truth.lean) | 145 | 10 | 0 | 6 | 2 | 24 | 21 | 45 |
| [Track84Witness](../../../RhoFloor/Frontier/Track84Witness.lean) | 205 | 7 | 2 | 3 | 0 | 14 | 13 | 27 |
| **Total** | 5314 | 222 | 20 | 96 | 12 | 441 | 249 | 690 |

## Reproduction

Run from the repository's `rhofloor` directory on the Linux build host. The prebuilt Mathlib packages are already linked. The default target and the independent Track 84 target are separate. Only the latter imports the new umbrella. The per-file loop uses the search path reported by Lake.

```bash
set -euo pipefail
track84_run() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 "$@"
}
d=sketches/frontier_tracks/track84_alien13b_reversibility_2x_bijection_and_nonsharing
track84_run lake build RhoFloor.Frontier.Track84
track84_path="$(track84_run lake env printenv LEAN_PATH)"
for f in RhoFloor/Frontier/Track84*.lean "$d/Audit.lean"; do
  track84_run env LEAN_PATH="$track84_path" lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true "$f"
done
track84_run lake env lean -DwarningAsError=true --run "$d/Audit.lean"
track84_run lake env lean --run scripts/Axioms.lean RhoFloor/Frontier/Track84*.lean
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 python3 -W error -B "$d/verify_track84.py"
sha256sum sketches/blueprints/alien_hunter_13b/{ALIEN_HUNT_13B.md,REVERSIBILITY_PROOFS_13B.md,probe_alien13b.py}
git diff --check
git diff --cached --check
```

The separate repository default build stopped during the existing `RhoFloor.ConcreteCircuitPush7` module. A direct retry of that module with aggressive memory reclamation also stopped. Systemd reported `Result=oom-kill` and `MemoryPeak=8589934592` for both runs. The default build remains incomplete under the required 8 GiB cap. Neither run changes the successful result for the Track 84 target. To reproduce these two attempts, run each command separately using the wrapper above.

```bash
track84_run lake build
track84_run env MIMALLOC_PURGE_DELAY=0 MIMALLOC_PURGE_DECOMMITS=1 MIMALLOC_ARENA_RESERVE=32 lake build RhoFloor.ConcreteCircuitPush7
```

To regenerate the printed signatures, use the same wrapper and the proof roster from the umbrella.

```bash
types="$(mktemp --suffix=.lean)"
{
  printf '%s\n' 'import RhoFloor.Frontier.Track84' 'open RhoFloor.Track67 RhoFloor.Track84' \
    'set_option format.width 110' 'set_option pp.deepTerms true' 'set_option pp.proofs true'
  sed -n 's/.*(type_of% @\([^)]*\)).*/#check @RhoFloor.Track84.\1/p' RhoFloor/Frontier/Track84.lean
} > "$types"
track84_run lake env lean "$types"
```

The source verifier checks comments, strings and character literals separately from raw forbidden text. It inventories full declarations, checks Python lexical-scope reachability from module top-level, tests visibility, sub-block typed receivers and scope-aware Lean definition references, and compares the ordered proof leaves, import inventory and standalone kernel-reachability audit. Its SHA-256 seal binds the reviewed Lean sources and audit driver after those checks. The lexical checks have negative and positive fixtures. They supplement the kernel checks (which additionally prove kernel-level reachability of all 108/108 source definitions from the capstone) and are specific to the source conventions here. The Python verifier runs independently of Lean.

## Frozen inputs

```text
d8afb6855c92403a52121f46bdfd0ddf0480c676096c035a09a310dac0a889fe  sketches/blueprints/alien_hunter_13b/ALIEN_HUNT_13B.md
14c38c42d7ba19974f3ca852138647074a30d15fbf001796173c2d22848895ba  sketches/blueprints/alien_hunter_13b/REVERSIBILITY_PROOFS_13B.md
60c1871eea284b6ef92c1050f23af59727291416dbda740090c3342222b2e444  sketches/blueprints/alien_hunter_13b/probe_alien13b.py
```

## Standalone audit stdout

```text
RhoFloor.Frontier.Track84Cost 13 public 1 private 14 total
RhoFloor.Frontier.Track84Midpoint 13 public 14 private 27 total
RhoFloor.Frontier.Track84Garbage 10 public 9 private 19 total
RhoFloor.Frontier.Track84Scan 19 public 5 private 24 total
RhoFloor.Frontier.Track84Witness 14 public 13 private 27 total
RhoFloor.Frontier.Track84Cyclic 7 public 6 private 13 total
RhoFloor.Frontier.Track84Spacing 14 public 14 private 28 total
RhoFloor.Frontier.Track84Breaker 18 public 10 private 28 total
RhoFloor.Frontier.Track84Cliff 10 public 9 private 19 total
RhoFloor.Frontier.Track84Batch 5 public 1 private 6 total
RhoFloor.Frontier.Track84Parity 19 public 3 private 22 total
RhoFloor.Frontier.Track84Dispatch 13 public 1 private 14 total
RhoFloor.Frontier.Track84MDS 12 public 18 private 30 total
RhoFloor.Frontier.Track84Chi 22 public 6 private 28 total
RhoFloor.Frontier.Track84ChiRank 13 public 13 private 26 total
RhoFloor.Frontier.Track84Keccak 9 public 8 private 17 total
RhoFloor.Frontier.Track84Support 8 public 3 private 11 total
RhoFloor.Frontier.Track84Glue 7 public 1 private 8 total
RhoFloor.Frontier.Track84Core 6 public 8 private 14 total
RhoFloor.Frontier.Track84Synthesis 2 public 5 private 7 total
RhoFloor.Frontier.Track84Pieces 4 public 2 private 6 total
RhoFloor.Frontier.Track84Bias 6 public 1 private 7 total
RhoFloor.Frontier.Track84Ceilings 21 public 13 private 34 total
RhoFloor.Frontier.Track84DAG 10 public 3 private 13 total
RhoFloor.Frontier.Track84Slices 17 public 0 private 17 total
RhoFloor.Frontier.Track84SL2 8 public 1 private 9 total
RhoFloor.Frontier.Track84Prefixes 6 public 2 private 8 total
RhoFloor.Frontier.Track84Ranks 13 public 4 private 17 total
RhoFloor.Frontier.Track84Pairs 6 public 2 private 8 total
RhoFloor.Frontier.Track84Faces 11 public 1 private 12 total
RhoFloor.Frontier.Track84Truth 24 public 21 private 45 total
RhoFloor.Frontier.Track84Pivot 14 public 4 private 18 total
RhoFloor.Frontier.Track84Search 8 public 8 private 16 total
RhoFloor.Frontier.Track84Powers 20 public 4 private 24 total
RhoFloor.Frontier.Track84GoldInverse 4 public 10 private 14 total
RhoFloor.Frontier.Track84Gold 5 public 5 private 10 total
RhoFloor.Frontier.Track84Quartic 5 public 0 private 5 total
RhoFloor.Frontier.Track84Scale 5 public 13 private 18 total
RhoFloor.Frontier.Track84Balance 3 public 5 private 8 total
RhoFloor.Frontier.Track84Masks 4 public 1 private 5 total
RhoFloor.Frontier.Track84Budget 3 public 0 private 3 total
RhoFloor.Frontier.Track84CodeBias 9 public 1 private 10 total
RhoFloor.Frontier.Track84 1 public 0 private 1 total
PASS 43 modules 690 module entries (687 distinct kernel names) 441 public 249 private
PASS completeness 221 component source theorems + 1 capstone = 222, 107 generated helpers
PASS kernel reachability 108/108 source definitions reached from capstone
Closure 41327 constants, assumptions #[propext, Classical.choice, Quot.sound]
PASS isDefEq and proof constants 221/221
```

## Repository assumptions audit stdout

```text
RhoFloor.Frontier.Track84: 1 decls checked, bad=0
RhoFloor.Frontier.Track84Balance: 8 decls checked, bad=0
RhoFloor.Frontier.Track84Batch: 6 decls checked, bad=0
RhoFloor.Frontier.Track84Bias: 7 decls checked, bad=0
RhoFloor.Frontier.Track84Breaker: 28 decls checked, bad=0
RhoFloor.Frontier.Track84Budget: 3 decls checked, bad=0
RhoFloor.Frontier.Track84Ceilings: 34 decls checked, bad=0
RhoFloor.Frontier.Track84Chi: 28 decls checked, bad=0
RhoFloor.Frontier.Track84ChiRank: 26 decls checked, bad=0
RhoFloor.Frontier.Track84Cliff: 19 decls checked, bad=0
RhoFloor.Frontier.Track84CodeBias: 10 decls checked, bad=0
RhoFloor.Frontier.Track84Core: 14 decls checked, bad=0
RhoFloor.Frontier.Track84Cost: 14 decls checked, bad=0
RhoFloor.Frontier.Track84Cyclic: 13 decls checked, bad=0
RhoFloor.Frontier.Track84DAG: 13 decls checked, bad=0
RhoFloor.Frontier.Track84Dispatch: 14 decls checked, bad=0
RhoFloor.Frontier.Track84Faces: 12 decls checked, bad=0
RhoFloor.Frontier.Track84Garbage: 19 decls checked, bad=0
RhoFloor.Frontier.Track84Glue: 8 decls checked, bad=0
RhoFloor.Frontier.Track84Gold: 10 decls checked, bad=0
RhoFloor.Frontier.Track84GoldInverse: 14 decls checked, bad=0
RhoFloor.Frontier.Track84Keccak: 17 decls checked, bad=0
RhoFloor.Frontier.Track84MDS: 30 decls checked, bad=0
RhoFloor.Frontier.Track84Masks: 5 decls checked, bad=0
RhoFloor.Frontier.Track84Midpoint: 27 decls checked, bad=0
RhoFloor.Frontier.Track84Pairs: 8 decls checked, bad=0
RhoFloor.Frontier.Track84Parity: 22 decls checked, bad=0
RhoFloor.Frontier.Track84Pieces: 6 decls checked, bad=0
RhoFloor.Frontier.Track84Pivot: 18 decls checked, bad=0
RhoFloor.Frontier.Track84Powers: 24 decls checked, bad=0
RhoFloor.Frontier.Track84Prefixes: 8 decls checked, bad=0
RhoFloor.Frontier.Track84Quartic: 5 decls checked, bad=0
RhoFloor.Frontier.Track84Ranks: 17 decls checked, bad=0
RhoFloor.Frontier.Track84SL2: 9 decls checked, bad=0
RhoFloor.Frontier.Track84Scale: 18 decls checked, bad=0
RhoFloor.Frontier.Track84Scan: 24 decls checked, bad=0
RhoFloor.Frontier.Track84Search: 16 decls checked, bad=0
RhoFloor.Frontier.Track84Slices: 17 decls checked, bad=0
RhoFloor.Frontier.Track84Spacing: 28 decls checked, bad=0
RhoFloor.Frontier.Track84Support: 11 decls checked, bad=0
RhoFloor.Frontier.Track84Synthesis: 7 decls checked, bad=0
RhoFloor.Frontier.Track84Truth: 45 decls checked, bad=0
RhoFloor.Frontier.Track84Witness: 27 decls checked, bad=0
TOTAL: 43 modules, 690 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

## Independent verifier stdout

```text
source 43 modules, 350 declarations, 221 conjuncts, 3 frozen hashes
Python 58 functions, zero unused. Source seal and audit roster match.
cyclic m=2..8 all inputs, identity cubes and quartic obstruction
bijections m=3..8, all 77 mark choices, inverse and saved-bit sweeps
parity exhaustive s=3..5, both identity matrices s=3..8, copies 1,2,3,7
SL2 all 6 invertible matrices, 24 translates and 4096 affine matrix families
GF16 inversion 16 inputs and 256 pairs, Gold polar and inverse ranks n=3,5,7
odd chi and scan inverse n=3,5,7,9,11, all 1024 inverse chi5 pairs
clean four-control X all 32 inputs, both scratch bits restored and midpoint parity
universal truth tables all specifications n=2..5, independent rank and recovery
exterior counterexample 3 nonzero symbols, 1023 first masks each, both obstructions
PASS 131 negative controls by category, 3 positive source fixtures
PASS Track 84 finite verification
```
