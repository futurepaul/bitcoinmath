# Track 77 · Verification record

[Capstone](../../../RhoFloor/Frontier/Track77.lean) · [Brief](BRIEF.md) · [Proof guide](PROOF_DRAFT.md) · [Verifier](verify_track77.py)

Base `0accfe4701125b4e31e6a678fb1804cc926e44be` on `explore/alien-hunter-10c-oct2026-counterexample-ceiling`. Lean 4.36.0. All 17 modules compiled with warnings treated as errors. The 2,096 lines include 123 public component theorems, one public capstone and five private helper theorems. The declaration totals below include definitions, generated declarations and proof auxiliaries.

## Module inventory

| Source | LOC | Public | Private | Total |
|---|---:|---:|---:|---:|
| [Track77.lean](../../../RhoFloor/Frontier/Track77.lean) | 273 | 1 | 0 | 1 |
| [Track77Chains.lean](../../../RhoFloor/Frontier/Track77Chains.lean) | 172 | 41 | 8 | 49 |
| [Track77Cone.lean](../../../RhoFloor/Frontier/Track77Cone.lean) | 58 | 24 | 3 | 27 |
| [Track77Cuts.lean](../../../RhoFloor/Frontier/Track77Cuts.lean) | 144 | 20 | 5 | 25 |
| [Track77Fabric.lean](../../../RhoFloor/Frontier/Track77Fabric.lean) | 148 | 49 | 3 | 52 |
| [Track77Growth.lean](../../../RhoFloor/Frontier/Track77Growth.lean) | 112 | 9 | 1 | 10 |
| [Track77Hilbert.lean](../../../RhoFloor/Frontier/Track77Hilbert.lean) | 136 | 25 | 0 | 25 |
| [Track77LogBounds.lean](../../../RhoFloor/Frontier/Track77LogBounds.lean) | 52 | 6 | 5 | 11 |
| [Track77Parity.lean](../../../RhoFloor/Frontier/Track77Parity.lean) | 110 | 16 | 2 | 18 |
| [Track77Product.lean](../../../RhoFloor/Frontier/Track77Product.lean) | 109 | 36 | 2 | 38 |
| [Track77Reach.lean](../../../RhoFloor/Frontier/Track77Reach.lean) | 145 | 20 | 2 | 22 |
| [Track77Superposition.lean](../../../RhoFloor/Frontier/Track77Superposition.lean) | 96 | 54 | 2 | 56 |
| [Track77Swap.lean](../../../RhoFloor/Frontier/Track77Swap.lean) | 111 | 55 | 11 | 66 |
| [Track77Switches.lean](../../../RhoFloor/Frontier/Track77Switches.lean) | 99 | 27 | 6 | 33 |
| [Track77Tensor.lean](../../../RhoFloor/Frontier/Track77Tensor.lean) | 122 | 36 | 11 | 47 |
| [Track77Walsh.lean](../../../RhoFloor/Frontier/Track77Walsh.lean) | 90 | 18 | 4 | 22 |
| [Track77Wire.lean](../../../RhoFloor/Frontier/Track77Wire.lean) | 119 | 21 | 3 | 24 |
| **Total** | **2096** | **458** | **68** | **526** |

## Build and strict checks

The final build reported `Build completed successfully (4401 jobs).` The strict loop produced no Lean diagnostics. Each success line was recorded only after the corresponding process exited with code zero.

```text
PASS RhoFloor/Frontier/Track77.lean
PASS RhoFloor/Frontier/Track77Chains.lean
PASS RhoFloor/Frontier/Track77Cone.lean
PASS RhoFloor/Frontier/Track77Cuts.lean
PASS RhoFloor/Frontier/Track77Fabric.lean
PASS RhoFloor/Frontier/Track77Growth.lean
PASS RhoFloor/Frontier/Track77Hilbert.lean
PASS RhoFloor/Frontier/Track77LogBounds.lean
PASS RhoFloor/Frontier/Track77Parity.lean
PASS RhoFloor/Frontier/Track77Product.lean
PASS RhoFloor/Frontier/Track77Reach.lean
PASS RhoFloor/Frontier/Track77Superposition.lean
PASS RhoFloor/Frontier/Track77Swap.lean
PASS RhoFloor/Frontier/Track77Switches.lean
PASS RhoFloor/Frontier/Track77Tensor.lean
PASS RhoFloor/Frontier/Track77Walsh.lean
PASS RhoFloor/Frontier/Track77Wire.lean
```

## Kernel dependencies and capstone

The standalone Lean driver uses `import all` for each module and verifies the module list against the environment. It checks the complete declaration arrays, retrieves each constant, rejects new primitive assumptions and checks `Lean.collectAxioms` for every declaration. It counts private names with `Lean.isPrivateName`. The per-module log is transcribed in the inventory. The concluding output was

```text
PASS 17 modules 526 declarations 458 public 68 private
Dependencies [propext, Classical.choice, Quot.sound]
PASS isDefEq and proof constants 123/123
```

The verifier derives the theorem list from component sources. It checks the statement and proof lists for coverage, order and duplicates. Separately the Lean driver opens the compiled theorem body, walks the conjunction at the expected depth and compares each type with its component via `Lean.Meta.isDefEq`. It also checks that the corresponding proof is the named constant. Preserving the final conjunct intact avoids splitting conjunctions within a theorem.

## Exact finite verification

The independent verifier uses the Python standard library. Its field calculation solves the point and line polynomial compatibility equations directly. The small-field orders are 2, 3, 4, 5, 7, 8 and 9. Retained counts follow the factorizations $(3,3),(3,5),(3,7),(5,5),(7,7),(9,9),(3,27)$. The five log checks use integer powers. Shear products are checked symbolically and by integer samples. The route tests check forward paths and the dual price on every edge. The Walsh checks exhaust all assignments and masks at widths 1 through 6.

```text
6826 spines, 32 cuts, 27 flat products
small-field maxima [1, 8, 9, 27, 64, 82, 166]
retained [166, 738, 1994, 3449, 26434, 121417, 111574], 4 prime counts, 5 power certificates
4 symbolic shear pairs, 2500 integer samples, HWZ [(144, 5), (432, 25), (3888, 625), (314928, 390625)]
8 transports, 8 BFS graphs, 2728 switched pairs, 5460 Walsh values, 12 cones
PASS 14 mutations rejected, 25 defs, 0 unused
PASS 17 modules, 123 components, 3 unchanged blueprints
```

Negative controls must raise the expected assertion. They perturb chain cost and parent order, seed density and the final physical-edge denominator, a retained count, a log threshold, swap length, two wire hypotheses, a cyclic landing map, BFS separation, parity prices, XOR outputs and transcript capacity. The AST check compares every top-level Python function against call sites. The raw source scan includes comments and checks the line limit, all ten forbidden substrings and local URL exclusions.

## Stage 1 provenance

The byte digests match the supplied Stage 1 values. No existing Lean source, index or blueprint is part of the change. Track 71 is imported without edits.

```text
85b7a78eb5842de0f73b5c0d424c85203c7ad7052142918b418328033bf2516d  sketches/blueprints/alien_hunter_10c/ALIEN_HUNT_10C.md
86c77ed9fbc4244c9ca3bb1e04856e78bf3e023e6a442070aa4a0e37cd70e56e  sketches/blueprints/alien_hunter_10c/OCT2026_FORENSICS_10C.md
c5d1046a2355d660c2affaa8f81518ae4a44d0198790bf3fb96db739734ee073  sketches/blueprints/alien_hunter_10c/probe_alien10c.py
```

## Reproduction

Run from the `rhofloor` directory. The audit file is generated under the ignored build directory.

```bash
set -euo pipefail
track77_run() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0 env LEAN_NUM_THREADS=1 "$@"
}
dir=sketches/frontier_tracks/track77_alien10c10b_oct2026_ceilings_and_productlili
track77_run lake build RhoFloor.Frontier.Track77
for file in RhoFloor/Frontier/Track77*.lean; do
  track77_run lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false "$file"
  echo "PASS $file"
done
taskset -c 0 python3 -W error -B "$dir/verify_track77.py"
audit=$(mktemp --suffix=.lean .lake/Track77Audit.XXXXXXXX)
trap 'rm -f -- "$audit"' EXIT
taskset -c 0 python3 -W error -B "$dir/verify_track77.py" --emit-audit > "$audit"
track77_run lake env lean -DwarningAsError=true "$audit"
sha256sum sketches/blueprints/alien_hunter_10c/*
git diff --check
git diff --cached --check
```
