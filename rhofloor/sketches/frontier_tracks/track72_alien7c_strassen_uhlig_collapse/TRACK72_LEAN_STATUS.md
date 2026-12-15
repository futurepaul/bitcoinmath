# Track 72 verification record

The entry point is [Track72.lean](../../../RhoFloor/Frontier/Track72.lean), theorem `RhoFloor.Track72.track72_master_capstone`. The work starts at `89cee9bb2dc7c394803b3a81ae5c8fbee808200e` on `explore/alien-hunter-7c-nonplanar-strassen-spectrum`. The Stage 1 files and Track 67 sources are unchanged. The circuit proofs use `Track67Cleanup` and `Track67Degree` directly. The existing cleanup import chain includes Track 67's field modules. Track 72 constructs no field extension tower and imports no legacy secp256k1 certificate.

## Results

Lean 4.36.0 built all 23 modules. Separate passes with warnings as errors finished without diagnostics. The 3,123 Lean lines include 203 component theorem statements and the capstone. The largest module has 269 lines. The source scan covers comments and rejects all ten prohibited strings.

The standalone driver imports the compiled modules, enumerates each module's complete declaration array, retrieves each constant and calls `Lean.collectAxioms`. It permits only subsets of `[propext, Classical.choice, Quot.sound]`. It counts private generated declarations as well as public ones. The verifier compares component source names with the capstone statement and proof, rejecting duplicates or omissions. The driver traverses the right-associated outer conjunction, retains the final component intact, instantiates fresh universe levels for each component theorem, and checks its full type by `Lean.Meta.isDefEq`.

```text
PASS 23 modules, 566 declarations, 402 public, 164 private
PASS isDefEq 203/203
```

The [brief](BRIEF.md) distinguishes the proved universal upper bounds from the qualified clean lower bound. It also records the difference between the Stage 1 Boolean estimates and the proven witnesses at 27 and 40 bits. The [proof draft](PROOF_DRAFT.md) gives the corrected counting argument and the leaf-tag optimization.

## Reproduction

Run these commands from the `rhofloor` directory. Every Lean and Lake invocation uses one pinned thread, an 8 GiB memory limit and no swap.

```bash
set -euo pipefail
track72_run() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0 env LEAN_NUM_THREADS=1 "$@"
}
track72_run lake build RhoFloor.Frontier.Track72
for file in RhoFloor/Frontier/Track72*.lean; do
  track72_run lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false "$file"
done
cd sketches/frontier_tracks/track72_alien7c_strassen_uhlig_collapse
taskset -c 0 python3 -W error -B verify_track72.py
audit=$(mktemp --suffix=.lean)
taskset -c 0 python3 -W error -B verify_track72.py --emit-audit > "$audit"
cd ../../..
track72_run lake env lean -DwarningAsError=true "$audit"
rm -- "$audit"
```

The standard-library verifier uses exact binary gates, reversible uncomputation and rational elimination. The finite tests supplement the universal Lean proofs. It checks original blueprint hashes, the module inventory, top-level function use and a set of deliberately faulty circuits, estimates and tensors.

```text
lookup 4126 batches, cleanup 20 permutations, 5 mutations rejected
Uhlig 16384 pairs, growth 27..300, 4 numerical witnesses, 4 mutations rejected
tensors 248 cuts, 40 marginals, Koszul ranks 8/9, 5 mutations rejected
PASS 24 defs, 0 unused, 23 modules, 203 capstone components, 3 unchanged blueprints
```

## Inventory

| Lean source | Lines | Declarations |
|---|---:|---:|
| [Track72.lean](../../../RhoFloor/Frontier/Track72.lean) | 269 | 1 |
| [Track72Batcher.lean](../../../RhoFloor/Frontier/Track72Batcher.lean) | 132 | 65 |
| [Track72Bounds.lean](../../../RhoFloor/Frontier/Track72Bounds.lean) | 120 | 25 |
| [Track72Collapse.lean](../../../RhoFloor/Frontier/Track72Collapse.lean) | 142 | 26 |
| [Track72Copies.lean](../../../RhoFloor/Frontier/Track72Copies.lean) | 117 | 22 |
| [Track72Counting.lean](../../../RhoFloor/Frontier/Track72Counting.lean) | 130 | 24 |
| [Track72Degree.lean](../../../RhoFloor/Frontier/Track72Degree.lean) | 161 | 25 |
| [Track72Entropy.lean](../../../RhoFloor/Frontier/Track72Entropy.lean) | 110 | 17 |
| [Track72Flattening.lean](../../../RhoFloor/Frontier/Track72Flattening.lean) | 164 | 23 |
| [Track72Gates.lean](../../../RhoFloor/Frontier/Track72Gates.lean) | 161 | 39 |
| [Track72Koszul.lean](../../../RhoFloor/Frontier/Track72Koszul.lean) | 126 | 32 |
| [Track72Limits.lean](../../../RhoFloor/Frontier/Track72Limits.lean) | 85 | 11 |
| [Track72Lookup.lean](../../../RhoFloor/Frontier/Track72Lookup.lean) | 172 | 40 |
| [Track72Marginals.lean](../../../RhoFloor/Frontier/Track72Marginals.lean) | 110 | 25 |
| [Track72Narrow.lean](../../../RhoFloor/Frontier/Track72Narrow.lean) | 174 | 27 |
| [Track72Network.lean](../../../RhoFloor/Frontier/Track72Network.lean) | 114 | 19 |
| [Track72Normalize.lean](../../../RhoFloor/Frontier/Track72Normalize.lean) | 167 | 21 |
| [Track72Parallel.lean](../../../RhoFloor/Frontier/Track72Parallel.lean) | 140 | 17 |
| [Track72Route.lean](../../../RhoFloor/Frontier/Track72Route.lean) | 117 | 33 |
| [Track72Separation.lean](../../../RhoFloor/Frontier/Track72Separation.lean) | 124 | 15 |
| [Track72Spectrum.lean](../../../RhoFloor/Frontier/Track72Spectrum.lean) | 74 | 5 |
| [Track72Three.lean](../../../RhoFloor/Frontier/Track72Three.lean) | 131 | 43 |
| [Track72Witness.lean](../../../RhoFloor/Frontier/Track72Witness.lean) | 83 | 11 |
| **Total** | **3,123** | **566** |
