# Track 68 · Verification status

The baseline is `2ad59e1bec57121404aad7d1500c4baad73d9718` on
`track68/alien12-kw-resolvent-and-cp-minrank`. The project uses Lean 4.36.0.
The umbrella theorem is `RhoFloor.Track68.track68_master_capstone`.

## Results

* The umbrella build succeeded with no warnings. All 22 source modules also passed individually with warnings as errors.
* The repository audit used private bodies and checked every kernel declaration from the 22 modules.
* The coupled sandwich holds for every odd order and every coordinate action preserving the function.
* The proposed uniform bound on decoupled rank failed. The capstone includes a proof of its negation at the regular action of $C_{101}$. The [proof draft](PROOF_DRAFT.md) explains the counting argument and the affine-hull error.
* The independent Python checks passed. The $C_5$ construction is finite experimental evidence. The $C_{101}$ result is a Lean existence proof.

## Module census

LOC counts physical lines including comments and blank lines. The theorem count uses source
`theorem` commands, including declarations with attributes. The kernel column additionally
includes definitions and automatically generated declarations.

| Module | LOC | Theorems | Kernel |
| --- | ---: | ---: | ---: |
| [Track68](../../../RhoFloor/Frontier/Track68.lean) | 82 | 3 | 6 |
| [Track68Affine](../../../RhoFloor/Frontier/Track68Affine.lean) | 131 | 7 | 23 |
| [Track68Anomaly](../../../RhoFloor/Frontier/Track68Anomaly.lean) | 130 | 10 | 14 |
| [Track68Cocycle](../../../RhoFloor/Frontier/Track68Cocycle.lean) | 54 | 4 | 8 |
| [Track68Compression](../../../RhoFloor/Frontier/Track68Compression.lean) | 91 | 4 | 19 |
| [Track68Core](../../../RhoFloor/Frontier/Track68Core.lean) | 165 | 12 | 75 |
| [Track68Counterexample](../../../RhoFloor/Frontier/Track68Counterexample.lean) | 127 | 7 | 13 |
| [Track68Diagonal](../../../RhoFloor/Frontier/Track68Diagonal.lean) | 155 | 10 | 18 |
| [Track68Dual](../../../RhoFloor/Frontier/Track68Dual.lean) | 109 | 8 | 25 |
| [Track68Flow](../../../RhoFloor/Frontier/Track68Flow.lean) | 143 | 14 | 32 |
| [Track68Formula](../../../RhoFloor/Frontier/Track68Formula.lean) | 150 | 6 | 19 |
| [Track68Fourier](../../../RhoFloor/Frontier/Track68Fourier.lean) | 141 | 10 | 26 |
| [Track68Orbit](../../../RhoFloor/Frontier/Track68Orbit.lean) | 245 | 21 | 45 |
| [Track68Projectors](../../../RhoFloor/Frontier/Track68Projectors.lean) | 47 | 4 | 10 |
| [Track68Rank](../../../RhoFloor/Frontier/Track68Rank.lean) | 132 | 7 | 31 |
| [Track68Residual](../../../RhoFloor/Frontier/Track68Residual.lean) | 122 | 7 | 28 |
| [Track68Resolvent](../../../RhoFloor/Frontier/Track68Resolvent.lean) | 76 | 8 | 10 |
| [Track68Rotations](../../../RhoFloor/Frontier/Track68Rotations.lean) | 159 | 6 | 20 |
| [Track68Span](../../../RhoFloor/Frontier/Track68Span.lean) | 79 | 2 | 4 |
| [Track68Taxonomy](../../../RhoFloor/Frontier/Track68Taxonomy.lean) | 59 | 4 | 8 |
| [Track68Total](../../../RhoFloor/Frontier/Track68Total.lean) | 131 | 7 | 26 |
| [Track68Wall](../../../RhoFloor/Frontier/Track68Wall.lean) | 178 | 12 | 57 |
| **Total** | 2706 | 173 | 517 |

## Reproduction

Run the following in Bash from the `rhofloor` directory of the worktree. The scope applies
the memory and affinity limits to the build, each check, and the audit.

```bash
set -e
track68_run() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 5 env LEAN_NUM_THREADS=1 "$@"
}
track68_run lake build RhoFloor.Frontier.Track68
modules=()
for source in RhoFloor/Frontier/Track68*.lean; do
  track68_run lake env lean -DwarningAsError=true -DautoImplicit=false "$source"
  module=$(printf '%s' "$source" | sed 's/\.lean$//;s|/|.|g')
  modules+=("$module")
done
track68_run lake env lean --run scripts/Axioms.lean "${modules[@]}"
audit=$(mktemp --suffix=.lean)
printf '%s\n' 'import RhoFloor.Frontier.Track68' \
  '#print axioms RhoFloor.Track68.track68_master_capstone' \
  '#print axioms RhoFloor.Track68.regular_counterexample' > "$audit"
track68_run lake env lean -DwarningAsError=true "$audit"
rm "$audit"
```

The audit and direct checks returned the following lines.

```text
TOTAL: 22 modules, 517 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
'RhoFloor.Track68.track68_master_capstone' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track68.regular_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The raw case-insensitive source scan covers comments, identifiers and strings.
All six Stage 1 files match the baseline SHA-256 digests.

## Independent verifier

Run from the directory containing [verify_track68.py](verify_track68.py).

```bash
taskset -c 5 python3 -W error -B verify_track68.py
```

Verbatim stdout follows.

```text
Circuit  affine, rank 1, parameter anomalies 0/4
Circuit  ghost, rank 2, parameter anomalies 0/13
Circuit  tree, rank 3, parameter anomalies 0/24
Circuit  rejoin, rank 3, parameter anomalies 8/24
Cyclic  32 unique fixed points, 1024 nonsingular pairs
IP6  4096 pairs, affine size 1, witness rank 4
S5  AND5, 30 obstructed ordered pairs
S5  MAJ5, 140 obstructed ordered pairs
C101  12550996041863657440561417875 free bits > 173257073732976025 code bits
C5  all 256 functions, maximum nontrivial rank of witnesses 1
Wall  n=1..3, 276 functions, 49680 pairs of determinants
PASS  CPU 5, 26 reachable top-level functions, 0 unused
```

The verifier uses only Python's standard library. It evaluates circuits independently of
Lean, checks dual determinants against cofactor expansions, and compares accepted inputs
with literal-row span membership. The five-cycle check solves a binary linear system for
each second input, averages the resulting columns, checks covariance, and eliminates over
$\mathbb F_{16}$ to measure the character blocks. For 101 bits it checks the order of two
and the numerical inequality. It never enumerates truth tables of that size.
The AST walk starts at `main` and follows references to top-level functions.

## Negative controls

Each invocation appended `--mutate NAME` to the verifier command above. Each exited with
status 1 at the indicated assertion.

| NAME | Change | Last line of stderr |
| --- | --- | --- |
| `wall` | Remove the output coefficient from the diagonal chain | `AssertionError: wall determinant` |
| `diagonal` | Invert the measured input slope | `AssertionError: dual diagonal` |
| `cycle` | Drop the last cyclic output wire | `AssertionError: cyclic contraction` |
| `fourier` | Change the nontrivial multiplicity from four to three | `AssertionError: Fourier reconstruction` |
