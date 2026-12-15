# Track 78 Lean status

Lean 4.36.0 · branch `explore/alien-hunter-6c-alpoge-claude-raid` · base `df46eb531f6b994977ebde308d0294db09def526`

**Passed.** The main theorem is `RhoFloor.Frontier.Track78.p521_class_gt_254` with one argument of type `ExtendedRiemannHypothesis.Statement`. The class number is Mathlib’s `NumberField.classNumber`. The statement of ERH is a proposition, and remains an explicit input.

## Inventory

Public and private counts use `Lean.isPrivateName`. The theorem column counts compiled theorem constants, including compiler-generated proofs. Source declarations comprise 111 public theorems including the capstone and 34 private theorems or lemmas. The implementation has 2,890 lines plus the standalone 212-line audit.

| Module | Lines | Public | Private | Compiled theorems |
| --- | ---: | ---: | ---: | ---: |
| [Track78ERH](../../../RhoFloor/Frontier/Track78ERH.lean) | 222 | 18 | 7 | 16 |
| [Track78Field](../../../RhoFloor/Frontier/Track78Field.lean) | 140 | 27 | 8 | 25 |
| [Track78P521](../../../RhoFloor/Frontier/Track78P521.lean) | 66 | 6 | 2 | 7 |
| [Track78Lattice](../../../RhoFloor/Frontier/Track78Lattice.lean) | 194 | 14 | 19 | 28 |
| [Track78IdealClass](../../../RhoFloor/Frontier/Track78IdealClass.lean) | 132 | 19 | 8 | 20 |
| [Track78Estimate](../../../RhoFloor/Frontier/Track78Estimate.lean) | 159 | 8 | 26 | 33 |
| [Track78Mellin](../../../RhoFloor/Frontier/Track78Mellin.lean) | 119 | 9 | 11 | 17 |
| [Track78Zeta](../../../RhoFloor/Frontier/Track78Zeta.lean) | 107 | 19 | 3 | 20 |
| [Track78Harnack](../../../RhoFloor/Frontier/Track78Harnack.lean) | 91 | 8 | 0 | 7 |
| [Track78Bound](../../../RhoFloor/Frontier/Track78Bound.lean) | 129 | 4 | 9 | 13 |
| [Track78Euler](../../../RhoFloor/Frontier/Track78Euler.lean) | 145 | 15 | 2 | 12 |
| [Track78Positive](../../../RhoFloor/Frontier/Track78Positive.lean) | 155 | 21 | 2 | 17 |
| [Track78Caratheodory](../../../RhoFloor/Frontier/Track78Caratheodory.lean) | 88 | 5 | 7 | 11 |
| [Track78Taylor](../../../RhoFloor/Frontier/Track78Taylor.lean) | 95 | 6 | 2 | 7 |
| [Track78Cutoff](../../../RhoFloor/Frontier/Track78Cutoff.lean) | 132 | 3 | 4 | 7 |
| [Track78Littlewood](../../../RhoFloor/Frontier/Track78Littlewood.lean) | 154 | 10 | 14 | 23 |
| [Track78Rank](../../../RhoFloor/Frontier/Track78Rank.lean) | 197 | 3 | 17 | 18 |
| [Track78Crossing](../../../RhoFloor/Frontier/Track78Crossing.lean) | 92 | 29 | 3 | 19 |
| [Track78Complexity](../../../RhoFloor/Frontier/Track78Complexity.lean) | 107 | 11 | 5 | 14 |
| [Track78Calibration](../../../RhoFloor/Frontier/Track78Calibration.lean) | 132 | 19 | 6 | 18 |
| [Track78](../../../RhoFloor/Frontier/Track78.lean) | 234 | 1 | 0 | 1 |
| Total | 2890 | 255 | 155 | 333 |

## Reproduction

Run from the worktree’s `rhofloor` directory. The commands use one pinned core and an 8 GiB memory limit with no swap for Lean. Systemd’s transient scope IDs are omitted from the results.

```bash
set -e
dir=sketches/frontier_tracks/track78_alien6c_erh_p521_bridge_and_alpoge_autopsy
run_track78_lake() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 \
    taskset -c 1 env LEAN_NUM_THREADS=1 lake "$@"
}
run_track78_lake build RhoFloor.Frontier.Track78
run_track78_lake env lean -DwarningAsError=true --run "$dir/Audit.lean"
for f in RhoFloor/Frontier/Track78*.lean; do
  run_track78_lake env lean -DwarningAsError=true "$f"
  printf 'PASS %s\n' "$f"
done
taskset -c 1 python3 -W error -B "$dir/verify_track78.py"
sha256sum sketches/blueprints/alien_hunter_6c/*
```

### Build and warnings

Each standalone Lean check emitted no diagnostics. The loop printed a pass line after each successful exit.

```
Build completed successfully (19026 jobs).
PASS RhoFloor/Frontier/Track78.lean
PASS RhoFloor/Frontier/Track78Bound.lean
PASS RhoFloor/Frontier/Track78Calibration.lean
PASS RhoFloor/Frontier/Track78Caratheodory.lean
PASS RhoFloor/Frontier/Track78Complexity.lean
PASS RhoFloor/Frontier/Track78Crossing.lean
PASS RhoFloor/Frontier/Track78Cutoff.lean
PASS RhoFloor/Frontier/Track78ERH.lean
PASS RhoFloor/Frontier/Track78Estimate.lean
PASS RhoFloor/Frontier/Track78Euler.lean
PASS RhoFloor/Frontier/Track78Field.lean
PASS RhoFloor/Frontier/Track78Harnack.lean
PASS RhoFloor/Frontier/Track78IdealClass.lean
PASS RhoFloor/Frontier/Track78Lattice.lean
PASS RhoFloor/Frontier/Track78Littlewood.lean
PASS RhoFloor/Frontier/Track78Mellin.lean
PASS RhoFloor/Frontier/Track78P521.lean
PASS RhoFloor/Frontier/Track78Positive.lean
PASS RhoFloor/Frontier/Track78Rank.lean
PASS RhoFloor/Frontier/Track78Taylor.lean
PASS RhoFloor/Frontier/Track78Zeta.lean
```

### Assumptions and capstone

[Audit.lean](Audit.lean) explicitly imports all 21 modules at the private level with trust level zero. The roots are all constants in each module’s own data. The traversal follows types and values including opaque bodies together with inductive dependencies. It fails on an unresolved name or an axiom outside the three allowed ones. Sharing the visited set across roots checks the union of their dependency closures.

The separate metaprogram traverses the capstone proof and statement together, splitting at `And.intro`. It checks each leaf against a fixed list of distinct theorem names, then calls `Lean.Meta.isDefEq` on the corresponding conjunct and the component’s universe-instantiated type.

```
module public private theorems
RhoFloor.Frontier.Track78ERH 18 7 16
RhoFloor.Frontier.Track78Field 27 8 25
RhoFloor.Frontier.Track78P521 6 2 7
RhoFloor.Frontier.Track78Lattice 14 19 28
RhoFloor.Frontier.Track78IdealClass 19 8 20
RhoFloor.Frontier.Track78Estimate 8 26 33
RhoFloor.Frontier.Track78Mellin 9 11 17
RhoFloor.Frontier.Track78Zeta 19 3 20
RhoFloor.Frontier.Track78Harnack 8 0 7
RhoFloor.Frontier.Track78Bound 4 9 13
RhoFloor.Frontier.Track78Euler 15 2 12
RhoFloor.Frontier.Track78Positive 21 2 17
RhoFloor.Frontier.Track78Caratheodory 5 7 11
RhoFloor.Frontier.Track78Taylor 6 2 7
RhoFloor.Frontier.Track78Cutoff 3 4 7
RhoFloor.Frontier.Track78Littlewood 10 14 23
RhoFloor.Frontier.Track78Rank 3 17 18
RhoFloor.Frontier.Track78Crossing 29 3 19
RhoFloor.Frontier.Track78Complexity 11 5 14
RhoFloor.Frontier.Track78Calibration 19 6 18
RhoFloor.Frontier.Track78 1 0 1
modules 21, declarations 410, public 255, private 155, theorems 333
closure 77615, assumptions [Quot.sound, Classical.choice, propext], violations 0
isDefEq 110/110, all proof constants matched
```

### Independent verifier

[verify_track78.py](verify_track78.py) uses only the Python standard library. It checks the source excerpts and all Stage 1 digests, integer Bareiss determinants, rational and binary elimination, Boolean Möbius transforms, extension-field arithmetic and the scalar calculations. Its AST traversal checks that each top-level function is reachable from a module-level call.

The P-521 computation checks the factor product and multiplicities. The previous Lean conductor certificate supplies the primality and squarefreeness evidence. The printed L floor is the rounded scalar exp(−H₂₇ − tail) in the classical residue normalization. The verifier neither computes the actual class number nor evaluates a character L-series. The rigorous inequalities are in Lean. The tower comparison takes logarithms before evaluation.

```
Stage 1 hashes 3/3, AST unused functions 0
Lean modules 21, verbatim theorem excerpts 51
odd determinants and rational rank witnesses 48/48
crossing 4368 truth rows, 3 ANF degrees and MC counts, 18 ranks
D bits 523, H+tail 3.939112855, conditional L floor 0.019465476
42 subfield folds, tower log comparison, 3969 scale checks and quadratic envelope
PASS 14/14 mutations rejected
```

The fourteen negative controls alter function reachability, determinant parity, entry precision, gate count, one truth-table value, the P-521 group order, the Taylor cutoff, the target exponent, subfield membership, the tower index, the specialized tower argument (at fixed index 5), the tower height threshold (at fixed index 5), the gap budget and the proposed denominator. Each must raise its own expected failure.

### Stage 1 provenance and hygiene

```
57c59768f567cd4e747c650ec8bcc87733e256da9cbc826f20bc227627b401b5  sketches/blueprints/alien_hunter_6c/ALIEN_HUNT_6C.md
fc80455cde643cd347efc961c6de359d987fd8f0bdf4f4dda14edc874e11e8b1  sketches/blueprints/alien_hunter_6c/ALPOGE_PROOFS_6C.md
5c7679e177ac04ad295816e837bfa37d2048a2643f050f43a5eea36384c2a0f1  sketches/blueprints/alien_hunter_6c/probe_alien6c.py
```

The ERH bridge differs from the supplied reference only in its module and public-import wrapper and removal of the final diagnostic commands. The tower definition matches the supplied ABC statement. No Stage 1 file, earlier track, project index or prior rigidity module changed. The raw forbidden-substring scan covers the implementation and standalone audit, including comments. All Track 78 files pass the local-file URL scan and Git whitespace check.
