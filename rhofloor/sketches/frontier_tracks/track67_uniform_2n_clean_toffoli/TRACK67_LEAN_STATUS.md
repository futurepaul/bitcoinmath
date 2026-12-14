# Track 67 · Lean verification record

Local branch `track67/uniform-2n-clean-toffoli`, base `5241afb`. Lean 4.36.0,
commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The proofs come from
`cave-math/geometry/reverse/` at `00150da`. See the [brief](BRIEF.md) for
scope and the [proof guide](PROOF_DRAFT.md) for the three-point variant
and exact construction.

## Inventory

The warning-free Lake build completed successfully with 4,319 jobs
including dependencies. All 20 modules passed individual strict
elaboration. Source theorem counts include private theorems and those
with attributes. The kernel audit counts generated declarations too.
The largest source file has 210 lines.

| Module | Lines | Theorems | Audited declarations |
|---|---:|---:|---:|
| [Track67](../../../RhoFloor/Frontier/Track67.lean) | 121 | 9 | 24 |
| [Track67Circuit](../../../RhoFloor/Frontier/Track67Circuit.lean) | 192 | 18 | 120 |
| [Track67Cleanup](../../../RhoFloor/Frontier/Track67Cleanup.lean) | 187 | 14 | 26 |
| [Track67Compression](../../../RhoFloor/Frontier/Track67Compression.lean) | 74 | 6 | 10 |
| [Track67Decoder](../../../RhoFloor/Frontier/Track67Decoder.lean) | 132 | 8 | 22 |
| [Track67Degree](../../../RhoFloor/Frontier/Track67Degree.lean) | 130 | 9 | 17 |
| [Track67Encoding](../../../RhoFloor/Frontier/Track67Encoding.lean) | 188 | 15 | 61 |
| [Track67Exterior](../../../RhoFloor/Frontier/Track67Exterior.lean) | 156 | 8 | 29 |
| [Track67Flags](../../../RhoFloor/Frontier/Track67Flags.lean) | 115 | 9 | 23 |
| [Track67Leading](../../../RhoFloor/Frontier/Track67Leading.lean) | 121 | 5 | 10 |
| [Track67Mixed](../../../RhoFloor/Frontier/Track67Mixed.lean) | 152 | 10 | 16 |
| [Track67Moore](../../../RhoFloor/Frontier/Track67Moore.lean) | 123 | 4 | 14 |
| [Track67Parameters](../../../RhoFloor/Frontier/Track67Parameters.lean) | 187 | 7 | 133 |
| [Track67Prescription](../../../RhoFloor/Frontier/Track67Prescription.lean) | 191 | 10 | 56 |
| [Track67Program](../../../RhoFloor/Frontier/Track67Program.lean) | 205 | 26 | 55 |
| [Track67Simulation](../../../RhoFloor/Frontier/Track67Simulation.lean) | 170 | 12 | 18 |
| [Track67Swaps](../../../RhoFloor/Frontier/Track67Swaps.lean) | 102 | 8 | 26 |
| [Track67Tags](../../../RhoFloor/Frontier/Track67Tags.lean) | 210 | 7 | 67 |
| [Track67Tower](../../../RhoFloor/Frontier/Track67Tower.lean) | 139 | 4 | 50 |
| [Track67Wiring](../../../RhoFloor/Frontier/Track67Wiring.lean) | 196 | 15 | 19 |
| **Total** | **3,091** | **204** | **796** |

## Reproduction

Run the following Bash blocks from the worktree's `rhofloor` directory.
The scope and CPU restriction apply to every Lean and Lake invocation.
The source scan checks raw text including comments. All checks passed.

```bash
set -euo pipefail
F=RhoFloor/Frontier
D=sketches/frontier_tracks/track67_uniform_2n_clean_toffoli
T=$(mktemp -d)
function track67_limited() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 "$@"
}
track67_limited lake env lean --version
track67_limited lake build RhoFloor.Frontier.Track67
for src in "$F"/Track67*.lean; do
  track67_limited lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false "$src"
  test "$(wc -l < "$src")" -lt 900
done
if grep -inE 'sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|maxHeartbeats|maxRecDepth|linter[.]' "$F"/Track67*.lean; then
  exit 1
fi
track67_limited lake env lean -DwarningAsError=true --run scripts/Axioms.lean "$F"/Track67*.lean
git diff --check 5241afb..HEAD
```

The audit loads all targets with `importAll := true` at the private
environment level. It printed the following output.

```text
RhoFloor.Frontier.Track67: 24 decls checked, bad=0
RhoFloor.Frontier.Track67Circuit: 120 decls checked, bad=0
RhoFloor.Frontier.Track67Cleanup: 26 decls checked, bad=0
RhoFloor.Frontier.Track67Compression: 10 decls checked, bad=0
RhoFloor.Frontier.Track67Decoder: 22 decls checked, bad=0
RhoFloor.Frontier.Track67Degree: 17 decls checked, bad=0
RhoFloor.Frontier.Track67Encoding: 61 decls checked, bad=0
RhoFloor.Frontier.Track67Exterior: 29 decls checked, bad=0
RhoFloor.Frontier.Track67Flags: 23 decls checked, bad=0
RhoFloor.Frontier.Track67Leading: 10 decls checked, bad=0
RhoFloor.Frontier.Track67Mixed: 16 decls checked, bad=0
RhoFloor.Frontier.Track67Moore: 14 decls checked, bad=0
RhoFloor.Frontier.Track67Parameters: 133 decls checked, bad=0
RhoFloor.Frontier.Track67Prescription: 56 decls checked, bad=0
RhoFloor.Frontier.Track67Program: 55 decls checked, bad=0
RhoFloor.Frontier.Track67Simulation: 18 decls checked, bad=0
RhoFloor.Frontier.Track67Swaps: 26 decls checked, bad=0
RhoFloor.Frontier.Track67Tags: 67 decls checked, bad=0
RhoFloor.Frontier.Track67Tower: 50 decls checked, bad=0
RhoFloor.Frontier.Track67Wiring: 19 decls checked, bad=0
TOTAL: 20 modules, 796 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

## Capstone

The first conjunct directly states the unconditional lower bound. The
other 30 use the corresponding exported types. This test walks the
actual conjunction in the elaborated environment and checks definitional
equality for each component.

```bash
cat > "$T/Check.lean" <<'LEAN'
import RhoFloor.Frontier.Track67
open Lean Meta
open RhoFloor.Track67
#print axioms track67_master_capstone
#print axioms uniform_headline
#check uniform_headline
#check uniform_span
#check uniform_scratch
#check bennett
run_meta do
  let src ← IO.FS.readFile "RhoFloor/Frontier/Track67.lean"
  let names := `RhoFloor.Track67.uniform_headline :: ((src.splitOn "(type_of% @").drop 1).map fun s =>
    ("RhoFloor.Track67." ++ ((s.splitOn ")").headD "")).toName
  let mut target := (← getConstInfo `RhoFloor.Track67.track67_master_capstone).type
  unless names.length == 31 && names.eraseDups.length == 31 do
    throwError "missing or repeated component"
  for name in names, i in [0:names.length] do
    let mut part := target
    if i+1 < names.length then
      unless target.isAppOfArity ``And 2 do throwError "missing conjunction at {i}"
      part := target.getAppArgs[0]!
      target := target.getAppArgs[1]!
    let info ← getConstInfo name
    unless info.isTheorem do throwError "expected theorem {name}"
    unless ← isDefEq part info.type do throwError "type mismatch at {name}"
  logInfo m!"isDefEq PASS {names.length}/{names.length} unique component theorems"
LEAN
track67_limited lake env lean -DwarningAsError=true "$T/Check.lean"
```

```text
'RhoFloor.Track67.track67_master_capstone' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track67.uniform_headline' depends on axioms: [propext, Classical.choice, Quot.sound]
RhoFloor.Track67.uniform_headline (n : ℕ) (hn : 65536 ≤ n) (C : CleanToffoliCircuit n)
  (hc : C.computes ⇑(uniformPerm n)) : 2 * n + 3 * (n / 512) - 2 ≤ C.toffolis
RhoFloor.Track67.uniform_span (n : ℕ) (hn : 65536 ≤ n) (C : CleanToffoliCircuit n) (hc : C.computes ⇑(uniformPerm n)) :
  3 * n + 3 * (n / 512) - 1 ≤ dim C.W
RhoFloor.Track67.uniform_scratch (n : ℕ) (hn : 65536 ≤ n) (C : CleanToffoliCircuit n)
  (hc : C.computes ⇑(uniformPerm n)) :
  ∃ D, D.computes ⇑(uniformPerm n) ∧ D.toffolis ≤ C.toffolis ∧ D.scratch ≤ C.toffolis - (2 * n + 3 * (n / 512) - 2)
RhoFloor.Track67.bennett {n : ℕ} (F : Equiv.Perm (Cube n)) :
  max (MC ⇑F) (MC ⇑(Equiv.symm F)) ≤ Tclean F ∧ Tclean F ≤ 2 * (MC ⇑F + MC ⇑(Equiv.symm F))
isDefEq PASS 31/31 unique component theorems
```

## Independent finite checks

[verify_track67.py](verify_track67.py) uses the Python standard library
on Linux with assertions enabled, warnings treated as errors and CPU 1.
Its AST traversal starts at `main` and follows direct function calls.
The checks use no Lean output.

* Boundary samples include consecutive widths around the first two
  quotient increases and the neighbors of powers of two up to 2^64.
  The universal arithmetic statements are proved in Lean.
* The binary tower test checks the seed obstruction and Frobenius
  identity. A separate test enumerates all two-symbol messages over a
  16-element field and checks the concatenated code's minimum distance.
* The Moore test checks every exterior degree of the 31 binary
  hyperplanes in dimension five, then evaluates two-AND programs using
  truth-table Möbius inversion and minors over a polynomial-basis field.
* The 64-bit test uses a repetition header, four active Y coordinates,
  full salt enumeration in GF(16), and the three-point blocks. It checks
  the entire moved set, validation failures and inverse decoding. It
  sums moment changes on the moved set for all 64 singleton X tests
  and every required Y column, including inactive variables.
* The circuit test enumerates all traces of up to four Toffolis on three
  data wires and a zero scratch wire. For clean traces it computes the
  two spans at every cut, sets L to the actual rank gain and finds a
  three-wire implementation by breadth-first search. This finite test
  uses no free affine layers. Lean proves the general result including
  those layers and unbounded scratch.

```bash
taskset -c 1 python3 -B -W error "$D/verify_track67.py"
```

Verbatim standard output follows.

```text
AST: 26 reachable functions, 0 unused helpers, CPU 1
boundaries: 1169 uniform widths, 7 quadratic widths, floors 131454 and 8195
tower: widths 1/2/4/8, 256 concatenated tags, minimum distance 10
Moore: 124 full-rank exterior blocks over GF(32), 1013 nonconstant two-AND outputs detected
swaps: 24 active entries, 6840 disjoint points, 117056 triangular moment checks
scratch: 22621 traces, 8434 clean, 1053 using scratch, 16 tight, all resynthesized on three wires
PASS Track 67
```

### Negative mutation tests

Every following run exited with an assertion failure. Each mutation
changes one input to a check and leaves its reference criterion intact.

| Argument | Change | Observed failure |
|---|---|---|
| `rows` | Reserve 1,025 field blocks instead of 1,024 at the quadratic threshold | `quadratic row capacity` |
| `moore` | Duplicate the third Moore row in the fourth | `exterior rank` |
| `tag` | Drop the side index from the tag | `block collision` |
| `cycle` | Fix one moved point while retaining the other images | `mixed moment` |
| `scratch` | Increase the rank witness by one | `scratch budget` |

```bash
for mutation in rows moore tag cycle scratch; do
  if taskset -c 1 python3 -B -W error "$D/verify_track67.py" --mutate "$mutation" > "$T/$mutation" 2>&1; then
    exit 1
  fi
  grep '^AssertionError:' "$T/$mutation"
done
```
