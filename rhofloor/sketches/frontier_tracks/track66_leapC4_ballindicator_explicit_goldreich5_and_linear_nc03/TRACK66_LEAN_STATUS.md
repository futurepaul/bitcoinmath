# Track 66 · Lean status

Stage 2 was developed on `track66/neon-leapC4-ballindicator-explicit-goldreich5-and-linear-nc03`
from `e3cef2260f11562222c8a79432ec0e4d1aa4e8c4`, whose parent is `546342b`.
All changes are additions. The top-level `RhoFloor.lean` is unchanged.
The entry point is `RhoFloor.Frontier.Track66`.

## Result

* 18 Lean files, 2,615 source lines, maximum 247 lines in one file.
* 113 public component theorems, one public capstone and 16 private theorems.
  The kernel audit counts 400 total declarations including generated constants.
* The umbrella build passed. All 18 files separately passed with warnings as errors.
  A raw case-insensitive scan returned no forbidden substrings.
* The capstone is a right-associated conjunction of the entire component types.
  The independent type check compared 113 of 113 successfully. Sorting the named
  source theorems and the conjunct names also gave identical lists.
* The two signed barrier schedules, actual three-wire classification, strip
  extension and tiling, quotient extraction, projected affine branches and the
  three ceiling packages are formalized. See [BRIEF.md](BRIEF.md) for scope and
  [PROOF_DRAFT.md](PROOF_DRAFT.md) for the proof steps.

## Reproduction

Start in the repository's `rhofloor` directory with the pinned dependencies
available. All commands below use Bash. Run the sections in order.

```bash
set -euo pipefail
SD=sketches/frontier_tracks/track66_leapC4_ballindicator_explicit_goldreich5_and_linear_nc03
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 5 env LEAN_NUM_THREADS=1 lake build RhoFloor.Frontier.Track66
for src in RhoFloor/Frontier/Track66*.lean; do
  echo "$src"
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 5 env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -DautoImplicit=false "$src" || exit 1
done
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 5 env LEAN_NUM_THREADS=1 lake env lean --run scripts/Axioms.lean RhoFloor/Frontier/Track66*.lean
wc -l RhoFloor/Frontier/Track66*.lean
if grep -Ein 'sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|maxHeartbeats|maxRecDepth|linter\.' RhoFloor/Frontier/Track66*.lean; then
  exit 1
fi
sha256sum "$SD"/{SKETCH.md,WISH_PROOFS.md,probe_track66.py}
git diff --exit-code e3cef22 -- "$SD"/{SKETCH.md,WISH_PROOFS.md,probe_track66.py}
git diff --check e3cef22..HEAD
taskset -c 5 python3 -W error -B "$SD/probe_track66.py"
taskset -c 5 python3 -W error -B "$SD/verify_track66.py"
```

The umbrella build reported `Build completed successfully (7364 jobs).`
The per-file check emitted no Lean diagnostics. The audit explicitly requested
every Track 66 module, including those imported by the umbrella.

```text
RhoFloor.Frontier.Track66: 1 decls checked, bad=0
RhoFloor.Frontier.Track66AndXor: 51 decls checked, bad=0
RhoFloor.Frontier.Track66BallIndicator: 28 decls checked, bad=0
RhoFloor.Frontier.Track66Barrier: 22 decls checked, bad=0
RhoFloor.Frontier.Track66Fourier: 19 decls checked, bad=0
RhoFloor.Frontier.Track66GateClassification: 68 decls checked, bad=0
RhoFloor.Frontier.Track66Grassmannian: 36 decls checked, bad=0
RhoFloor.Frontier.Track66GrassmannianAndDenseQuadAvoid: 16 decls checked, bad=0
RhoFloor.Frontier.Track66Kikuchi: 17 decls checked, bad=0
RhoFloor.Frontier.Track66Moments: 28 decls checked, bad=0
RhoFloor.Frontier.Track66PureRatBSSLinearNC03Avoid: 9 decls checked, bad=0
RhoFloor.Frontier.Track66RankTwo: 36 decls checked, bad=0
RhoFloor.Frontier.Track66Resolvent: 8 decls checked, bad=0
RhoFloor.Frontier.Track66Reversible: 12 decls checked, bad=0
RhoFloor.Frontier.Track66RigidityAndGoldreich5RimWalls: 19 decls checked, bad=0
RhoFloor.Frontier.Track66Schedules: 10 decls checked, bad=0
RhoFloor.Frontier.Track66SwappedSum: 13 decls checked, bad=0
RhoFloor.Frontier.Track66TraceOrder: 7 decls checked, bad=0
TOTAL: 18 modules, 400 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

### Type and coverage check

The following check imports the compiled capstone and walks its type with
`Lean.Meta.isDefEq`. Its separate source comparison detects missing or repeated
component names even when every remaining conjunct is well typed.

```bash
{
  cat <<'LEAN'
import Lean
import RhoFloor.Frontier.Track66
open Lean Elab Command
run_cmd do
  liftTermElabM do
    let mut ty := (← getConstInfo `RhoFloor.Track66.track66_master_capstone).type
    let names : Array Name := #[
LEAN
  sed -nE 's/^    \(type_of% @([a-zA-Z0-9_]+)\).*/      `RhoFloor.Track66.\1,/p' RhoFloor/Frontier/Track66.lean | sed '$s/,$//'
  cat <<'LEAN'
    ]
    for i in [:names.size] do
      let n := names[i]!
      let last := i + 1 == names.size
      unless last || ty.isAppOfArity ``And 2 do throwError "missing conjunct"
      let t := if last then ty else ty.appFn!.appArg!
      unless ← Meta.isDefEq t (← getConstInfo n).type do throwError "mismatch {n}"
      unless last do ty := ty.appArg!
    logInfo m!"isDefEq passed for {names.size} conjuncts"
LEAN
} > /tmp/Track66Types.lean
diff -u <(sed -nE 's/^theorem ([a-zA-Z0-9_]+).*/\1/p' RhoFloor/Frontier/Track66?*.lean | sort) \
        <(sed -nE 's/^    \(type_of% @([a-zA-Z0-9_]+)\).*/\1/p' RhoFloor/Frontier/Track66.lean | sort)
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 5 env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true /tmp/Track66Types.lean
```

```text
isDefEq passed for 113 conjuncts
```

### Stage 1 SHA-256 values

```text
0b8020cbb0784d69cb7579a46abdbe6e5e4a90207ab774afd899be6d63735493  SKETCH.md
8d7b54c2f54c98917ec7136af32ce96b3a535b556a1dbc95885c96a9f5b987d7  WISH_PROOFS.md
d37a617d115edcf36022c388d4292395dbc1393a644a2d3b02e82cd0a5ea0933  probe_track66.py
```

### Independent verifier

`verify_track66.py` uses only the Python standard library and reads its own
source for the AST check. It uses integer bitsets, exact rational elimination,
direct evaluation, finite sums and enumerated examples. The verifier does not
invoke the Lean code or import the Stage 1 probe. The blocked-class example
exhausts the small code. The quadratic example fixes bits in the preimages of
projected affine branches. Neither empirical check establishes a runtime bound.

Verbatim standard output from the verifier follows.

```text
NC03  186 unbalanced + 14 affine + 8 majority + 24 mux + 24 AND-XOR = 256
Rank2  determinant signs (-,0,+) 660 16 574
BSS fixed m 2 N 2000 u 2/13 max correlation 0 < 1000
BSS telescope m 1 N 1950 u 3101/19500 max correlation -1 < 975
Strip  N=6 d=8 shifts 256 tiles 2 min rank 2
MRD  dimension 8, intersection 5, shifts 128, blocked classes 2 / 8
Dense  m=8 t=3 k=19 branches 8 witness 2048 range size 256
Moments  simplex bias 1/7 Welch cases 18 swapped dual cases 16
Ball  repeated label 31/16 nonuniform 2857/121 column Walsh 2381/32
Kikuchi  level 2 moments 2,4 1639/72 229393/10368 split at 5 -5/24 5/24
Kikuchi  level 3 moments 2,4 8005/72 1086523/10368 split at 5 -5/24 5/24
Steiner  PG(2,3) active pair vertices 60
Goldreich5  orthogonal monomials 26 signed sandwiches 64
PASS 24 top-level functions, 0 unused
```

### Mutation checks

All five temporary variants exited on assertions. Changing the Woodbury cross
term failed the direct inverse comparison. Removing the column spaces failed
the all-shift rank check. Replacing concatenated rank by left rank broke the
collision equality. Removing the negative edge erased the length-five split.
Replacing the quadratic AND by OR broke the signed sandwich. These variants
are independently reproducible without modifying the verifier.

```bash
scratch=$(mktemp -d)
for mutation in 's/s-gamma/s+gamma/g' 's/proj+\[u/proj+[0*u/' 's/rank(a+b)/rank(a)/' 's/weights = \[-2/weights = [2/' 's/g = parity((a\*b)/g = parity((a|b)/'; do
  sed "$mutation" "$SD/verify_track66.py" > "$scratch/mutant.py"
  if taskset -c 5 python3 -W error -B "$scratch/mutant.py" > "$scratch/log" 2>&1; then
    echo "Survived $mutation"
    exit 1
  fi
  grep -q '^AssertionError' "$scratch/log" || { cat "$scratch/log"; exit 1; }
  echo "Rejected $mutation"
  tail -3 "$scratch/log"
done
rm "$scratch/mutant.py" "$scratch/log"
rmdir "$scratch"
```

The checks leave WL66.1 and WL66.2 open. The hypergraph result is conditional
on the stated girth and order conditions. It gives no general existence theorem
for dense high-girth hypergraphs. The code-space result is a quotient argument
with a Gabidulin instance. It does not certify a polynomial-time algorithm for
large arbitrary quotients.
