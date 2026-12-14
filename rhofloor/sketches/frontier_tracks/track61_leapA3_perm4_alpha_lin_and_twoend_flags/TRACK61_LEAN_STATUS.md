# Track 61 · Lean verification record

Stage 2 was built on commit `ba31676c32f48d11da03f0c2921439e63070e450`, whose parent is `546342b`. Branch `track61/neon-leapA3-perm4-alpha-lin-and-twoend-flags`. The worktree adds the 15 modules below and four files in this directory. The repository umbrella and every Track 58 file are unchanged.

The [research brief](BRIEF.md) states the hypotheses and outstanding problems. The [proof guide](PROOF_DRAFT.md) links to every component theorem. WL61-A1 and WL61-B1 remain open.

## Build and audit

Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The build completed successfully with 18,303 Lake jobs including dependencies. All 15 source files passed individual strict elaboration. There are 2,971 Lean lines, 149 component theorems and the umbrella theorem. The longest file is 314 lines. The audit includes private declarations and generated constants. All 461 checked declarations passed.

Run the Bash blocks in order from the repository's `rhofloor` directory. Each invocation has one Lean thread, CPU 1, an 8 GiB memory limit and no swap.

```bash
set -euo pipefail
D=sketches/frontier_tracks/track61_leapA3_perm4_alpha_lin_and_twoend_flags
F=RhoFloor/Frontier
T=$(mktemp -d)
function track61_limited() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 "$@"
}
track61_limited lake env lean --version
track61_limited lake build RhoFloor.Frontier.Track61
for src in "$F"/Track61*.lean; do
  track61_limited lake env lean -DwarningAsError=true -DautoImplicit=false "$src"
done
track61_limited lake env lean -DwarningAsError=true --run scripts/Axioms.lean "$F"/Track61*.lean
wc -l "$F"/Track61*.lean
if grep -inE 'sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|maxHeartbeats|maxRecDepth|linter\.' "$F"/Track61*.lean; then exit 1; fi
```

The source scan found zero raw matches. The audit printed the following results.

```text
RhoFloor.Frontier.Track61: 1 decls checked, bad=0
RhoFloor.Frontier.Track61ComplexFermatAndHessAlg: 10 decls checked, bad=0
RhoFloor.Frontier.Track61DiagonalCongruence: 7 decls checked, bad=0
RhoFloor.Frontier.Track61DistanceExample: 33 decls checked, bad=0
RhoFloor.Frontier.Track61DualKernel: 15 decls checked, bad=0
RhoFloor.Frontier.Track61FermatBound: 30 decls checked, bad=0
RhoFloor.Frontier.Track61FermatProducts: 47 decls checked, bad=0
RhoFloor.Frontier.Track61PermJets: 60 decls checked, bad=0
RhoFloor.Frontier.Track61PermSquares: 69 decls checked, bad=0
RhoFloor.Frontier.Track61RealPermBorderDC: 41 decls checked, bad=0
RhoFloor.Frontier.Track61Teleportation: 21 decls checked, bad=0
RhoFloor.Frontier.Track61TwoEnd: 25 decls checked, bad=0
RhoFloor.Frontier.Track61UnrestrictedMultiOutputMC: 25 decls checked, bad=0
RhoFloor.Frontier.Track61WildGates: 52 decls checked, bad=0
RhoFloor.Frontier.Track61WireProducts: 25 decls checked, bad=0
TOTAL: 15 modules, 461 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

## Capstone and anchors

The component types occur in the declaration of [track61_master_capstone](../../../RhoFloor/Frontier/Track61.lean#L14). The checker walks the actual conjunction and compares each argument with the corresponding exported theorem type in the Lean environment. It treats the final argument as one theorem even when that theorem itself concludes a conjunction.

```bash
cat > "$T/Check.lean" <<'LEAN'
import RhoFloor.Frontier.Track61
open Lean Meta

run_meta do
  let src ← IO.FS.readFile "RhoFloor/Frontier/Track61.lean"
  let names := (src.splitOn "(type_of% @").drop 1 |>.map fun s =>
    ("RhoFloor.Track61." ++ ((s.splitOn ")").headD "")).toName
  let mut target := (← getConstInfo `RhoFloor.Track61.track61_master_capstone).type
  unless names.length == 149 && names.eraseDups.length == 149 do
    throwError "missing or repeated component"
  for name in names, i in [0:names.length] do
    let mut part := target
    if i + 1 < names.length then
      unless target.isAppOfArity ``And 2 do throwError "missing conjunction at {i}"
      part := target.getAppArgs[0]!
      target := target.getAppArgs[1]!
    let info ← getConstInfo name
    unless info.isTheorem do throwError "expected theorem {name}"
    unless ← isDefEq part info.type do throwError "type mismatch for {name}"
  logInfo m!"isDefEq PASS {names.length}/{names.length} unique component theorems"
LEAN
track61_limited lake env lean -DwarningAsError=true "$T/Check.lean"
taskset -c 1 python3 -W error -B - "$D" <<'PY'
from pathlib import Path
import re
from collections import Counter
import sys

folder = Path(sys.argv[1])
src = Path('RhoFloor/Frontier')
guide = (folder / 'PROOF_DRAFT.md').read_text()
decls = []
for path in sorted(src.glob('Track61?*.lean')):
    ns = ''
    for line, text in enumerate(path.read_text().splitlines(), 1):
        if text.startswith('namespace ') and not text.startswith('namespace RhoFloor.'):
            ns = text.split()[1] + '.'
        elif text.startswith('end '):
            ns = ''
        elif text.startswith('theorem '):
            name = ns + text.split()[1]
            decls.append(name)
            link = f'[`{name}`](../../../{path}#L{line})'
            assert link in guide, link
umbrella = (src / 'Track61.lean').read_text()
names = re.findall(r'type_of% @([^)]+)', umbrella)
assert len(names) == len(set(names)) == 149
assert Counter(decls) == Counter(names)
for link in re.findall(r'\]\(([^)]+)\)', guide):
    file, _, lineno = link.partition('#L')
    target = folder / file
    assert target.is_file(), target
    if lineno:
        assert 0 < int(lineno) <= len(target.read_text().splitlines())
print("PASS 149 source theorems, 149 component types, 149 proof anchors")
PY
```

```text
isDefEq PASS 149/149 unique component theorems
PASS 149 source theorems, 149 component types, 149 proof anchors
```

## Stage 1 integrity

The SHA-256 values recorded before work and after verification agree byte for byte.

```bash
(
  cd "$D"
  sha256sum -c <<'HASHES'
83f132726dbd9be30cdbe63f4bee79f96c68702d45516174c0b600dd1dfb3674  SKETCH.md
4b820e61abde9269881aad26250e37cb67ce2857408d393eb1d2401fd9cc488c  WISH_PROOFS.md
df0de742fc180a7b96d66dd363e1768ec355fb5ffc2d452806a7e48e9dea7674  probe_track61.py
HASHES
)
git diff --exit-code ba31676..HEAD -- "$D/SKETCH.md" "$D/WISH_PROOFS.md" "$D/probe_track61.py"
git diff --check ba31676..HEAD
if git diff --unified=0 ba31676..HEAD | grep -F 'file:'"//"; then exit 1; fi
taskset -c 1 python3 -W error -B "$D/probe_track61.py"
```

The original probe also exited successfully. Its finite computations are separate from the Lean proofs.

## Independent checks

[verify_track61.py](verify_track61.py) uses only the Python standard library. It imports neither the original probe nor any Lean data. It builds jets independently from permutations and checks every Gram entry on the parametrized basis. Matrix ranks and polynomial tests use exact arithmetic over the field of order 1009, and binary ranks use elimination over the field of order two. The circuit checks test operand membership before every AND. Small biases are exact averages over all direction tuples. Larger quadratic biases use the rank of the polar matrix computed from the truth table.

The negative controls include a changed permanent corner, support-one rows, perturbed weights and operator blocks, a reversed circuit, broken cubic cancellation and odd block sizes. The four-bit search enumerates every reachable span through two gates. It tests both the even-weight exclusion and a reachable odd-weight example. The verifier checks by AST that every top-level function has a call site. These checks are finite, and the general claims above use the Lean audit.

```bash
taskset -c 1 python3 -W error -B "$D/verify_track61.py" > "$T/verifier.out"
cat "$T/verifier.out"
sed -n '/^## Verifier stdout$/,$p' "$D/TRACK61_LEAN_STATUS.md" | sed '1,3d;$d' > "$T/recorded.out"
cmp "$T/recorded.out" "$T/verifier.out"
```

## Verifier stdout

```text
A1  n=2..6 exact permutation jets, Gram identities, tangent bases [2, 5, 10, 17, 26]
A2  diagonal ranks incl. 134 random GL cases, six root codes, [17,8,5] cube=14
A3/A4  square characteristic polynomials, broken hypotheses, dual-kernel minors
B1  GF(4)/GF(8) floors [3, 5] cubic bias 11/32, quartic intermediate, 53 two-output tests in 60 legal DAGs
N61.B1  J-I involutions t=1..8, truth tables t=1..3, excess over witness circuit size [0, 1, 2]
B2  exact four-bit reachable space counts [1, 36, 2521] even excluded, odd control reachable
PASS  exact finite checks, 28 top-level functions, zero unused
```
