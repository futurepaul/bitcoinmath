# Track 69 verification record

The [capstone](../../../RhoFloor/Frontier/Track69.lean) builds against
the literal P-521 generator. E1 and two-shift G4 are proved. The only
analytic premise in the capstone is `Track6.HasLangSheaf4ShiftBound`
for the three-party conclusions. See [the results](BRIEF.md) and
[the proof](PROOF_DRAFT.md).

## Source and audit coverage

The theorem column counts source theorems including private helpers. Kernel
counts include definitions and generated declarations.

| Module | Lines | Theorems | Private theorems | Kernel declarations |
|---|---:|---:|---:|---:|
| [Track69](../../../RhoFloor/Frontier/Track69.lean) | 88 | 10 | 0 | 10 |
| [Bounds](../../../RhoFloor/Frontier/Track69Bounds.lean) | 92 | 10 | 2 | 15 |
| [Box](../../../RhoFloor/Frontier/Track69Box.lean) | 116 | 5 | 2 | 13 |
| [Curve](../../../RhoFloor/Frontier/Track69Curve.lean) | 110 | 7 | 0 | 11 |
| [Elliptic](../../../RhoFloor/Frontier/Track69Elliptic.lean) | 53 | 3 | 1 | 5 |
| [Fourier](../../../RhoFloor/Frontier/Track69Fourier.lean) | 82 | 4 | 1 | 19 |
| [Gram](../../../RhoFloor/Frontier/Track69Gram.lean) | 138 | 8 | 3 | 18 |
| [Masks](../../../RhoFloor/Frontier/Track69Masks.lean) | 123 | 8 | 2 | 9 |
| [Rectangle](../../../RhoFloor/Frontier/Track69Rectangle.lean) | 113 | 3 | 1 | 9 |
| [Three](../../../RhoFloor/Frontier/Track69Three.lean) | 129 | 4 | 0 | 13 |
| [Transfer](../../../RhoFloor/Frontier/Track69Transfer.lean) | 120 | 4 | 1 | 7 |
| **Total** | **1,164** | **66** | **13** | **129** |

## Reproduction

Run in `rhofloor/`. Track 6 directly imports Mathlib and the existing
fixed-generator library. Its initial build took about three minutes
on the shared core. The modules import it directly and use Lean's
`import all` for private analytic helpers. Track 21 and Track 24 also
need compilation on a cold checkout. Existing files are unchanged.

```sh
set -e
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 6 env LEAN_NUM_THREADS=1 lake --wfail build RhoFloor.Frontier.Track69
for source in RhoFloor/Frontier/Track69*.lean; do
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 6 env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true "$source"
done
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 6 env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true --run scripts/Axioms.lean RhoFloor/Frontier/Track69*.lean
taskset -c 6 python3 -W error -B sketches/frontier_tracks/track69_p521_track6_circuit_floors/verify_track69.py
```

Both the ordinary target build and the build with `--wfail` completed
successfully (18,964 jobs). All eleven individual strict checks passed.
The raw case-insensitive source scan, including Lean comments, found zero
forbidden tokens. The module audit imports private bodies and walks their
kernel dependencies.

```text
RhoFloor.Frontier.Track69: 10 decls checked, bad=0
RhoFloor.Frontier.Track69Bounds: 15 decls checked, bad=0
RhoFloor.Frontier.Track69Box: 13 decls checked, bad=0
RhoFloor.Frontier.Track69Curve: 11 decls checked, bad=0
RhoFloor.Frontier.Track69Elliptic: 5 decls checked, bad=0
RhoFloor.Frontier.Track69Fourier: 19 decls checked, bad=0
RhoFloor.Frontier.Track69Gram: 18 decls checked, bad=0
RhoFloor.Frontier.Track69Masks: 9 decls checked, bad=0
RhoFloor.Frontier.Track69Rectangle: 9 decls checked, bad=0
RhoFloor.Frontier.Track69Three: 13 decls checked, bad=0
RhoFloor.Frontier.Track69Transfer: 7 decls checked, bad=0
TOTAL: 11 modules, 129 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

Selected Lean dependency reports on importing the umbrella follow.

```text
'RhoFloor.Frontier.Track69.track69_master_capstone' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track69.p521_headlines' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track69.p521_full_E1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track69.p521_full_G4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track69.p521_paired_fourier' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Independent numerical checks

[verify_track69.py](verify_track69.py) uses Python's standard library and
pins itself to CPU 6. It checks p by Lucas–Lehmer, derives the order's
base prime by Pocklington and replays 27 ECPP rows from
[P521UnconditionalECPP.lean](../../../RhoFloor/P521UnconditionalECPP.lean)
using affine arithmetic with invertible denominators. It checks the
generator equation, nG, Hasse inequalities and literal parameters.
Alternating arctangent bounds and the positive series for twice
atanh(1/3) enclose π and log 2. All subsequent inequalities use integers
and fractions, including the eighth-power comparison and strict integer
cutoffs. The derived integers are matched against the umbrella source.

The checker tests both scalar residue classes and all placements of the
even prefix using coordinate projections. Lean proves the general
restriction for arbitrary circuits. The numerical replay takes the
analytic inequalities as mathematical inputs and does not establish
the genus-37 hypothesis.

Four negative tests are run on each invocation.

| Mutation | Check that fails |
|---|---|
| Replace n by n−2 | The multiple of G is nonzero |
| Use c = 1/9 | The harmonic mass differs from 11/10 |
| Decrease the plateau box numerator by one | The proposed eighth power is too small |
| Fix the odd prefix | The lifted scalar has the opposite parity |

### Verbatim verifier stdout

```text
P-521 OK | Lucas-Lehmer, 27 ECPP steps, nG = O, cofactor one
Exact enclosures OK | plateau L1 = 11/10, paired L1 = 121/100, peak <= 81/100
plateau | rank, weight/MAJ, THR >= 579142918328559574 21957150655471942 60
plateau | assuming four-shift, Poly2, SYM, NOF >= 1223 1494149 11
sine | rank, weight/MAJ, THR >= 661045473883396953 28289911337927963 60
sine | assuming four-shift, Poly2, SYM, NOF >= 1007 1013334 10
Even prefix OK | 2/2 bipartite and 3/3 three-party placements
Rejected mutations | n-2, c=1/9, box-1ulp, odd-prefix
AST | 15 functions reachable, 0 unused
```
