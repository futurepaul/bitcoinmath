# Track 65 • Lean and verifier status

## Reproduction record

Stage 2 was implemented locally on `track65/neon-leapB4-hub-smachine-proofdag-and-3sweep-cnot` from `985e9aea642d24d7724db3459c2646c65525278f`. The new files leave the repository umbrella and the three Stage 1 sources unchanged.

| Measure | Result |
| --- | --- |
| Lean source | 29 modules, 4,196 lines, longest file 276 lines |
| Build | `RhoFloor.Frontier.Track65` succeeded |
| Individual module checks | 29 passed with `-DwarningAsError=true`, zero warnings |
| Whole-module dependency audit | 1,005 declarations, including private declarations, zero violations |
| Raw case-insensitive substring check | Zero hits |
| Capstone | 41 complete theorem types compared by `Lean.Meta.isDefEq`, all passed |
| Independent verifier | 423 lines, 26 top-level functions, zero unused |

The imports are available on the provenance base. The principal interfaces are Track 56 retraction, Track 59 proof DAGs and topology, Track 38 straight-line multiplicative complexity, Track 51 restriction and Moore lemmas, Track 59/60 depth-two linear circuits, and the Alman overlap theorem. No Track 62 or Track 63 branch is needed.

## Reproduce from the worktree root

Run in Bash on the Linux build host. Each invocation uses the requested one-core scope. The source scan treats matches anywhere in a Lean file as failures.

```bash
set -euo pipefail
cd rhofloor
F=RhoFloor/Frontier
D=sketches/frontier_tracks/track65_leapB4_hub_smachine_proofdag_and_3sweep_cnot
base=985e9aea642d24d7724db3459c2646c65525278f
wrap=(systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 4 env LEAN_NUM_THREADS=1)
"${wrap[@]}" lake build RhoFloor.Frontier.Track65
mods=()
for f in "$F"/Track65*.lean; do
  "${wrap[@]}" lake env lean -DwarningAsError=true "$f"
  x=${f%.lean}
  mods+=("${x//\//.}")
done
"${wrap[@]}" lake env lean -DwarningAsError=true --run scripts/Axioms.lean "${mods[@]}"
if grep -Ein 'sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|maxHeartbeats|maxRecDepth|linter\.' "$F"/Track65*.lean; then exit 1; fi
wc -l "$F"/Track65*.lean
taskset -c 4 python3 -W error -B "$D/verify_track65.py"
for f in SKETCH.md WISH_PROOFS.md probe_track65.py; do
  git show "$base:rhofloor/$D/$f" | cmp - "$D/$f"
done
(cd "$D" && sha256sum SKETCH.md WISH_PROOFS.md probe_track65.py)
git diff --check "$base"..HEAD
if grep -nF 'file:'"//" "$F"/Track65*.lean "$D"/{BRIEF.md,PROOF_DRAFT.md,TRACK65_LEAN_STATUS.md,verify_track65.py}; then exit 1; fi
```

## Capstone check

`Track65.lean` states the full conjunction and supplies the component theorems without applying them to specialized inputs. Its final command retrieves the inferred type of `track65_master_capstone`, traverses the outer right-associated conjunction in order, and compares each leaf with the declared type of its corresponding theorem. The final leaf is compared whole, including its internal conjunctions. A failed comparison raises an elaboration error. For a negative control, substituting `widthN_cut_mono` for the final expected name in a temporary copy produced `type mismatch at RhoFloor.Track65.widthN_cut_mono`.

## Dependency audit

The public and private kernel bodies were loaded by the repository's `scripts/Axioms.lean`. The dependency allowlist is exactly `[propext, Classical.choice, Quot.sound]`. Individual declarations can use a subset.

```text
RhoFloor.Frontier.Track65: 1 decls checked, bad=0
RhoFloor.Frontier.Track65Area: 50 decls checked, bad=0
RhoFloor.Frontier.Track65Bennett: 43 decls checked, bad=0
RhoFloor.Frontier.Track65Blocks: 29 decls checked, bad=0
RhoFloor.Frontier.Track65Box: 34 decls checked, bad=0
RhoFloor.Frontier.Track65Brooks: 52 decls checked, bad=0
RhoFloor.Frontier.Track65Circulant: 38 decls checked, bad=0
RhoFloor.Frontier.Track65CleanToffoliAndNonlinearCutComm: 1 decls checked, bad=0
RhoFloor.Frontier.Track65Communication: 34 decls checked, bad=0
RhoFloor.Frontier.Track65Composite: 28 decls checked, bad=0
RhoFloor.Frontier.Track65Cube: 70 decls checked, bad=0
RhoFloor.Frontier.Track65Diagonal: 13 decls checked, bad=0
RhoFloor.Frontier.Track65Dirty: 23 decls checked, bad=0
RhoFloor.Frontier.Track65Field: 27 decls checked, bad=0
RhoFloor.Frontier.Track65Filtration: 47 decls checked, bad=0
RhoFloor.Frontier.Track65Grid: 16 decls checked, bad=0
RhoFloor.Frontier.Track65MagnusDiagonalAndSectorLock: 40 decls checked, bad=0
RhoFloor.Frontier.Track65Overlap: 24 decls checked, bad=0
RhoFloor.Frontier.Track65Parity: 15 decls checked, bad=0
RhoFloor.Frontier.Track65Rectangles: 68 decls checked, bad=0
RhoFloor.Frontier.Track65Retraction: 7 decls checked, bad=0
RhoFloor.Frontier.Track65Routing: 33 decls checked, bad=0
RhoFloor.Frontier.Track65Schreier: 138 decls checked, bad=0
RhoFloor.Frontier.Track65Scratch: 44 decls checked, bad=0
RhoFloor.Frontier.Track65SwappedSumCnotAndWidthNWall: 13 decls checked, bad=0
RhoFloor.Frontier.Track65Sweeps: 32 decls checked, bad=0
RhoFloor.Frontier.Track65Tower: 27 decls checked, bad=0
RhoFloor.Frontier.Track65Transfer: 23 decls checked, bad=0
RhoFloor.Frontier.Track65WidthCuts: 35 decls checked, bad=0
TOTAL: 29 modules, 1005 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

## Independent verifier

`verify_track65.py` uses only the standard library. Its only source read is its own text for the AST check. It neither loads Stage 1 nor consumes Lean data or build products. The finite checks complement the parametric proofs.

* Binary polynomial arithmetic modulo $X^4+X+1$ provides an independent inversion table. Parallel truth vectors verify a separate scheduling of the five products and the twenty-gate clean construction with reusable temporary XOR wires. All 21 recorded cuts are tested for both span inclusions. The Python register layout differs from Lean's 19-ancilla layout.
* A nonlinear protocol is evaluated on every five-bit input for every cut. Transcript classes are checked for rectangular closure, the mixing law and both fiber counts. The grid tests enumerate edges and slices.
* A letter-by-letter free-group walk accumulates signed edge coefficients, first coordinates and twice the skew form. The tests check exact translated commutators and fillings, twists, inverse paths, Brooks seams and the sector threshold.
* Exhaustive small binary matrices compare greedy elimination with independent determinant expansion and nearest low-rank distances. Exact integers and fractions check the dyadic margins and the complete set of threshold minima for eleven width profiles. The internal bit parameter starts at 127 for the prime-corner construction with outer $B=128$.
* Temporary mutations of a Toffoli control, the negative-edge sign, the body coefficient, the last block index and the dyadic constant each failed verification. The original Stage 1 odd-cap counterexample is also checked directly.

### Verbatim verifier stdout

```text
GF16: inverse, full cubic rank, dirty 5, clean 20, span 11, all 21 cuts OK
Parity: Toffoli threshold, inverse and odd-degree cube for 3..12 OK
Communication: 32 cuts x 32 inputs, transcript closure, all fibers and 3 grids OK
Words: 1200 seams, n=2..8 skew and chains, 30 twists, 64 sector locks OK
Diagonal: 530 matrices with unique completions, exhaustive 3x3 rigidity OK
Width: 1605 cuts, regular graph capacities and B=129 cap regression OK
Dyadic transfer: 33453 scales, B=127..512, Paley p=11,19,43 OK
PASS: 26 top-level functions, zero unused
```

## Stage 1 SHA-256 values

```text
db6fd32484b706c416284cb1a25b761a048056caa6853e05389be78196de6692  SKETCH.md
84f79ab7f2db438fcc69779c6c2280cee96b2a5c5f227e722f230be625bc1384  WISH_PROOFS.md
a34ef21caf837852e5dcb47af5b54f0ae9edd7bd808e2e60f0ebf0f361382930  probe_track65.py
```

## Scope

The checked statements and the corrected odd-$B$ cap are detailed in `PROOF_DRAFT.md`. The zero-chain result is equality of every signed path evaluation with zero. The exact area is for the base presentation. Scratch compression is the general cut dimension bound together with the tight-case encoding needed for parity. The bias-based transfer records its hypotheses, and the unconditional all-sizes theorem uses a prime corner. Only the specified additive and variation ceilings, fixed-parameter width wall and two power-map families are claimed here. WL65-B1 and WL65-B2 are open.
