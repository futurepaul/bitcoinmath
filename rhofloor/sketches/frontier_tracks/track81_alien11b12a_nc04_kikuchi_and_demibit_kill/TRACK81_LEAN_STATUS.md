# Track 81 | Lean status and reproduction

**Passed locally** on branch `explore/alien-hunter-11b-door2-nc04-29orbits-demibits` over `dabd3a72c4da58cf5a7968899a4137c85be603b5`. Lean 4.36.0, x86_64 Linux, toolchain revision `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The entry point is [Track81.lean](../../../RhoFloor/Frontier/Track81.lean). See [BRIEF.md](BRIEF.md) for the statements with every binder and [PROOF_DRAFT.md](PROOF_DRAFT.md) for proof details.

The umbrella build succeeded. All 40 modules and the standalone [Audit.lean](Audit.lean) passed direct elaboration with warnings promoted to errors. The audit ran separately with the same strict flag. The repository checker reported zero bad declarations and zero banned-token hits. The independent [Python verifier](verify_track81.py) passed all 60 mutation controls. The new files contain no local URI links.

## Scope

* The fixed-power walk proof gives a rational deterministic subquadratic construction with exponent 27/16. The growing-power alternative has a stronger stretch estimate with a larger direct evaluation cost. The proof uses a reversible trace potential in place of the blueprint's inverse-power estimate.
* The percentages for linear avoidance require the matching, unsigned multiplicity or supplied weight hypotheses in the brief. The dual law separates a zero minimum bias from the finite reciprocal case.
* The one-sided test uses a rational Gram relaxation or parity image membership. Its probability theorem assumes independent uniform ordered draws with replacement. Its uniform-output estimate holds at every fixed wiring. The development does not certify a runtime bound for a solver or concentration under conditioning on regularity or degree pruning.
* The cycle threshold is conditional on the spectral count comparison. It is not an unconditional lower bound for all algorithms. The 60-output sample is checked by direct evaluation at each of 256 inputs.

## Inventory

LOC counts every physical line, including blank lines. The first four count columns after LOC refer to written declarations and their theorem or lemma subset. The last four columns come from the imported Lean environment including generated declarations. In both groups the order is public, private, public theorems, private theorems. The umbrella contributes one public theorem. The remaining 152 public source theorems occur exactly once each in its proof.

| Module | LOC | Source pub | Source priv | Thm pub | Thm priv | Lean pub | Lean priv | Lean thm pub | Lean thm priv |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Track81 | 353 | 1 | 0 | 1 | 0 | 1 | 0 | 1 | 0 |
| Track81Applications | 92 | 6 | 0 | 6 | 0 | 6 | 3 | 6 | 3 |
| Track81Balance | 100 | 7 | 0 | 6 | 0 | 8 | 1 | 7 | 1 |
| Track81Bernstein | 147 | 17 | 0 | 5 | 0 | 50 | 3 | 17 | 3 |
| Track81Birthday | 174 | 8 | 1 | 5 | 1 | 10 | 8 | 7 | 7 |
| Track81Census | 116 | 17 | 0 | 6 | 0 | 17 | 5 | 6 | 5 |
| Track81Cross | 124 | 5 | 2 | 2 | 2 | 13 | 18 | 10 | 18 |
| Track81Cubic | 127 | 6 | 2 | 2 | 2 | 9 | 13 | 5 | 13 |
| Track81Cycles | 88 | 12 | 1 | 7 | 1 | 14 | 9 | 9 | 9 |
| Track81Decode | 139 | 10 | 3 | 6 | 3 | 27 | 21 | 23 | 21 |
| Track81DemiBit | 61 | 4 | 1 | 1 | 1 | 9 | 1 | 5 | 1 |
| Track81Dominance | 61 | 3 | 1 | 2 | 1 | 3 | 4 | 2 | 4 |
| Track81Dual | 123 | 17 | 0 | 7 | 0 | 41 | 0 | 19 | 0 |
| Track81Eleven | 57 | 6 | 12 | 2 | 12 | 6 | 27 | 2 | 27 |
| Track81Faces | 155 | 18 | 3 | 7 | 3 | 23 | 18 | 12 | 17 |
| Track81Fibers | 101 | 10 | 1 | 6 | 1 | 11 | 5 | 7 | 5 |
| Track81Forest | 110 | 4 | 4 | 3 | 4 | 16 | 4 | 5 | 4 |
| Track81Glue | 118 | 17 | 1 | 6 | 1 | 31 | 1 | 20 | 1 |
| Track81Gram | 144 | 9 | 2 | 6 | 2 | 17 | 4 | 14 | 4 |
| Track81Graph | 126 | 9 | 1 | 6 | 1 | 32 | 9 | 16 | 9 |
| Track81Heavy | 145 | 13 | 1 | 4 | 1 | 51 | 8 | 28 | 8 |
| Track81Homogeneous | 103 | 11 | 0 | 5 | 0 | 15 | 1 | 9 | 1 |
| Track81Instance | 88 | 5 | 0 | 2 | 0 | 7 | 1 | 3 | 1 |
| Track81Kikuchi | 81 | 4 | 1 | 3 | 1 | 4 | 2 | 3 | 2 |
| Track81Light | 125 | 2 | 1 | 2 | 1 | 2 | 3 | 2 | 3 |
| Track81Parity | 122 | 9 | 2 | 4 | 2 | 23 | 4 | 8 | 4 |
| Track81Pins | 141 | 9 | 2 | 4 | 2 | 14 | 6 | 9 | 6 |
| Track81Power | 142 | 8 | 5 | 5 | 5 | 10 | 5 | 7 | 5 |
| Track81Records | 129 | 18 | 0 | 4 | 0 | 38 | 4 | 7 | 4 |
| Track81Relaxation | 91 | 6 | 2 | 2 | 2 | 6 | 3 | 2 | 3 |
| Track81Sampling | 90 | 5 | 1 | 2 | 1 | 10 | 5 | 7 | 5 |
| Track81Schedule | 62 | 2 | 1 | 1 | 1 | 2 | 3 | 1 | 3 |
| Track81Signing | 126 | 1 | 2 | 1 | 2 | 1 | 8 | 1 | 8 |
| Track81Signs | 103 | 12 | 2 | 4 | 2 | 24 | 2 | 12 | 2 |
| Track81Square | 86 | 2 | 2 | 1 | 2 | 3 | 5 | 2 | 5 |
| Track81Tail | 114 | 2 | 2 | 2 | 2 | 2 | 2 | 2 | 2 |
| Track81Test | 100 | 6 | 0 | 3 | 0 | 7 | 0 | 4 | 0 |
| Track81Transport | 94 | 5 | 2 | 5 | 2 | 6 | 2 | 6 | 2 |
| Track81Variants | 92 | 7 | 2 | 4 | 2 | 10 | 9 | 7 | 9 |
| Track81Walk | 138 | 7 | 3 | 3 | 3 | 43 | 7 | 15 | 7 |
| **Total** | 4688 | 320 | 66 | 153 | 66 | 622 | 234 | 328 | 232 |

The standalone audit has 110 lines, one public entry point, five private definitions and zero source theorems. It is executed as a script. Its definitions are separate from the 40 audited modules. The Python inventory covers 158 module definitions and abbreviations and the five audit helpers, excluding `main`. Every name has a client outside its own declaration in the lexical source check. The Python check also scans its own functions using the standard library AST.

## Reproduction

Run from `rhofloor` in a prepared checkout with the pinned dependencies and the Track 73 sources available. Each Lean or Lake invocation below runs on CPU 0 with a single Lean thread and a fresh 8 GiB user scope with swap disabled. The Python verifier also sets its own CPU affinity. The complete strict run produced no diagnostic output.

```bash
set -euo pipefail
T=sketches/frontier_tracks/track81_alien11b12a_nc04_kikuchi_and_demibit_kill
F=RhoFloor/Frontier
W=(systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0 env LEAN_NUM_THREADS=1)
"${W[@]}" lake env lean --version
"${W[@]}" lake build RhoFloor.Frontier.Track81
mods=()
for file in "$F"/Track81*.lean; do
  mods+=("RhoFloor.Frontier.$(basename "$file" .lean)")
  "${W[@]}" lake env lean -DwarningAsError=true "$file"
done
"${W[@]}" lake env lean -DwarningAsError=true "$T/Audit.lean"
"${W[@]}" lake env lean -DwarningAsError=true --run "$T/Audit.lean"
"${W[@]}" lake env lean --run scripts/Axioms.lean "${mods[@]}"
taskset -c 0 python3 -W error -B "$T/verify_track81.py"
git diff --check
git diff --cached --check
```

## How the checks work

The standalone audit discovers Track 81 modules in the source directory, imports all declarations at private visibility, checks module data lengths and walks the union of the dependency closures of all public and private roots. It fails on a missing constant or an unexpected assumption and requires all three permitted assumptions to occur in the union.

For the public proof inventory it checks `thmInfo`, projection metadata and `Lean.declRangeExt.find?`. Generated proposition-valued projections are classified by metadata even when they carry a source range. Range-less theorem helpers must match the explicit compiler-name classifier. All such declarations remain roots of the dependency check. The umbrella must contain exactly one source theorem. Its type and proof are traversed together through the literal conjunction and `And.intro` constructors. Each proof must be a source theorem constant still in the set. `Meta.isDefEq` checks its inferred type against the corresponding conjunct before the name is removed. The remaining set must be empty.

The independent Python pass scans raw forbidden text before blanking comments and strings for the source inventory. It parses full-text multiline declarations with stacked attributes, multiple modifiers, and guillemet-escaped identifiers, enforces fail-closed keyword counts for `theorem`/`lemma` and `def`/`abbrev`, checks the import roster, statement references, direct proof order, three hashes, and unused definitions under declaration-order/import-DAG visibility, scope-checked unqualified calls, local-binder/named-argument/value-receiver exclusion, and receiver-typed dot-notation on declared Track 81 types (excluding structure fields and shadowed public methods). It reconstructs all NPN orbits, checks the primal and dual rows, counts annihilators, compares faces, recomputes exact integer Bernstein polygons and checks the small sample. The 60 in-memory mutations (each verified against its expected error category) cover forbidden text, a local URI, in-namespace theorem and lemma declarations (including multiline, multi-modifier, nested-attribute, escaped-identifier, extra-umbrella, and unrecognized-modifier forms), unused, attributed, escaped, recursive, cross-file private, namespace-scoped, local-binder/named-argument/tactic-keyword-shadowing, bound-receiver and value-receiver dotted (`g.budget`, `r.den`, `cubic.zip`, `univ.toList`), field-projection-colliding, and structure-field/public-method-shadowing definitions (both appended and prepended), the line limit, broken capstone and import references, an audit marker, provenance, a changed tier and a deliberately hit target.

## Frozen 11B inputs

The files under `sketches/blueprints/alien_hunter_11b` have the following SHA-256 digests. The 12A sibling worktree was used only for reading.

```text
56b60662f01a4b6a8565fe3539f91e5df9c6983f9cf992675a756ba3187e9463  ALIEN_HUNT_11B.md
8d8dce6a473c487432c8306c82d050f7caec5f57b4f95037da0b9fb6ac8f2d56  DOOR2_PROOFS_11B.md
1f8f2da5fab8eeacf15dd8dedce17a05fdb1627777af56bc12910af1cebf2aa5  probe_alien11b.py
```

## Captured program output

The blocks reproduce program stdout verbatim. Transient systemd scope identifiers are launcher messages on stderr.

### Audit.lean

```text
module public private publicThm privateThm
RhoFloor.Frontier.Track81 1 0 1 0
RhoFloor.Frontier.Track81Applications 6 3 6 3
RhoFloor.Frontier.Track81Balance 8 1 7 1
RhoFloor.Frontier.Track81Bernstein 50 3 17 3
RhoFloor.Frontier.Track81Birthday 10 8 7 7
RhoFloor.Frontier.Track81Census 17 5 6 5
RhoFloor.Frontier.Track81Cross 13 18 10 18
RhoFloor.Frontier.Track81Cubic 9 13 5 13
RhoFloor.Frontier.Track81Cycles 14 9 9 9
RhoFloor.Frontier.Track81Decode 27 21 23 21
RhoFloor.Frontier.Track81DemiBit 9 1 5 1
RhoFloor.Frontier.Track81Dominance 3 4 2 4
RhoFloor.Frontier.Track81Dual 41 0 19 0
RhoFloor.Frontier.Track81Eleven 6 27 2 27
RhoFloor.Frontier.Track81Faces 23 18 12 17
RhoFloor.Frontier.Track81Fibers 11 5 7 5
RhoFloor.Frontier.Track81Forest 16 4 5 4
RhoFloor.Frontier.Track81Glue 31 1 20 1
RhoFloor.Frontier.Track81Gram 17 4 14 4
RhoFloor.Frontier.Track81Graph 32 9 16 9
RhoFloor.Frontier.Track81Heavy 51 8 28 8
RhoFloor.Frontier.Track81Homogeneous 15 1 9 1
RhoFloor.Frontier.Track81Instance 7 1 3 1
RhoFloor.Frontier.Track81Kikuchi 4 2 3 2
RhoFloor.Frontier.Track81Light 2 3 2 3
RhoFloor.Frontier.Track81Parity 23 4 8 4
RhoFloor.Frontier.Track81Pins 14 6 9 6
RhoFloor.Frontier.Track81Power 10 5 7 5
RhoFloor.Frontier.Track81Records 38 4 7 4
RhoFloor.Frontier.Track81Relaxation 6 3 2 3
RhoFloor.Frontier.Track81Sampling 10 5 7 5
RhoFloor.Frontier.Track81Schedule 2 3 1 3
RhoFloor.Frontier.Track81Signing 1 8 1 8
RhoFloor.Frontier.Track81Signs 24 2 12 2
RhoFloor.Frontier.Track81Square 3 5 2 5
RhoFloor.Frontier.Track81Tail 2 2 2 2
RhoFloor.Frontier.Track81Test 7 0 4 0
RhoFloor.Frontier.Track81Transport 6 2 6 2
RhoFloor.Frontier.Track81Variants 10 9 7 9
RhoFloor.Frontier.Track81Walk 43 7 15 7
PASS modules=40 public=622 private=234 components=152 generated=175 capstones=1
PASS roots=856 closure=19567 assumptions=#[propext, Classical.choice, Quot.sound]
PASS exact set, isDefEq and direct proof constants 152/152
```

### scripts/Axioms.lean

```text
RhoFloor.Frontier.Track81: 1 decls checked, bad=0
RhoFloor.Frontier.Track81Applications: 9 decls checked, bad=0
RhoFloor.Frontier.Track81Balance: 9 decls checked, bad=0
RhoFloor.Frontier.Track81Bernstein: 53 decls checked, bad=0
RhoFloor.Frontier.Track81Birthday: 18 decls checked, bad=0
RhoFloor.Frontier.Track81Census: 22 decls checked, bad=0
RhoFloor.Frontier.Track81Cross: 31 decls checked, bad=0
RhoFloor.Frontier.Track81Cubic: 22 decls checked, bad=0
RhoFloor.Frontier.Track81Cycles: 23 decls checked, bad=0
RhoFloor.Frontier.Track81Decode: 48 decls checked, bad=0
RhoFloor.Frontier.Track81DemiBit: 10 decls checked, bad=0
RhoFloor.Frontier.Track81Dominance: 7 decls checked, bad=0
RhoFloor.Frontier.Track81Dual: 41 decls checked, bad=0
RhoFloor.Frontier.Track81Eleven: 33 decls checked, bad=0
RhoFloor.Frontier.Track81Faces: 41 decls checked, bad=0
RhoFloor.Frontier.Track81Fibers: 16 decls checked, bad=0
RhoFloor.Frontier.Track81Forest: 20 decls checked, bad=0
RhoFloor.Frontier.Track81Glue: 32 decls checked, bad=0
RhoFloor.Frontier.Track81Gram: 21 decls checked, bad=0
RhoFloor.Frontier.Track81Graph: 41 decls checked, bad=0
RhoFloor.Frontier.Track81Heavy: 59 decls checked, bad=0
RhoFloor.Frontier.Track81Homogeneous: 16 decls checked, bad=0
RhoFloor.Frontier.Track81Instance: 8 decls checked, bad=0
RhoFloor.Frontier.Track81Kikuchi: 6 decls checked, bad=0
RhoFloor.Frontier.Track81Light: 5 decls checked, bad=0
RhoFloor.Frontier.Track81Parity: 27 decls checked, bad=0
RhoFloor.Frontier.Track81Pins: 20 decls checked, bad=0
RhoFloor.Frontier.Track81Power: 15 decls checked, bad=0
RhoFloor.Frontier.Track81Records: 42 decls checked, bad=0
RhoFloor.Frontier.Track81Relaxation: 9 decls checked, bad=0
RhoFloor.Frontier.Track81Sampling: 15 decls checked, bad=0
RhoFloor.Frontier.Track81Schedule: 5 decls checked, bad=0
RhoFloor.Frontier.Track81Signing: 9 decls checked, bad=0
RhoFloor.Frontier.Track81Signs: 26 decls checked, bad=0
RhoFloor.Frontier.Track81Square: 8 decls checked, bad=0
RhoFloor.Frontier.Track81Tail: 4 decls checked, bad=0
RhoFloor.Frontier.Track81Test: 7 decls checked, bad=0
RhoFloor.Frontier.Track81Transport: 8 decls checked, bad=0
RhoFloor.Frontier.Track81Variants: 19 decls checked, bad=0
RhoFloor.Frontier.Track81Walk: 50 decls checked, bad=0
TOTAL: 40 modules, 856 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

### verify_track81.py

```text
PASS Core 0, Stage 1 hashes 3/3, 40 modules plus Audit, banned raw text 0
PASS 152 public theorem/lemma components plus capstone, 163 definitions and abbreviations, unused 0
PASS NPN 222/65536, covered 193/58944, survivors 29/6592, AL16 3/512, AI-one 65
PASS 41 dual records, split 18/7/4, finite survivor optima 6/5, offsets 13/15/1
PASS 464 Bernstein certificates, 1076 leaves, max 7, unique nonlinear 0x1ee1, sample hits 0/256
PASS 3520 eleven-channel certificates, 6274 leaves, max 4
PASS 60 negative controls rejected
```
