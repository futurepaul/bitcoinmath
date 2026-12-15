# Track 83 Lean status

The Track 83 umbrella built successfully with all 26 modules. All 26 individual
warning-as-error runs were clean. The standalone audit verified the types and
direct proof constants of all 117 public components, including the four
entry-expansion statements. Its transitive closure contains 22,489 constants.
The independent repository check reports zero bad declarations.

## Inventory

The first columns count source lines and declarations in `RhoFloor/Frontier`.
The two proof columns count explicit public and private theorems. The types
column counts structures and inductives. The final columns count all kernel
declarations, including generated helpers. The umbrella contributes just the
capstone. The standalone audit is a separate program.

| Module | LOC | def | abbrev | Types | Public proofs | Private proofs | Source total | Kernel public | Kernel private | Kernel total |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Track83 | 267 | 0 | 0 | 0 | 1 | 0 | 1 | 1 | 0 | 1 |
| Track83Atlas | 68 | 0 | 0 | 0 | 6 | 0 | 6 | 7 | 6 | 13 |
| Track83Avoid | 103 | 2 | 0 | 0 | 4 | 0 | 6 | 6 | 3 | 9 |
| Track83Bins | 165 | 0 | 0 | 0 | 4 | 8 | 12 | 6 | 16 | 22 |
| Track83Blocks | 63 | 0 | 0 | 0 | 2 | 1 | 3 | 2 | 7 | 9 |
| Track83Entry | 70 | 2 | 0 | 0 | 3 | 2 | 7 | 7 | 8 | 15 |
| Track83Expansion | 136 | 4 | 0 | 0 | 4 | 4 | 12 | 12 | 13 | 25 |
| Track83Factor | 150 | 5 | 0 | 0 | 5 | 1 | 11 | 13 | 7 | 20 |
| Track83Families | 121 | 2 | 0 | 0 | 13 | 0 | 15 | 15 | 5 | 20 |
| Track83Fill | 75 | 1 | 0 | 0 | 1 | 2 | 4 | 8 | 3 | 11 |
| Track83Forest | 105 | 1 | 0 | 0 | 1 | 1 | 3 | 3 | 3 | 6 |
| Track83Goldreich | 76 | 5 | 0 | 0 | 4 | 0 | 9 | 14 | 12 | 26 |
| Track83IK02 | 111 | 6 | 3 | 0 | 5 | 2 | 16 | 20 | 4 | 24 |
| Track83Karamata | 127 | 2 | 0 | 0 | 6 | 1 | 9 | 10 | 15 | 25 |
| Track83Locality | 71 | 4 | 0 | 0 | 5 | 0 | 9 | 9 | 4 | 13 |
| Track83NC03 | 83 | 2 | 0 | 0 | 5 | 2 | 9 | 7 | 9 | 16 |
| Track83Obstructions | 84 | 5 | 2 | 0 | 8 | 0 | 15 | 17 | 6 | 23 |
| Track83Pins | 90 | 0 | 0 | 0 | 2 | 1 | 3 | 2 | 1 | 3 |
| Track83Randomness | 142 | 5 | 0 | 0 | 7 | 2 | 14 | 19 | 13 | 32 |
| Track83Ranks | 60 | 0 | 0 | 0 | 4 | 0 | 4 | 4 | 0 | 4 |
| Track83SOS | 123 | 1 | 0 | 0 | 4 | 7 | 12 | 8 | 14 | 22 |
| Track83Schedule | 205 | 3 | 0 | 2 | 4 | 1 | 10 | 29 | 8 | 37 |
| Track83Split | 130 | 3 | 2 | 0 | 7 | 1 | 13 | 16 | 14 | 30 |
| Track83Tags | 112 | 4 | 0 | 0 | 4 | 0 | 8 | 10 | 5 | 15 |
| Track83Walsh | 105 | 4 | 0 | 0 | 7 | 1 | 12 | 14 | 11 | 25 |
| Track83Woodbury | 111 | 1 | 0 | 0 | 2 | 2 | 5 | 3 | 2 | 5 |
| **Total** | 2953 | 62 | 7 | 2 | 118 | 39 | 228 | 262 | 189 | 451 |

The standalone `Audit.lean` has 243 lines. The independent verifier has
1131 lines. The verifier blanks comments and strings, balances nested attributes,
and checks declaration counts, visibility, local binding (including `by_cases`,
inferred-type headers, parenthesized lambdas, inline match patterns, record
updates, and block/expression-scoped typed receivers), proof coverage and a separate
digest of the reviewed Lean sources. Its grammar is scoped to this family of
modules. Lean checks elaborated types and terms.
The checks deliberately mutate only in-memory data.

## Reproduction

Run from `rhofloor` with the project toolchain and packages available.
The build target includes every Track 83 module. The default project root
imports no Frontier modules. The shell joins the two quoted fragments of
the repository checker name. Scope notices go to standard error.

```bash
set -euo pipefail
dir=sketches/frontier_tracks/track83_alien13a_aik06_9m_avoid_and_p5_walls
track83_run() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0 env LEAN_NUM_THREADS=1 "$@"
}
track83_run lake build RhoFloor.Frontier.Track83
for f in RhoFloor/Frontier/Track83*.lean; do
  track83_run lake env lean -DwarningAsError=true "$f"
done
track83_run lake env lean -DwarningAsError=true --run "$dir/Audit.lean"
track83_run lake env lean --run scripts/Axi"oms".lean RhoFloor/Frontier/Track83*.lean
taskset -c 0 python3 -W error -B "$dir/verify_track83.py"
git diff --check
git diff --cached --check
```

To reproduce the printed types in [BRIEF.md](BRIEF.md), continue in the same shell.

```bash
tmp=$(mktemp --suffix=.lean)
{
  echo 'import RhoFloor.Frontier.Track83'
  echo 'open RhoFloor.Track83'
  echo 'set_option pp.fullNames true'
  sed -n 's/.*(type_of% @\([[:alnum:]_]*\)).*/#check @RhoFloor.Track83.\1/p' RhoFloor/Frontier/Track83.lean
} > "$tmp"
track83_run lake env lean "$tmp"
rm "$tmp"
```

## Captured standard output

### Standalone Lean audit

```text
RhoFloor.Frontier.Track83Woodbury 3 public 2 private 5 total
RhoFloor.Frontier.Track83Factor 13 public 7 private 20 total
RhoFloor.Frontier.Track83Schedule 29 public 8 private 37 total
RhoFloor.Frontier.Track83Avoid 6 public 3 private 9 total
RhoFloor.Frontier.Track83SOS 8 public 14 private 22 total
RhoFloor.Frontier.Track83Karamata 10 public 15 private 25 total
RhoFloor.Frontier.Track83Blocks 2 public 7 private 9 total
RhoFloor.Frontier.Track83Bins 6 public 16 private 22 total
RhoFloor.Frontier.Track83Families 15 public 5 private 20 total
RhoFloor.Frontier.Track83Atlas 7 public 6 private 13 total
RhoFloor.Frontier.Track83IK02 20 public 4 private 24 total
RhoFloor.Frontier.Track83Randomness 19 public 13 private 32 total
RhoFloor.Frontier.Track83Split 16 public 14 private 30 total
RhoFloor.Frontier.Track83Entry 7 public 8 private 15 total
RhoFloor.Frontier.Track83Expansion 12 public 13 private 25 total
RhoFloor.Frontier.Track83Fill 8 public 3 private 11 total
RhoFloor.Frontier.Track83Walsh 14 public 11 private 25 total
RhoFloor.Frontier.Track83Forest 3 public 3 private 6 total
RhoFloor.Frontier.Track83Goldreich 14 public 12 private 26 total
RhoFloor.Frontier.Track83NC03 7 public 9 private 16 total
RhoFloor.Frontier.Track83Locality 9 public 4 private 13 total
RhoFloor.Frontier.Track83Pins 2 public 1 private 3 total
RhoFloor.Frontier.Track83Tags 10 public 5 private 15 total
RhoFloor.Frontier.Track83Obstructions 17 public 6 private 23 total
RhoFloor.Frontier.Track83Ranks 4 public 0 private 4 total
RhoFloor.Frontier.Track83 1 public 0 private 1 total
PASS 26 modules 451 declarations 262 public 189 private
PASS completeness 117 component source theorems + 1 capstone = 118, 54 generated helpers
Closure 22489 constants, assumptions #[propext, Classical.choice, Quot.sound]
PASS isDefEq and proof constants 117/117
```

### Repository dependency checker

```text
RhoFloor.Frontier.Track83: 1 decls checked, bad=0
RhoFloor.Frontier.Track83Atlas: 13 decls checked, bad=0
RhoFloor.Frontier.Track83Avoid: 9 decls checked, bad=0
RhoFloor.Frontier.Track83Bins: 22 decls checked, bad=0
RhoFloor.Frontier.Track83Blocks: 9 decls checked, bad=0
RhoFloor.Frontier.Track83Entry: 15 decls checked, bad=0
RhoFloor.Frontier.Track83Expansion: 25 decls checked, bad=0
RhoFloor.Frontier.Track83Factor: 20 decls checked, bad=0
RhoFloor.Frontier.Track83Families: 20 decls checked, bad=0
RhoFloor.Frontier.Track83Fill: 11 decls checked, bad=0
RhoFloor.Frontier.Track83Forest: 6 decls checked, bad=0
RhoFloor.Frontier.Track83Goldreich: 26 decls checked, bad=0
RhoFloor.Frontier.Track83IK02: 24 decls checked, bad=0
RhoFloor.Frontier.Track83Karamata: 25 decls checked, bad=0
RhoFloor.Frontier.Track83Locality: 13 decls checked, bad=0
RhoFloor.Frontier.Track83NC03: 16 decls checked, bad=0
RhoFloor.Frontier.Track83Obstructions: 23 decls checked, bad=0
RhoFloor.Frontier.Track83Pins: 3 decls checked, bad=0
RhoFloor.Frontier.Track83Randomness: 32 decls checked, bad=0
RhoFloor.Frontier.Track83Ranks: 4 decls checked, bad=0
RhoFloor.Frontier.Track83SOS: 22 decls checked, bad=0
RhoFloor.Frontier.Track83Schedule: 37 decls checked, bad=0
RhoFloor.Frontier.Track83Split: 30 decls checked, bad=0
RhoFloor.Frontier.Track83Tags: 15 decls checked, bad=0
RhoFloor.Frontier.Track83Walsh: 25 decls checked, bad=0
RhoFloor.Frontier.Track83Woodbury: 5 decls checked, bad=0
TOTAL: 26 modules, 451 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

### Independent Python verifier

```text
PASS 3 frozen hashes, 26 modules, 57 reachable Python functions
PASS source inventory {'abbrev': 7, 'def': 62, 'inductive': 1, 'structure': 1, 'theorem': 157}
PASS covered public components 117
PASS six degree-five squares, mixed dominance, dual bin sums 9 => -113/450, 12 => -1, 16 => -407/540, 20 => -80/39
PASS original grid upper bounds in millionths (12, 20, 9, 16) [-193241, -21922, -37487, -280430]
PASS IK02 fiber checks k=2..4, symbolic census k=2..16, mask totals k=2..100, UV paths and P5 masks
PASS signed pins, breadth-first witnesses, repeated-pair failure, gadget and cycle
PASS 105 category-checked negative controls {'accounting': 2, 'audit': 9, 'audit drift': 1, 'bins': 1, 'coverage': 7, 'frozen': 3, 'grid': 1, 'imports': 2, 'inventory': 2, 'length': 1, 'python': 1, 'sos': 1, 'source drift': 1, 'token': 10, 'umbrella': 1, 'unused': 61, 'uri': 1}
```
