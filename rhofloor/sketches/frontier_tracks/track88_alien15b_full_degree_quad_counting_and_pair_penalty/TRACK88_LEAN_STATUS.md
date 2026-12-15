# Track 88 · Verification record

The base is `1cf30b052c7e329f43a594b2dbb6539cb89d324a` on
`explore/alien-hunter-15b-astra-williams-structured-tseitin-mq`. All tracked
changes are additions. The frozen blueprint, proof text and probe were
checked against their original SHA-256 digests.

The 31-module target built with Lean 4.36.0 and passed strict elaboration
before review. The Stage 2B changes from
`d66bf8d9a98d89522a13d4d198c543ca8ef0abcd` leave all library files,
[BRIEF.md](BRIEF.md) and [PROOF_DRAFT.md](PROOF_DRAFT.md) unchanged.
Strict audit elaboration, both kernel runs and the Python 3.14 verifier each
exited 0 with empty stderr. Their stdout is recorded below.

## Inventory

The first four numbers per row count source lines and explicit declarations.
All source theorems here are public. The 166 include the umbrella itself.
The three rightmost columns count kernel entries per module, including generated
declarations. The audit separately deduplicates the names with a hash set.
In this run 433 entries give 433 distinct kernel names. The first closure
starts at all entries. The second starts at just the capstone. Its 31,208
names include all 56 source definitions and all nine abbreviations.

| Module | LOC | def | abbrev | theorem | Public entries | Private entries | All entries |
|---|---:|---:|---:|---:|---:|---:|---:|
| Track88 | 370 | 0 | 0 | 1 | 1 | 0 | 1 |
| Track88Ball | 87 | 3 | 1 | 4 | 15 | 4 | 19 |
| Track88Block | 94 | 5 | 1 | 6 | 18 | 4 | 22 |
| Track88Combination | 92 | 0 | 0 | 5 | 7 | 4 | 11 |
| Track88Consequences | 78 | 0 | 0 | 5 | 5 | 1 | 6 |
| Track88Cuts | 107 | 2 | 0 | 4 | 9 | 2 | 11 |
| Track88Degree | 129 | 3 | 0 | 8 | 12 | 8 | 20 |
| Track88Encoding | 95 | 2 | 0 | 8 | 11 | 3 | 14 |
| Track88Endpoint | 58 | 0 | 0 | 5 | 5 | 2 | 7 |
| Track88Flats | 105 | 3 | 2 | 5 | 15 | 9 | 24 |
| Track88Graphs | 92 | 3 | 2 | 5 | 10 | 6 | 16 |
| Track88Joins | 132 | 1 | 0 | 7 | 9 | 3 | 12 |
| Track88Leaves | 99 | 2 | 0 | 8 | 18 | 4 | 22 |
| Track88Local | 107 | 1 | 0 | 5 | 7 | 5 | 12 |
| Track88Lower | 95 | 0 | 1 | 3 | 4 | 3 | 7 |
| Track88Masks | 108 | 4 | 1 | 3 | 20 | 4 | 24 |
| Track88Means | 66 | 2 | 0 | 4 | 9 | 0 | 9 |
| Track88Obstruction | 114 | 3 | 1 | 6 | 13 | 9 | 22 |
| Track88Penalty | 95 | 4 | 0 | 8 | 18 | 3 | 21 |
| Track88Rank | 126 | 5 | 0 | 3 | 15 | 5 | 20 |
| Track88Residue | 90 | 4 | 0 | 7 | 18 | 10 | 28 |
| Track88Routing | 74 | 0 | 0 | 5 | 5 | 2 | 7 |
| Track88Scores | 85 | 0 | 0 | 8 | 8 | 9 | 17 |
| Track88Sparse | 124 | 2 | 0 | 4 | 9 | 1 | 10 |
| Track88Static | 78 | 0 | 0 | 4 | 4 | 1 | 5 |
| Track88Support | 75 | 0 | 0 | 5 | 5 | 2 | 7 |
| Track88Tail | 99 | 3 | 0 | 7 | 14 | 0 | 14 |
| Track88Tensor | 78 | 3 | 0 | 5 | 11 | 1 | 12 |
| Track88Transfer | 93 | 0 | 0 | 5 | 5 | 1 | 6 |
| Track88Truncation | 109 | 1 | 0 | 4 | 6 | 2 | 8 |
| Track88Width | 81 | 0 | 0 | 9 | 9 | 10 | 19 |
| **Total** | 3235 | 56 | 9 | 166 | 315 | 118 | 433 |

## Audit and verifier coverage

The [audit](Audit.lean) has 412 lines and SHA-256
`28edfa3989c79e0fe5cbb3bda39e79d20b914cb0e98d5fefbbf076f710644604`.
The final command follows the kernel dependencies of `main` through all local
constants. All four source definitions and ten generated definitions are
reachable. Lean supplies the command keyword as the initial reference.
The check reparses the command, then consumes only whitespace and comments
from the full syntax tail to the end of the file.

The [verifier](verify_track88.py) has 1468 lines. It checks audit source
reachability from `main` independently, excluding the final command as a
source of references. It checks the guard and the end of the file before
comparing digests. The scoped Lean scan covers this package's declaration
forms and multiline binder headers. Python's symbol tables identify function
locals. The AST walk resolves reads in statement order and follows direct
calls, including aliases. This is a static inventory. It does not model
arbitrary runtime dispatch or select branches using runtime data.
The finite replays use only the standard library and leave the probe unexecuted.

In scratch copies, strict Lean, Lean with `--run` and the verifier with an
updated audit digest each rejected a trailing `private def dead : Nat := 23`,
`def trailingDead := 1` and `#eval 1`. Moving the unused private definition
before the guard failed reachability in all three runs. Nested comments at
EOF passed all three. Independent source probes rejected 17 Python mutations
and 22 multiline binder mutations in each of the library and audit contexts.
Five Python and 22 Lean positive probes passed.

## Reproduction

Run this Bash block in the specified worktree. The log directory is ignored
by Git. Redirection takes place inside each scope so the four stdout files
can be compared byte for byte. The signature listing in [BRIEF.md](BRIEF.md)
and the per-module blocks in [PROOF_DRAFT.md](PROOF_DRAFT.md) contain the same
sequence. The closed `small_correction` statement uses a plain `#check` because
the explicit application printer reaches the recursion limit on that term.

```bash
cd /home/futurepaul/dev/bitcoinmath-wt-alien15b/rhofloor
mkdir -p .lake/t88
set -euo pipefail
export LC_ALL=C.UTF-8
p=sketches/frontier_tracks/track88_alien15b_full_degree_quad_counting_and_pair_penalty
w=(systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1)
"${w[@]}" lake build RhoFloor.Frontier.Track88 >.lake/t88/finalbuild
"${w[@]}" lake env printenv LEAN_PATH >.lake/t88/path
export LEAN_PATH="$(cat .lake/t88/path)"
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
capture() {
  local stem="$1"
  shift
  "${w[@]}" bash -c 'stem="$1"; shift; exec lean "$@" >".lake/t88/$stem.out" 2>".lake/t88/$stem.err"' _ "$stem" "${strict[@]}" "$@"
  test ! -s ".lake/t88/$stem.err"
}
mods=()
for src in RhoFloor/Frontier/Track88*.lean; do
  echo "$src"
  capture check "$src"
  test ! -s .lake/t88/check.out
  name=${src%.lean}
  mods+=("${name//\//.}")
done
capture strict "$p/Audit.lean"
capture audit --run "$p/Audit.lean"
capture axioms --run scripts/Axioms.lean "${mods[@]}"
{
  echo 'import RhoFloor.Frontier.Track88'
  echo 'set_option format.width 105'
  echo 'set_option pp.deepTerms true'
  sed -n 's/^    (type_of% @\([[:alnum:]_]*\)).*/#check @RhoFloor.Track88.\1/p' RhoFloor/Frontier/Track88.lean |
    sed 's/@RhoFloor.Track88.small_correction/RhoFloor.Track88.small_correction/'
} >.lake/t88/Types.lean
capture types .lake/t88/Types.lean
taskset -c 1 python3 -W error -B "$p/verify_track88.py" >.lake/t88/verify.out 2>.lake/t88/verify.err
test ! -s .lake/t88/verify.err
sha256sum sketches/blueprints/alien_hunter_15b/{ALIEN_HUNT_15B.md,STRUCTURED_TSEITIN_PROOFS_15B.md,probe_alien15b.py}
git diff --check 1cf30b052c7e329f43a594b2dbb6539cb89d324a
```

## Strict `Audit.lean` elaboration stdout

```text
PASS main reaches 14/14 audit definitions (4 source)
```

## `Audit.lean` with `--run` stdout

```text
PASS main reaches 14/14 audit definitions (4 source)
RhoFloor.Frontier.Track88Degree 12 public 8 private 20 total
RhoFloor.Frontier.Track88Rank 15 public 5 private 20 total
RhoFloor.Frontier.Track88Local 7 public 5 private 12 total
RhoFloor.Frontier.Track88Ball 15 public 4 private 19 total
RhoFloor.Frontier.Track88Tail 14 public 0 private 14 total
RhoFloor.Frontier.Track88Block 18 public 4 private 22 total
RhoFloor.Frontier.Track88Joins 9 public 3 private 12 total
RhoFloor.Frontier.Track88Combination 7 public 4 private 11 total
RhoFloor.Frontier.Track88Width 9 public 10 private 19 total
RhoFloor.Frontier.Track88Consequences 5 public 1 private 6 total
RhoFloor.Frontier.Track88Cuts 9 public 2 private 11 total
RhoFloor.Frontier.Track88Leaves 18 public 4 private 22 total
RhoFloor.Frontier.Track88Encoding 11 public 3 private 14 total
RhoFloor.Frontier.Track88Truncation 6 public 2 private 8 total
RhoFloor.Frontier.Track88Tensor 11 public 1 private 12 total
RhoFloor.Frontier.Track88Endpoint 5 public 2 private 7 total
RhoFloor.Frontier.Track88Flats 15 public 9 private 24 total
RhoFloor.Frontier.Track88Graphs 10 public 6 private 16 total
RhoFloor.Frontier.Track88Lower 4 public 3 private 7 total
RhoFloor.Frontier.Track88Obstruction 13 public 9 private 22 total
RhoFloor.Frontier.Track88Masks 20 public 4 private 24 total
RhoFloor.Frontier.Track88Penalty 18 public 3 private 21 total
RhoFloor.Frontier.Track88Transfer 5 public 1 private 6 total
RhoFloor.Frontier.Track88Means 9 public 0 private 9 total
RhoFloor.Frontier.Track88Residue 18 public 10 private 28 total
RhoFloor.Frontier.Track88Static 4 public 1 private 5 total
RhoFloor.Frontier.Track88Routing 5 public 2 private 7 total
RhoFloor.Frontier.Track88Scores 8 public 9 private 17 total
RhoFloor.Frontier.Track88Sparse 9 public 1 private 10 total
RhoFloor.Frontier.Track88Support 5 public 2 private 7 total
RhoFloor.Frontier.Track88 1 public 0 private 1 total
PASS 31 modules 433 module entries 315 public 118 private
PASS completeness 165 component source theorems + 1 capstone = 166, 75 generated helpers
PASS 433 distinct kernel names
Closure 31254 constants, assumptions #[propext, Classical.choice, Quot.sound]
Closure 31208 constants, assumptions #[propext, Classical.choice, Quot.sound]
PASS capstone reaches 65/65 source definitions and abbreviations
PASS isDefEq and proof constants 165/165
```

## `scripts/Axioms.lean` stdout

```text
RhoFloor.Frontier.Track88: 1 decls checked, bad=0
RhoFloor.Frontier.Track88Ball: 19 decls checked, bad=0
RhoFloor.Frontier.Track88Block: 22 decls checked, bad=0
RhoFloor.Frontier.Track88Combination: 11 decls checked, bad=0
RhoFloor.Frontier.Track88Consequences: 6 decls checked, bad=0
RhoFloor.Frontier.Track88Cuts: 11 decls checked, bad=0
RhoFloor.Frontier.Track88Degree: 20 decls checked, bad=0
RhoFloor.Frontier.Track88Encoding: 14 decls checked, bad=0
RhoFloor.Frontier.Track88Endpoint: 7 decls checked, bad=0
RhoFloor.Frontier.Track88Flats: 24 decls checked, bad=0
RhoFloor.Frontier.Track88Graphs: 16 decls checked, bad=0
RhoFloor.Frontier.Track88Joins: 12 decls checked, bad=0
RhoFloor.Frontier.Track88Leaves: 22 decls checked, bad=0
RhoFloor.Frontier.Track88Local: 12 decls checked, bad=0
RhoFloor.Frontier.Track88Lower: 7 decls checked, bad=0
RhoFloor.Frontier.Track88Masks: 24 decls checked, bad=0
RhoFloor.Frontier.Track88Means: 9 decls checked, bad=0
RhoFloor.Frontier.Track88Obstruction: 22 decls checked, bad=0
RhoFloor.Frontier.Track88Penalty: 21 decls checked, bad=0
RhoFloor.Frontier.Track88Rank: 20 decls checked, bad=0
RhoFloor.Frontier.Track88Residue: 28 decls checked, bad=0
RhoFloor.Frontier.Track88Routing: 7 decls checked, bad=0
RhoFloor.Frontier.Track88Scores: 17 decls checked, bad=0
RhoFloor.Frontier.Track88Sparse: 10 decls checked, bad=0
RhoFloor.Frontier.Track88Static: 5 decls checked, bad=0
RhoFloor.Frontier.Track88Support: 7 decls checked, bad=0
RhoFloor.Frontier.Track88Tail: 14 decls checked, bad=0
RhoFloor.Frontier.Track88Tensor: 12 decls checked, bad=0
RhoFloor.Frontier.Track88Transfer: 6 decls checked, bad=0
RhoFloor.Frontier.Track88Truncation: 8 decls checked, bad=0
RhoFloor.Frontier.Track88Width: 19 decls checked, bad=0
TOTAL: 31 modules, 433 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

## `verify_track88.py` stdout

```text
PASS 3 frozen hashes, 31 modules, source and audit seals
PASS source inventory {'abbrev': 9, 'def': 56, 'theorem': 166}
PASS 165 exact capstone leaves, 69 reachable Python functions
PASS 246 category-checked negative controls {'audit': 22, 'audit drift': 1, 'coverage': 14, 'frozen': 3, 'imports': 2, 'inventory': 2, 'length': 1, 'python': 48, 'source drift': 1, 'syntax': 6, 'token': 10, 'umbrella': 1, 'unused': 134, 'uri': 1}
PASS 120 quadratic pivots, F256 joins, 102 bits, projected OR 3577, split 524799, triangle 198
PASS 75-bit correction, 512 toy coefficients, 350 masks, MOD3/MOD4, majority ranks and density
PASS 15 helper sweeps, flats, tax, encoding, MQ graphs, 276 Boolean tops, projections, 16 penalties
```
