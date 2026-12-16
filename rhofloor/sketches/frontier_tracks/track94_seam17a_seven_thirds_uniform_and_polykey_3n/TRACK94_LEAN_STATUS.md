# Track 94 · Lean verification record

Stage 2B revises `03a7f4320894eb5f66e68e7d8147b02ebdef6cde` on
`explore/seam-17a-blind-perm-toward-3n-and-beyond`. All 28 library modules
and both Stage 1 files remain unchanged. The targeted build, strict checks,
foundation audit, frozen probe and independent replays passed.

Both strict elaboration and `--run` compare fresh Lean output for all 115
component types byte for byte with the [brief](BRIEF.md). The brief names the
[capstone](../../../RhoFloor/Frontier/Track94.lean) and gives its leaves in
order. The [audit](Audit.lean) checks each conjunct against the corresponding
kernel type, including binder names and annotations, then checks definitional
equality and the direct proof constant. It checks reachability for definitions
and opaque declarations in the library and in the audit itself. The strict
command runs the private import in a child process to release its memory
before `--run` repeats the check. This accounts for the two reports in that run.

The [verifier](verify_track94.py) pins individual SHA-256 digests for the
library modules, audit, brief, [proof draft](PROOF_DRAFT.md), Stage 1 inputs
and this record. Its source inventory is a static check of the patterns used
here. The kernel dependency traversal checks the compiled Lean declarations.
The proof draft covers the remaining paper arguments, including asymptotics,
uniform table search and the matching statistics for the specified key generator.

## Reproduction

Run the following Bash commands from the worktree root. The code uses the
Python standard library and requires Python 3.12 or later for the inventory
fixtures. Each process inherits the resource limits of its wrapper. The scratch
directory holds the mutation copies and logs. The library tests rebuild the
changed module and the umbrella there, with the scratch imports first.

Each block records the captured stdout, its byte count and its SHA-256 digest,
including the final newline when present. An empty block has zero bytes.
Systemd scope names go to stderr. The rejection drivers check the diagnostics
before printing summaries. A cold build can print additional progress lines.

```bash
cd rhofloor
set -euo pipefail
export LC_ALL=C
export T=sketches/frontier_tracks/track94_seam17a_seven_thirds_uniform_and_polykey_3n
D=$(mktemp -d /tmp/track94-XXXXXXXX)
export D
trap 'rm -rf -- "$D"' EXIT
w=(systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 2 env LEAN_NUM_THREADS=1)
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
cat > "$D/base.sh" <<'SH'
set -euo pipefail
export LC_ALL=C
lean --version > "$D/version.out"
python3 -W error -B --version > "$D/pyversion.out"
sha256sum sketches/blueprints/seam_17a_blind_perm_3n/{SEAM_REPORT.md,probe_seam17a.py} > "$D/frozen.out"
python3 -W error -B sketches/blueprints/seam_17a_blind_perm_3n/probe_seam17a.py > "$D/probe.out"
{
  printf 'import RhoFloor.Frontier.Track94\n'
  sed -nE 's/^theorem ([a-zA-Z0-9_]+).*/#check @RhoFloor.Track94.\1/p' RhoFloor/Frontier/Track94?*.lean
} > "$D/Types94.lean"
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
: > "$D/modules.out"
mods=()
for f in RhoFloor/Frontier/Track94*.lean; do
  lean "${strict[@]}" "$f" >> "$D/modules.out"
  mod=${f%.lean}
  mods+=("${mod//\//.}")
done
lean "${strict[@]}" --run scripts/Axioms.lean "${mods[@]}" > "$D/foundations.out"
lean "${strict[@]}" "$D/Types94.lean" > "$D/types.out"
SH
cat > "$D/audit.sh" <<'SH'
set -euo pipefail
export LC_ALL=C
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
lean "${strict[@]}" "$T/Audit.lean" > "$D/strict.out"
lean "${strict[@]}" --run "$T/Audit.lean" > "$D/audit.out"
SH
cat > "$D/negative.sh" <<'SH'
set -euo pipefail
p=$1
shift
for mode in strict run; do
  flags=()
  if [[ $mode == run ]]; then flags=(--run); fi
  for tail in 'def trailingDead := 1' 'private def dead : Nat := 23' '#eval 1'; do
    cat "$p/Audit.lean" > "$D/Tail.lean"
    printf '\n%s\n' "$tail" >> "$D/Tail.lean"
    if lean "$@" "${flags[@]}" "$D/Tail.lean" >"$D/rejection" 2>&1; then exit 1; fi
    grep -q 'Trailing code after final audit command' "$D/rejection"
  done
  sed '/^run_cmd do/i private def dead : Nat := 23' "$p/Audit.lean" > "$D/Tail.lean"
  if lean "$@" "${flags[@]}" "$D/Tail.lean" >"$D/rejection" 2>&1; then exit 1; fi
  grep -q 'Unreachable audit definition' "$D/rejection"
  sed '/^run_cmd do/i private opaque dead : Nat := 23' "$p/Audit.lean" > "$D/Tail.lean"
  if lean "$@" "${flags[@]}" "$D/Tail.lean" >"$D/rejection" 2>&1; then exit 1; fi
  grep -q 'Unreachable audit definition' "$D/rejection"
  echo "PASS $mode rejected three trailing commands and unreachable def and opaque"
done
SH
cat > "$D/mutations.sh" <<'SH'
set -euo pipefail
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
for mutation in signature opaque; do
  root="$D/$mutation"
  mkdir -p "$root"
  cp -as "$PWD/.lake/build/lib/lean/RhoFloor" "$root/"
  (
    export LEAN_PATH="$root:$LEAN_PATH"
    for stem in Track94Uniform Track94; do
      base=RhoFloor/Frontier/$stem
      find "$root/RhoFloor/Frontier" -type l -name "$stem.*" -delete
      if [[ $stem == Track94Uniform && $mutation == signature ]]; then
        sed 's/theorem actual_uniform_bound /theorem actual_uniform_bound (_absurd : False) /' "$base.lean" > "$root/$base.lean"
      elif [[ $stem == Track94Uniform ]]; then
        sed '/^theorem actual_uniform_bound /i private opaque dead : Nat := 23' "$base.lean" > "$root/$base.lean"
      else
        cp "$base.lean" "$root/$base.lean"
      fi
      lean "${strict[@]}" -R "$root" -o "$root/$base.olean" "$root/$base.lean"
    done
    for mode in strict run; do
      flags=()
      if [[ $mode == run ]]; then flags=(--run); fi
      log="$root/$mode.log"
      if lean "${strict[@]}" "${flags[@]}" "$T/Audit.lean" > "$log" 2>&1; then exit 1; fi
      if [[ $mutation == signature ]]; then
        grep -q 'Kernel signature transcript differs from BRIEF.md' "$log"
      else
        grep -Eq 'Unexpected source definition .*dead|Unreachable kernel definition .*dead' "$log"
      fi
      echo "PASS $mode rejected library $mutation mutation"
    done
  )
done
SH
cat > "$D/files.sh" <<'SH'
set -euo pipefail
copy="$D/files"
front=RhoFloor/Frontier
blue=sketches/blueprints/seam_17a_blind_perm_3n
mkdir -p "$copy/$T" "$copy/$front" "$copy/$blue"
cp "$T"/* "$copy/$T/"
cp "$front"/Track94*.lean "$copy/$front/"
cp "$blue"/{probe_seam17a.py,SEAM_REPORT.md} "$copy/$blue/"
check_rejection() {
  if python3 -W error -B "$copy/$T/verify_track94.py" > "$D/rejection" 2>&1; then exit 1; fi
  grep -Fq "Failure: $1" "$D/rejection"
  echo "PASS verifier rejected $2"
}
for doc in BRIEF.md PROOF_DRAFT.md; do
  sed '0,/7\/3/s//8\/3/' "$T/$doc" > "$copy/$T/$doc"
  check_rejection "document drift — $doc" "$doc prose mutation"
  cp "$T/$doc" "$copy/$T/$doc"
done
sed '/^run_cmd do/i private opaque dead : Nat := 23' "$T/Audit.lean" > "$copy/$T/Audit.lean"
check_rejection "unused — ['dead']" "audit opaque mutation"
cp "$T/Audit.lean" "$copy/$T/Audit.lean"
src="$front/Track94Uniform.lean"
sed '/^theorem actual_uniform_bound /i private opaque dead : Nat := 23' "$src" > "$copy/$src"
check_rejection "unused — ['RhoFloor.Track94.dead']" "library opaque mutation"
SH
"${w[@]}" lake build RhoFloor.Frontier.Track94 > "$D/build.out"
"${w[@]}" lake env bash "$D/base.sh"
"${w[@]}" lake env bash "$D/audit.sh"
"${w[@]}" lake env bash "$D/negative.sh" "$T" "${strict[@]}" > "$D/negative.out"
"${w[@]}" lake env bash "$D/mutations.sh" > "$D/library.out"
"${w[@]}" bash "$D/files.sh" > "$D/files.out"
"${w[@]}" python3 -W error -B "$T/verify_track94.py" > "$D/python.out"
git diff --check > "$D/diff.out"
git diff --cached --check > "$D/staged.out"
sha256sum "$D"/*.out
```

## Lean version

`version.out` · 106 bytes · SHA-256 `01f8629898949bce2261924a9749745e5434241a5957e710f418ad7aff6dc7a2`

```text
Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
```

## Python version

`pyversion.out` · 15 bytes · SHA-256 `8fca179ec6689be606a9386237f2c3b771c5880c0739f1be0fcf982b6ea8c631`

```text
Python 3.14.10
```

## Frozen Stage 1 hashes

`frozen.out` · 250 bytes · SHA-256 `452cf470b55b73dc5d796ef49e8a670416e7a179fd038c49b7459621ecec1eb4`

```text
717b6d6aa45bc4c47d8dbc64b5dda263852014f110e64b8d48b59c6b560cc17d  sketches/blueprints/seam_17a_blind_perm_3n/SEAM_REPORT.md
6baba54ac27b530a95640e633896f5015b402b0fd2c1d8b20945f40b9fe7c162  sketches/blueprints/seam_17a_blind_perm_3n/probe_seam17a.py
```

## Frozen Stage 1 replay

`probe.out` · 481 bytes · SHA-256 `84c4b03b8a82a715605755d00a0db83401e802cd06d1260cdd81fb57a1b0be44`

```text
referee 2.26643 distinct radius 0.3667675650648693 E envelope 0.5755624675464011 optimal rate in 2.2664361339256 2.266436133926
interpolation ceilings 2.584962500721156 2.5458156095613 uniform limit 2.3333333333333335
sample subsets 255 four draws by affine rank {0: 8, 1: 392, 2: 2352, 3: 1344}
local grades {2: 6, 3: 20, 5: 6} tensor ranks [(4, 36), (5, 276), (6, 676)]
adaptive hybrids 15 charged 3 changed 3
two-word mixing ratio 45/64 orientation laws 256 max proper bias 3/8
```

## Targeted build

`build.out` · 43 bytes · SHA-256 `38e64668a9581274088ed16ac79fd36066fe5691328bef306fd824881bb83506`

```text
Build completed successfully (18423 jobs).
```

## Strict library elaboration

`modules.out` · 0 bytes · SHA-256 `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`

```text
```

## Strict audit elaboration

`strict.out` · 2303 bytes · SHA-256 `70df55fb1de6e0bd9ada0ea1cebb8de97d51ced2b887460613a302c8dccaa770`

```text
PASS 115 exact component signatures from BRIEF.md
RhoFloor.Frontier.Track94Logs 5 public 9 private 14 total
RhoFloor.Frontier.Track94Entropy 6 public 9 private 15 total
RhoFloor.Frontier.Track94Ceilings 7 public 1 private 8 total
RhoFloor.Frontier.Track94Geometry 1 public 6 private 7 total
RhoFloor.Frontier.Track94Chain 5 public 3 private 8 total
RhoFloor.Frontier.Track94Dual 12 public 10 private 22 total
RhoFloor.Frontier.Track94Charts 6 public 0 private 6 total
RhoFloor.Frontier.Track94Dimension 3 public 1 private 4 total
RhoFloor.Frontier.Track94Hybrid 6 public 3 private 9 total
RhoFloor.Frontier.Track94Example 7 public 2 private 9 total
RhoFloor.Frontier.Track94Feistel 16 public 5 private 21 total
RhoFloor.Frontier.Track94Orientation 10 public 3 private 13 total
RhoFloor.Frontier.Track94Fourier 4 public 2 private 6 total
RhoFloor.Frontier.Track94Global 10 public 7 private 17 total
RhoFloor.Frontier.Track94Keys 8 public 5 private 13 total
RhoFloor.Frontier.Track94Matching 6 public 1 private 7 total
RhoFloor.Frontier.Track94Rates 3 public 4 private 7 total
RhoFloor.Frontier.Track94Masks 6 public 3 private 9 total
RhoFloor.Frontier.Track94Involution 13 public 7 private 20 total
RhoFloor.Frontier.Track94Moments 3 public 3 private 6 total
RhoFloor.Frontier.Track94Sampling 6 public 5 private 11 total
RhoFloor.Frontier.Track94Simplex 8 public 5 private 13 total
RhoFloor.Frontier.Track94Tower 7 public 1 private 8 total
RhoFloor.Frontier.Track94Transcript 3 public 0 private 3 total
RhoFloor.Frontier.Track94Uniform 4 public 3 private 7 total
RhoFloor.Frontier.Track94Volume 3 public 3 private 6 total
RhoFloor.Frontier.Track94Witness 11 public 4 private 15 total
RhoFloor.Frontier.Track94 1 public 0 private 1 total
PASS 28 modules 285 module entries 180 public 105 private
PASS completeness 115 component source theorems + 1 capstone = 116, 26 generated helpers
PASS 285 distinct kernel names
Closure 44993 constants, assumptions #[propext, Classical.choice, Quot.sound]
Closure 44967 constants, assumptions #[propext, Classical.choice, Quot.sound]
PASS capstone reaches all 38 kernel definitions
PASS capstone reaches 38/38 source definitions and abbreviations
PASS exact capstone conjuncts, isDefEq and proof constants 115/115
PASS main reaches 19/19 audit definitions (5 source)
```

## Audit run at trust level zero

`audit.out` · 4553 bytes · SHA-256 `65d1312899d71dbcee3c79f36342bc7f507107475f239c366c508dd20123538f`

```text
PASS 115 exact component signatures from BRIEF.md
RhoFloor.Frontier.Track94Logs 5 public 9 private 14 total
RhoFloor.Frontier.Track94Entropy 6 public 9 private 15 total
RhoFloor.Frontier.Track94Ceilings 7 public 1 private 8 total
RhoFloor.Frontier.Track94Geometry 1 public 6 private 7 total
RhoFloor.Frontier.Track94Chain 5 public 3 private 8 total
RhoFloor.Frontier.Track94Dual 12 public 10 private 22 total
RhoFloor.Frontier.Track94Charts 6 public 0 private 6 total
RhoFloor.Frontier.Track94Dimension 3 public 1 private 4 total
RhoFloor.Frontier.Track94Hybrid 6 public 3 private 9 total
RhoFloor.Frontier.Track94Example 7 public 2 private 9 total
RhoFloor.Frontier.Track94Feistel 16 public 5 private 21 total
RhoFloor.Frontier.Track94Orientation 10 public 3 private 13 total
RhoFloor.Frontier.Track94Fourier 4 public 2 private 6 total
RhoFloor.Frontier.Track94Global 10 public 7 private 17 total
RhoFloor.Frontier.Track94Keys 8 public 5 private 13 total
RhoFloor.Frontier.Track94Matching 6 public 1 private 7 total
RhoFloor.Frontier.Track94Rates 3 public 4 private 7 total
RhoFloor.Frontier.Track94Masks 6 public 3 private 9 total
RhoFloor.Frontier.Track94Involution 13 public 7 private 20 total
RhoFloor.Frontier.Track94Moments 3 public 3 private 6 total
RhoFloor.Frontier.Track94Sampling 6 public 5 private 11 total
RhoFloor.Frontier.Track94Simplex 8 public 5 private 13 total
RhoFloor.Frontier.Track94Tower 7 public 1 private 8 total
RhoFloor.Frontier.Track94Transcript 3 public 0 private 3 total
RhoFloor.Frontier.Track94Uniform 4 public 3 private 7 total
RhoFloor.Frontier.Track94Volume 3 public 3 private 6 total
RhoFloor.Frontier.Track94Witness 11 public 4 private 15 total
RhoFloor.Frontier.Track94 1 public 0 private 1 total
PASS 28 modules 285 module entries 180 public 105 private
PASS completeness 115 component source theorems + 1 capstone = 116, 26 generated helpers
PASS 285 distinct kernel names
Closure 44993 constants, assumptions #[propext, Classical.choice, Quot.sound]
Closure 44967 constants, assumptions #[propext, Classical.choice, Quot.sound]
PASS capstone reaches all 38 kernel definitions
PASS capstone reaches 38/38 source definitions and abbreviations
PASS exact capstone conjuncts, isDefEq and proof constants 115/115
PASS main reaches 19/19 audit definitions (5 source)
PASS 115 exact component signatures from BRIEF.md
RhoFloor.Frontier.Track94Logs 5 public 9 private 14 total
RhoFloor.Frontier.Track94Entropy 6 public 9 private 15 total
RhoFloor.Frontier.Track94Ceilings 7 public 1 private 8 total
RhoFloor.Frontier.Track94Geometry 1 public 6 private 7 total
RhoFloor.Frontier.Track94Chain 5 public 3 private 8 total
RhoFloor.Frontier.Track94Dual 12 public 10 private 22 total
RhoFloor.Frontier.Track94Charts 6 public 0 private 6 total
RhoFloor.Frontier.Track94Dimension 3 public 1 private 4 total
RhoFloor.Frontier.Track94Hybrid 6 public 3 private 9 total
RhoFloor.Frontier.Track94Example 7 public 2 private 9 total
RhoFloor.Frontier.Track94Feistel 16 public 5 private 21 total
RhoFloor.Frontier.Track94Orientation 10 public 3 private 13 total
RhoFloor.Frontier.Track94Fourier 4 public 2 private 6 total
RhoFloor.Frontier.Track94Global 10 public 7 private 17 total
RhoFloor.Frontier.Track94Keys 8 public 5 private 13 total
RhoFloor.Frontier.Track94Matching 6 public 1 private 7 total
RhoFloor.Frontier.Track94Rates 3 public 4 private 7 total
RhoFloor.Frontier.Track94Masks 6 public 3 private 9 total
RhoFloor.Frontier.Track94Involution 13 public 7 private 20 total
RhoFloor.Frontier.Track94Moments 3 public 3 private 6 total
RhoFloor.Frontier.Track94Sampling 6 public 5 private 11 total
RhoFloor.Frontier.Track94Simplex 8 public 5 private 13 total
RhoFloor.Frontier.Track94Tower 7 public 1 private 8 total
RhoFloor.Frontier.Track94Transcript 3 public 0 private 3 total
RhoFloor.Frontier.Track94Uniform 4 public 3 private 7 total
RhoFloor.Frontier.Track94Volume 3 public 3 private 6 total
RhoFloor.Frontier.Track94Witness 11 public 4 private 15 total
RhoFloor.Frontier.Track94 1 public 0 private 1 total
PASS 28 modules 285 module entries 180 public 105 private
PASS completeness 115 component source theorems + 1 capstone = 116, 26 generated helpers
PASS 285 distinct kernel names
Closure 44993 constants, assumptions #[propext, Classical.choice, Quot.sound]
Closure 44967 constants, assumptions #[propext, Classical.choice, Quot.sound]
PASS capstone reaches all 38 kernel definitions
PASS capstone reaches 38/38 source definitions and abbreviations
PASS exact capstone conjuncts, isDefEq and proof constants 115/115
```

## Repository foundation check

`foundations.out` · 1739 bytes · SHA-256 `ed7160972a27c9a750923fa8d0c35cd9ce6860c2b767083085d04df271b8ce70`

```text
RhoFloor.Frontier.Track94: 1 decls checked, bad=0
RhoFloor.Frontier.Track94Ceilings: 8 decls checked, bad=0
RhoFloor.Frontier.Track94Chain: 8 decls checked, bad=0
RhoFloor.Frontier.Track94Charts: 6 decls checked, bad=0
RhoFloor.Frontier.Track94Dimension: 4 decls checked, bad=0
RhoFloor.Frontier.Track94Dual: 22 decls checked, bad=0
RhoFloor.Frontier.Track94Entropy: 15 decls checked, bad=0
RhoFloor.Frontier.Track94Example: 9 decls checked, bad=0
RhoFloor.Frontier.Track94Feistel: 21 decls checked, bad=0
RhoFloor.Frontier.Track94Fourier: 6 decls checked, bad=0
RhoFloor.Frontier.Track94Geometry: 7 decls checked, bad=0
RhoFloor.Frontier.Track94Global: 17 decls checked, bad=0
RhoFloor.Frontier.Track94Hybrid: 9 decls checked, bad=0
RhoFloor.Frontier.Track94Involution: 20 decls checked, bad=0
RhoFloor.Frontier.Track94Keys: 13 decls checked, bad=0
RhoFloor.Frontier.Track94Logs: 14 decls checked, bad=0
RhoFloor.Frontier.Track94Masks: 9 decls checked, bad=0
RhoFloor.Frontier.Track94Matching: 7 decls checked, bad=0
RhoFloor.Frontier.Track94Moments: 6 decls checked, bad=0
RhoFloor.Frontier.Track94Orientation: 13 decls checked, bad=0
RhoFloor.Frontier.Track94Rates: 7 decls checked, bad=0
RhoFloor.Frontier.Track94Sampling: 11 decls checked, bad=0
RhoFloor.Frontier.Track94Simplex: 13 decls checked, bad=0
RhoFloor.Frontier.Track94Tower: 8 decls checked, bad=0
RhoFloor.Frontier.Track94Transcript: 3 decls checked, bad=0
RhoFloor.Frontier.Track94Uniform: 7 decls checked, bad=0
RhoFloor.Frontier.Track94Volume: 6 decls checked, bad=0
RhoFloor.Frontier.Track94Witness: 15 decls checked, bad=0
TOTAL: 28 modules, 285 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

## Rejection tests in both modes

`negative.out` · 149 bytes · SHA-256 `a775f2f0c7f8e9a99c8c6bb2897001b3aec3ef904959acd8296c04d2ce23c0cb`

```text
PASS strict rejected three trailing commands and unreachable def and opaque
PASS run rejected three trailing commands and unreachable def and opaque
```

## Compiled library mutations in both modes

`library.out` · 180 bytes · SHA-256 `509aa3bb15c4948127970bdc356568e6601cc650faa0e520931f767a460ce7b5`

```text
PASS strict rejected library signature mutation
PASS run rejected library signature mutation
PASS strict rejected library opaque mutation
PASS run rejected library opaque mutation
```

## Verifier checks on modified file copies

`files.out` · 192 bytes · SHA-256 `52a95b82b6b8f95549649cfc8c73ac2c5872aaf9c0c9e8cdcdeb27abaf1e44e8`

```text
PASS verifier rejected BRIEF.md prose mutation
PASS verifier rejected PROOF_DRAFT.md prose mutation
PASS verifier rejected audit opaque mutation
PASS verifier rejected library opaque mutation
```

## Source checks and independent replay

`python.out` · 809 bytes · SHA-256 `978143cdad55a9603792ce42445045c5d5e252208f55e71c35a409017c659888`

```text
PASS 2 frozen files, 28 modules, audit and 2 documents sealed
PASS 115 capstone leaves, 62 reachable Python functions
PASS exact signature transcript 9156779664071c69899885313fd09742c7f9ad599141c47a0ebc8662386f1aa1
PASS 182 mutation controls {'audit': 4, 'audit drift': 1, 'coverage': 9, 'document drift': 2, 'frozen': 2, 'length': 1, 'python': 101, 'source drift': 1, 'syntax': 6, 'token': 10, 'unused': 44, 'uri': 1}
PASS rational ceilings, split threshold, simplex, paired optimum and 7380 tilted sums
PASS 5-bit ranks 6, 26, 32 and 10-bit ranks 36, 276, 676, 255 subsets, 4096 draws
PASS unequal means, normalization, 256 rank deficits, 4096 affine charts
PASS 15 adaptive updates, 12 exactly zero, charges at 10, 12, 14
PASS matching ratios 401/405, 248527/249001, 121/128, mixing 45/64, GF(16) bias 3/8
```

## Unstaged whitespace check

`diff.out` · 0 bytes · SHA-256 `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`

```text
```

## Staged whitespace check

`staged.out` · 0 bytes · SHA-256 `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`

```text
```

## Lean component signature transcript

`types.out` · 46695 bytes · SHA-256 `9156779664071c69899885313fd09742c7f9ad599141c47a0ebc8662386f1aa1`

```text
@RhoFloor.Track94.interpolation_ceiling : ∀ {n r : ℕ},
  r ≤ n → (1 / 2) ^ r * ∑ i ∈ Finset.range (r + 1), ↑(n.choose i) ≤ (3 / 2) ^ n
@RhoFloor.Track94.log_ceiling : ∀ {n r k : ℕ},
  r ≤ n →
    2 ^ (k + 1) ≤ ∑ i ∈ Finset.range (r + 1), ↑(n.choose i) →
      2 * ↑n + ↑k - ↑r - 2 ≤ (2 + Real.log (3 / 2) / Real.log 2) * ↑n - 3 ∧
        2 + Real.log (3 / 2) / Real.log 2 < 2.584962501
@RhoFloor.Track94.fixed_grading : ∀ {p r : ℝ},
  0 < p →
    0 ≤ r →
      p + r ≤ 1 → (r < p / 2 → p * Real.log 2 ≤ RhoFloor.Track94.splitEntropy p r 0) → p / 2 ≤ r ∧ 2 + p - r ≤ 7 / 3
@RhoFloor.Track94.prefix_tradeoff : ∀ {p r a : ℝ},
  (∀ (ε : ℝ),
      0 < ε →
        ∃ u v w,
          p * Real.log 2 ≤ u + v + w ∧
            u ≤ (1 - p) * Real.binEntropy (a / (1 - p)) + ε ∧ v ≤ p * Real.binEntropy ((r - a) / p) + ε ∧ w ≤ ε) →
    p * Real.log 2 ≤ RhoFloor.Track94.splitEntropy p r a
@RhoFloor.Track94.kernel_count : ∀ {u h D t : ℕ},
  u ≤ h → h ≤ D → t * 2 ^ (u * (u - 1)) ≤ 2 ^ (u * h) → t * 2 ^ (u * (u - 1)) ≤ 2 ^ (D * u) ∧ t ≤ 2 ^ (u * (h - u) + u)
@RhoFloor.Track94.flat_union : ∀ {Ω I K W : Type} [inst : Fintype Ω] [inst_1 : Fintype I] [inst_2 : Fintype K]
  (deficient : Finset Ω) (rankLoss : I → K → Finset Ω) (words : I → Finset W) (member : W → Finset Ω) {a b c : ℕ},
  (∀ (i : I) (j : K), (rankLoss i j).card ≤ a) →
    (∀ (i : I), (words i).card ≤ b) →
      (∀ (i : I), ∀ x ∈ words i, (member x).card ≤ c) →
        deficient.card + Fintype.card I * (Fintype.card K * a + b * c) < Fintype.card Ω →
          ∃ z ∉ deficient, ∀ (i : I), (∀ (j : K), z ∉ rankLoss i j) ∧ ∀ x ∈ words i, z ∉ member x
@RhoFloor.Track94.parity_split : ∀ {α : Type} [inst : Fintype α] [inst_1 : DecidableEq α] (xs : List α) (a b : α),
  a ≠ b →
    ∃ F,
      Equiv.Perm.sign F = 1 ∧
        (∀ (x : α), x ≠ a → x ≠ b → F x = xs.formPerm x) ∧ (F = xs.formPerm ∨ F a = xs.formPerm b ∧ F b = xs.formPerm a)
@RhoFloor.Track94.edge_test : ∀ {n r k : ℕ} {F : Equiv.Perm (RhoFloor.Track67.Cube n)}
  {X H : Finset (RhoFloor.Track67.Cube n)} (g : RhoFloor.Track67.Cube n → ℕ),
  (∀ x ∉ X, x ∉ H → F x = x) →
    (∀ x ∈ X,
        ∃ a ∈ RhoFloor.Track67.inputs n ^ r, a x = 1 ∧ (∀ y ∈ H, a y = 0) ∧ ∀ y ∈ X, y ≠ x → g y ≤ g x → a y = 0) →
      r + k + 1 < n →
        ∀ f ∈ RhoFloor.Track67.inputs n ^ (k + 1),
          (∀ a ∈ RhoFloor.Track67.inputs n ^ r, (RhoFloor.Track67.moment a) (f ∘ ⇑F) = 0) → ∀ x ∈ X, f (F x) = f x
@RhoFloor.Track94.chain_clean : ∀ {n r k : ℕ} (rows : List (RhoFloor.Track67.Cube n))
  (H X S : Finset (RhoFloor.Track67.Cube n)) (a b y₀ : RhoFloor.Track67.Cube n),
  a ≠ b →
    a ∈ H →
      b ∈ H →
        Disjoint X H →
          (∀ x ∈ rows, x ∈ X ∨ x ∈ H) →
            ∀ (rank g : RhoFloor.Track67.Cube n → ℕ),
              (∀ x ∈ X \ S, rows.formPerm x = y₀ ∨ rows.formPerm x ∈ X \ S ∧ rank (rows.formPerm x) < rank x) →
                (∀ y ∈ H, y ≠ y₀ → ∃ x ∈ S, x ∈ X ∧ rows.formPerm x = y) →
                  (∀ (x : RhoFloor.Track67.Cube n), RhoFloor.Track94.Hits H k x) →
                    (∀ x ∈ S, RhoFloor.Track94.Hits (X \ S) k x) →
                      (∀ x ∈ X,
                          ∃ t ∈ RhoFloor.Track67.inputs n ^ r,
                            t x = 1 ∧ (∀ y ∈ H, t y = 0) ∧ ∀ y ∈ X, y ≠ x → g y ≤ g x → t y = 0) →
                        r + k + 1 < n →
                          ∃ F,
                            Equiv.Perm.sign F = 1 ∧
                              2 * n + k - r - 2 ≤ RhoFloor.Track67.Tclean F ∧ ∀ x ∈ X, F x = rows.formPerm x
@RhoFloor.Track94.product_grade : ∀ {n : ℕ} {I : Type} (s : Finset I)
  (a : I → RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)) (g : I → ℕ),
  (∀ (i : I), a i ∈ RhoFloor.Track67.inputs n ^ g i) → ∏ i ∈ s, a i ∈ RhoFloor.Track67.inputs n ^ ∑ i ∈ s, g i
@RhoFloor.Track94.affine_substitution : ∀ {n m d : ℕ} (u : RhoFloor.Track67.Cube n → RhoFloor.Track67.Cube m),
  (∀ (i : Fin m), (fun x => u x i) ∈ RhoFloor.Track67.inputs n) →
    ∀ {a : RhoFloor.Track67.Word (RhoFloor.Track67.Cube m)},
      a ∈ RhoFloor.Track67.inputs m ^ d → a ∘ u ∈ RhoFloor.Track67.inputs n ^ d
@RhoFloor.Track94.chart_test : ∀ {n m w d : ℕ} {I : Type} (label : RhoFloor.Track67.Cube n → I)
  (u : RhoFloor.Track67.Cube n → RhoFloor.Track67.Cube m),
  (∀ (i : Fin m), (fun x => u x i) ∈ RhoFloor.Track67.inputs n) →
    ∀ (x : RhoFloor.Track67.Cube n) (S : Set (RhoFloor.Track67.Cube n)),
      (∀ y ∈ S, label y = label x → (RhoFloor.Track94.onesAt (u y)).card ≤ w ∧ (u x = u y → x = y)) →
        ∀ mask ∈ RhoFloor.Track67.inputs n ^ d,
          (∀ (y : RhoFloor.Track67.Cube n), mask y = if label y = label x then 1 else 0) →
            ∃ f ∈ RhoFloor.Track67.inputs n ^ (w + d), ∀ y ∈ S, f y = if x = y then 1 else 0
@RhoFloor.Track94.local_grades : ∀ {n d : ℕ} (T : Finset (RhoFloor.Track67.Cube n)) (g : RhoFloor.Track67.Cube n → ℕ),
  Submodule.span RhoFloor.Track67.B (Set.range fun i => RhoFloor.Track94.column d ↑i) = ⊤ →
    (∀ x ∈ T, g x = n) →
      (∀ (x : RhoFloor.Track67.Cube n),
          g x < d →
            ∃ a ∈ RhoFloor.Track67.inputs n ^ g x,
              ∀ (y : RhoFloor.Track67.Cube n), g y ≤ g x → a y = if x = y then 1 else 0) →
        ∀ (x : RhoFloor.Track67.Cube n),
          ∃ a ∈ RhoFloor.Track67.inputs n ^ g x,
            ∀ (y : RhoFloor.Track67.Cube n), g y ≤ g x → a y = if x = y then 1 else 0
@RhoFloor.Track94.tensor_delta : ∀ {n : ℕ} {I : Type} [inst : Fintype I] {V : Type}
  (blocks : RhoFloor.Track67.Cube n → I → V),
  Function.Injective blocks →
    ∀ (x : RhoFloor.Track67.Cube n) (g : I → V → ℕ) (a : I → RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)),
      (∀ (i : I), a i ∈ RhoFloor.Track67.inputs n ^ g i (blocks x i)) →
        (∀ (i : I), a i x = 1) →
          (∀ (i : I) (y : RhoFloor.Track67.Cube n),
              blocks x i ≠ blocks y i → g i (blocks y i) ≤ g i (blocks x i) → a i y = 0) →
            have G := fun z => ∑ i, g i (blocks z i);
            ∏ i, a i ∈ RhoFloor.Track67.inputs n ^ G x ∧
              (∏ i, a i) x = 1 ∧ ∀ (y : RhoFloor.Track67.Cube n), y ≠ x → G y ≤ G x → (∏ i, a i) y = 0
@RhoFloor.Track94.first_one : ∀ {n d : ℕ} {I : Type} [inst : Fintype I] (c : I → RhoFloor.Track67.Cube n → ℕ)
  (x : RhoFloor.Track67.Cube n) (a : I → RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)),
  (∀ (i : I), a i ∈ RhoFloor.Track67.inputs n ^ d) →
    (∀ (i : I), a i x = 1) →
      (∀ (i : I) (y : RhoFloor.Track67.Cube n), c i y < c i x → a i y = 0) →
        ∏ i, a i ∈ RhoFloor.Track67.inputs n ^ (Fintype.card I * d) ∧
          (∏ i, a i) x = 1 ∧ ∀ (y : RhoFloor.Track67.Cube n), ∑ i, c i y < ∑ i, c i x → (∏ i, a i) y = 0
RhoFloor.Track94.rm_dimension : ∀ (n d : ℕ),
  RhoFloor.Track67.dim (RhoFloor.Track67.inputs n ^ d) ≤ ∑ i ∈ Finset.range (d + 1), n.choose i
@RhoFloor.Track94.triangular_dimension : ∀ {n d : ℕ} (S : Finset (RhoFloor.Track67.Cube n))
  (y : RhoFloor.Track67.Cube n) (g : RhoFloor.Track67.Cube n → ℕ),
  (∀ x ∈ S, ∃ t ∈ RhoFloor.Track67.inputs n ^ d, t x = 1 ∧ t y = 0 ∧ ∀ z ∈ S, z ≠ x → g z ≤ g x → t z = 0) →
    S.card + 1 ≤ ∑ i ∈ Finset.range (d + 1), n.choose i
@RhoFloor.Track94.chain_volume : ∀ {n d : ℕ} (X H : Finset (RhoFloor.Track67.Cube n)) (g : RhoFloor.Track67.Cube n → ℕ)
  {k : ℕ},
  2 ^ (k + 1) ≤ H.card →
    H.card ≤ X.card + 1 →
      (∀ x ∈ X,
          ∃ t ∈ RhoFloor.Track67.inputs n ^ d, t x = 1 ∧ (∀ y ∈ H, t y = 0) ∧ ∀ z ∈ X, z ≠ x → g z ≤ g x → t z = 0) →
        2 ^ (k + 1) ≤ ∑ i ∈ Finset.range (d + 1), n.choose i
@RhoFloor.Track94.support_eq : ∀ {n : ℕ} (x y : RhoFloor.Track67.Cube n),
  RhoFloor.Track94.onesAt x = RhoFloor.Track94.onesAt y ↔ x = y
@RhoFloor.Track94.interval_delta : ∀ {n : ℕ} (I K : Finset (Fin n)), ∑ x ∈ Finset.Icc I K, 1 = if I = K then 1 else 0
@RhoFloor.Track94.mon_eval : ∀ {n : ℕ} (J : Finset (Fin n)) (x : RhoFloor.Track67.Cube n),
  RhoFloor.Track67.mon (RhoFloor.Track67.coords id) J x = if J ⊆ RhoFloor.Track94.onesAt x then 1 else 0
@RhoFloor.Track94.ball_delta : ∀ {n : ℕ} (x : RhoFloor.Track67.Cube n) (w : ℕ),
  ∃ a ∈ RhoFloor.Track67.inputs n ^ w,
    ∀ (y : RhoFloor.Track67.Cube n), (RhoFloor.Track94.onesAt y).card ≤ w → a y = if x = y then 1 else 0
@RhoFloor.Track94.face_check : ∀ {n d : ℕ} (J : RhoFloor.Track94.High n d),
  (fun x => RhoFloor.Track94.column d x J) ∈ RhoFloor.Track67.inputs n ^ (n - (↑J).card)
@RhoFloor.Track94.dual_criterion : ∀ {n d : ℕ} (f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)),
  f ∈ RhoFloor.Track67.inputs n ^ d ↔ ∑ x, f x • RhoFloor.Track94.column d x = 0
@RhoFloor.Track94.rm_surjective : ∀ {n d : ℕ} (T : Finset (RhoFloor.Track67.Cube n)),
  Submodule.span RhoFloor.Track67.B (Set.range fun i => RhoFloor.Track94.column d ↑i) = ⊤ →
    ∀ (f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)), ∃ g ∈ RhoFloor.Track67.inputs n ^ d, ∀ x ∉ T, g x = f x
RhoFloor.Track94.entropy_crossing : Real.binEntropy 0.2270921952 < (1 - 0.2270921952) * Real.log 2 ∧
  (1 - 0.2270921953) * Real.log 2 < Real.binEntropy 0.2270921953
RhoFloor.Track94.crossing_exists : ∃ r ∈ Set.Icc 0.2270921952 0.2270921953, Real.binEntropy r = (1 - r) * Real.log 2
@RhoFloor.Track94.entropy_tangent : ∀ {x a : ℝ},
  0 ≤ x → x ≤ 1 → 0 < a → a < 1 → Real.binEntropy x ≤ -x * Real.log a - (1 - x) * Real.log (1 - a)
@RhoFloor.Track94.identity_ceiling : ∀ {x p r : ℝ},
  0 ≤ x →
    x ≤ 1 →
      0 < r →
        r ≤ 1 / 3 →
          Real.binEntropy r = (1 - r) * Real.log 2 →
            p * Real.log 2 ≤ Real.binEntropy x → p + x ≤ 1 → 2 + p - x ≤ 3 - 2 * r
@RhoFloor.Track94.prefix_witness : ∀ {a : ℝ},
  0 ≤ a → 0.7 * Real.log 2 ≤ RhoFloor.Track94.splitEntropy 0.7 0.3 a → 11415e-7 < a
RhoFloor.Track94.toy_steps : (List.range 15).all RhoFloor.Track94.toyStep = true
RhoFloor.Track94.toy_charges : List.filter RhoFloor.Track94.changed (List.range 15) = [10, 12, 14] ∧
  List.filter (fun i => decide (RhoFloor.Track94.steps[i + 1]!.2 < RhoFloor.Track94.steps[i]!.2)) (List.range 15) =
    [10, 12, 14]
@RhoFloor.Track94.three_shears : ∀ {L R : Type} [inst : AddCommGroup L] [inst_1 : AddCommGroup R] (f h : R → L)
  (g : L → R) (x y a b : L × R),
  a = (x.1 + f x.2, x.2) →
    b = (a.1, a.2 + g a.1) → ((RhoFloor.Track94.triple f h g) x = y ↔ g a.1 = y.2 - x.2 ∧ h y.2 = y.1 - a.1)
@RhoFloor.Track94.shear_kernel : ∀ {Ω : Type} [inst : Fintype Ω] (law right left : Ω → ℚ) (good : Finset Ω) {ξ l r : ℚ},
  (∀ (i : Ω), 0 ≤ law i ∧ 0 ≤ right i ∧ 0 ≤ left i) →
    1 - ξ ≤ ∑ i ∈ good, law i →
      (∀ i ∈ good, right i = r) →
        (∀ i ∈ good, left i = l) → 0 ≤ r → 0 ≤ l → (1 - ξ) * (r * l) ≤ ∑ i, law i * (right i * left i)
@RhoFloor.Track94.inverse_kernel : ∀ {Ω : Type} [inst : Fintype Ω] (K : Ω → Ω → ℚ) (x y : Ω) (good : Finset Ω)
  {ξ u : ℚ},
  0 ≤ u →
    ξ ≤ 1 →
      (∀ (i j : Ω), 0 ≤ K i j) →
        (∀ (i z : Ω), z ∈ good → (1 - ξ) * u ≤ K i z) → 1 - ξ ≤ ↑good.card * u → (1 - ξ) ^ 3 * u ≤ ∑ z, K x z * K y z
@RhoFloor.Track94.half_remainder : ∀ {Ω : Type} [inst : Fintype Ω] (M : Ω → Ω → ℚ) (u : ℚ),
  ∑ _i, u = 1 →
    (∀ (i : Ω), ∑ j, M i j = 1) →
      (∀ (j : Ω), ∑ i, M i j = 1) →
        (∀ (i j : Ω), u / 2 ≤ M i j) →
          ∃ D,
            (∀ (i j : Ω), 0 ≤ D i j ∧ M i j = (u + D i j) / 2) ∧ (∀ (i : Ω), ∑ j, D i j = 1) ∧ ∀ (j : Ω), ∑ i, D i j = 1
@RhoFloor.Track94.repeated_mixing : ∀ {Ω : Type} [inst : Fintype Ω] (M D : Ω → Ω → ℚ) (v : Ω → ℚ) (u : ℚ),
  (∀ (i : Ω), ∑ j, M i j = 1) →
    (∀ (j : Ω), ∑ i, D i j = 1) →
      (∀ (i j : Ω), M i j = (u + D i j) / 2) →
        ∀ (t : ℕ) (x : Ω),
          RhoFloor.Track94.evolve M v t x =
            (1 - (1 / 2) ^ t) * (u * ∑ i, v i) + (1 / 2) ^ t * RhoFloor.Track94.evolve D v t x
@RhoFloor.Track94.adaptive_transfer : ∀ {Ω : Type} [inst : Fintype Ω] (key ref bad : Ω → ℚ) (δ : ℚ),
  ∑ i, key i = 1 →
    ∑ i, ref i = 1 →
      (∀ (i : Ω), 0 ≤ ref i) →
        0 ≤ δ →
          (∀ (i : Ω), 0 ≤ bad i ∧ bad i ≤ 1) →
            (∀ (i : Ω), (1 - δ) * ref i ≤ key i) → ∑ i, key i * bad i ≤ ∑ i, ref i * bad i + δ
@RhoFloor.Track94.chance_union : ∀ {Ω I : Type} [inst : Fintype Ω] (law : Ω → ℚ),
  (∀ (x : Ω), 0 ≤ law x) →
    ∀ (s : Finset I) (E : I → Ω → Prop) (bad : Ω → Prop),
      (∀ (x : Ω), bad x → ∃ i ∈ s, E i x) →
        ∀ {δ : ℚ}, (∀ i ∈ s, RhoFloor.Track94.chance law (E i) ≤ δ) → RhoFloor.Track94.chance law bad ≤ ↑s.card * δ
@RhoFloor.Track94.fourier_average : ∀ {Ω C : Type} [inst : Fintype Ω] [inst_1 : Fintype C] [inst_2 : AddCommGroup C]
  (law : Ω → ℚ),
  (∀ (x : Ω), 0 ≤ law x) →
    ∑ x, law x = 1 →
      ∀ (test : Ω → C → RhoFloor.Track67.B) (bad : Ω → Prop),
        (∀ (x : Ω) (a b : C), test x (a + b) = test x a + test x b) →
          (∀ (x : Ω), bad x → ∀ (a : C), test x a = 0) →
            ∀ {δ : ℚ},
              0 ≤ δ →
                (∀ (a : C), a ≠ 0 → ∑ x, law x * RhoFloor.Track94.paritySign (test x a) ≤ δ) →
                  RhoFloor.Track94.chance law bad ≤ 1 / ↑(Fintype.card C) + δ
@RhoFloor.Track94.conditional_bias : ∀ {Ω : Type} [inst : Fintype Ω] (law err : Ω → ℚ),
  (∀ (x : Ω), 0 ≤ law x) →
    ∑ x, law x = 1 →
      ∀ (empty full : Ω → Prop) {δ a b : ℚ},
        RhoFloor.Track94.chance law empty ≤ a →
          RhoFloor.Track94.chance law full ≤ b →
            (∀ (x : Ω), |err x| ≤ 1) →
              (∀ (x : Ω), ¬empty x → ¬full x → |err x| ≤ δ) → 0 ≤ δ → |∑ x, law x * err x| ≤ a + b + δ
@RhoFloor.Track94.cheap_flat : ∀ {n k : ℕ} (x : RhoFloor.Track67.Cube n)
  {f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)},
  RhoFloor.Track67.Cheap (RhoFloor.Track67.inputs n) k f →
    f ∈ RhoFloor.Track67.inputs n ^ (k + 1) ∧
      ∃ K, n ≤ Module.finrank RhoFloor.Track67.B ↥K + k + 1 ∧ ∀ v ∈ K, f (x + v) = f x
@RhoFloor.Track94.graph_recovery : ∀ {m b : ℕ} (f : RhoFloor.Track67.Cube m → RhoFloor.Track67.Cube b)
  (x : RhoFloor.Track67.Cube m × RhoFloor.Track67.Cube b), x.2 = ((RhoFloor.Track94.labelGraph f) x).2 + f x.1
@RhoFloor.Track94.graph_rank : ∀ {m b : ℕ} {J : Type} [inst : Fintype J]
  (f : RhoFloor.Track67.Cube m → RhoFloor.Track67.Cube b)
  (A : RhoFloor.Track67.Cube b → Equiv.Perm (RhoFloor.Track67.Cube m)) (labels : J ↪ RhoFloor.Track67.Cube b)
  (ball : Finset (RhoFloor.Track67.Cube m)),
  (Finset.image (fun t => (Equiv.symm (RhoFloor.Track94.labelGraph f)) ((Equiv.symm (A (labels t.1))) ↑t.2, labels t.1))
        Finset.univ).card =
    Fintype.card J * ball.card
@RhoFloor.Track94.chart_population : ∀ {b q t H S M w N r d : ℕ},
  S = 2 * q * t →
    H = q * t → N = M + b → r = w + b * d → S = 2 * H ∧ 2 ^ (r + 1) * 2 ^ (N - w) ≥ 2 * 2 ^ b * 2 ^ M * 2 ^ (b * d)
@RhoFloor.Track94.chart_miss : ∀ {I Ω : Type} [inst : Fintype I] [inst_1 : Fintype Ω] (law : Ω → ℚ),
  (∀ (x : Ω), 0 ≤ law x) →
    ∀ (X : Ω → I → ℚ) (p : I → ℚ) (miss : Finset Ω),
      (∀ x ∈ miss, ∀ (i : I), X x i = 0) →
        (∀ (i j : I), ∑ x, law x * ((X x i - p i) * (X x j - p j)) ≤ if i = j then p i else 0) →
          0 < ∑ i, p i → ∑ x ∈ miss, law x ≤ 1 / ∑ i, p i
@RhoFloor.Track94.independent_charts : ∀ {q N : ℕ} {miss good bad : ℚ},
  1 / 4 ≤ good →
    miss ≤ 1 / 20 → 16 * N ^ 2 ≤ q → bad ≤ (1 - (good - miss)) ^ q → good - miss ≤ 1 → bad ≤ (1 / 2) ^ (5 * N ^ 2)
@RhoFloor.Track94.global_rate : ∀ {N r w b d k T e c ρ : ℚ},
  r = w + b * d →
    k = N - r - 2 →
      2 * N + k - r - 2 ≤ T → w ≤ ρ * N + e → b * d ≤ c → 3 * N - 2 * r - 4 ≤ T ∧ (3 - 2 * ρ) * N - 2 * (e + c) - 4 ≤ T
@RhoFloor.Track94.affine_pairs : ∀ {m : ℕ}
  [inst : Fintype (RhoFloor.Track67.Cube m →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Cube m)]
  (x y : RhoFloor.Track67.Cube m),
  x ≠ y →
    ∀ (f g : RhoFloor.Track67.Cube m → ℚ),
      (∑ z, f (z.1 x + z.2) * g (z.1 y + z.2)) /
          ↑(Fintype.card
              ((RhoFloor.Track67.Cube m →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Cube m) × RhoFloor.Track67.Cube m)) =
        (∑ v, f v) / ↑(Fintype.card (RhoFloor.Track67.Cube m)) *
          ((∑ v, g v) / ↑(Fintype.card (RhoFloor.Track67.Cube m)))
@RhoFloor.Track94.affine_hit : ∀ {m : ℕ} {I : Type} [inst : Fintype I]
  [inst_1 : Fintype (RhoFloor.Track67.Cube m →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Cube m)]
  (u : I → RhoFloor.Track67.Cube m),
  Function.Injective u →
    ∀ (ball : Finset (RhoFloor.Track67.Cube m)),
      0 < Fintype.card I →
        ball.Nonempty →
          let D := (RhoFloor.Track67.Cube m →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Cube m) × RhoFloor.Track67.Cube m;
          have miss := {z | ∀ (i : I), z.1 (u i) + z.2 ∉ ball};
          ↑miss.card / ↑(Fintype.card D) ≤
            1 / (↑(Fintype.card I) * (↑ball.card / ↑(Fintype.card (RhoFloor.Track67.Cube m))))
@RhoFloor.Track94.weighted_error : ∀ {P : Type} [inst : Fintype P] (p f : P → ℚ),
  (∀ (i : P), 0 ≤ p i) → ∑ i, p i = 1 → ∀ {ε : ℚ}, (∀ (i : P), |f i| ≤ ε) → |∑ i, p i * f i| ≤ ε
@RhoFloor.Track94.invisible : ∀ {P V : Type} [inst : Fintype P] [inst_1 : Fintype V] {L : ℕ} [inst_2 : AddCommGroup V]
  [inst_3 : Module RhoFloor.Track67.B V] (W : Submodule RhoFloor.Track67.B (RhoFloor.Track67.Cube L))
  (A : V →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Cube L) (c : P → RhoFloor.Track67.Cube L) (p : P → ℚ) (δ : P → V → ℚ)
  (test : RhoFloor.Track67.Cube L → ℚ),
  (∀ (x : P), ∑ v, δ x v = 0) → A.range ≤ W → RhoFloor.Track94.shiftError W A c p δ test = 0
@RhoFloor.Track94.adaptive_step : ∀ {P V : Type} [inst : Fintype P] [inst_1 : Fintype V] {L : ℕ}
  [inst_2 : AddCommGroup V] [inst_3 : Module RhoFloor.Track67.B V]
  (W : Submodule RhoFloor.Track67.B (RhoFloor.Track67.Cube L)) (A : V →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Cube L)
  (c : P → RhoFloor.Track67.Cube L) (p : P → ℚ) (δ : P → V → ℚ) (test : RhoFloor.Track67.Cube L → ℚ),
  (∀ (i : P), 0 ≤ p i) →
    ∑ i, p i = 1 →
      (∀ (x : P), ∑ v, δ x v = 0) →
        ∀ {ε : ℚ},
          0 ≤ ε →
            (∀ (x : P) (w : ↥W), |∑ v, δ x v * test (c x + A v + ↑w)| ≤ ε) →
              |RhoFloor.Track94.shiftError W A c p δ test| + ↑(Module.finrank RhoFloor.Track67.B ↥W) * ε ≤
                ↑(Module.finrank RhoFloor.Track67.B ↥(W ⊔ A.range)) * ε
@RhoFloor.Track94.suffix_hybrid : ∀ {P V : Type} [inst : Fintype P] [inst_1 : Fintype V] {L : ℕ}
  [inst_2 : AddCommGroup V] [inst_3 : Module RhoFloor.Track67.B V] (m : ℕ)
  (W : ℕ → Submodule RhoFloor.Track67.B (RhoFloor.Track67.Cube L))
  (A : ℕ → V →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Cube L) (c : ℕ → P → RhoFloor.Track67.Cube L) (p : ℕ → P → ℚ)
  (δ : ℕ → P → V → ℚ) (test : RhoFloor.Track67.Cube L → ℚ) (H : ℕ → ℚ),
  (∀ i < m, W i = W (i + 1) ⊔ (A i).range) →
    (∀ i < m, H (i + 1) - H i = RhoFloor.Track94.shiftError (W (i + 1)) (A i) (c i) (p i) (δ i) test) →
      (∀ (i : ℕ) (x : P), 0 ≤ p i x) →
        (∀ (i : ℕ), ∑ x, p i x = 1) →
          (∀ (i : ℕ) (x : P), ∑ v, δ i x v = 0) →
            ∀ {ε : ℚ},
              0 ≤ ε →
                (∀ i < m, ∀ (x : P) (w : ↥(W (i + 1))), |∑ v, δ i x v * test (c i x + (A i) v + ↑w)| ≤ ε) →
                  |H m - H 0| ≤ ↑L * ε
@RhoFloor.Track94.switched_moment : ∀ {I : Type} [inst : Fintype I] {n : ℕ}
  (Q : Option I × Bool ≃ RhoFloor.Track67.Cube n) (b : RhoFloor.Track67.Word I)
  (f h : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)),
  (RhoFloor.Track67.moment f) (h ∘ ⇑(RhoFloor.Track94.switched Q b)) =
    (RhoFloor.Track67.moment f) h + ∑ i, RhoFloor.Track94.active Q f h i * RhoFloor.Track94.completed b i
@RhoFloor.Track94.field_masks : ∀ {K : Type} [inst : Field K] [inst_1 : Fintype K]
  [inst_2 : Algebra RhoFloor.Track67.B K] {t : ℕ} (lin : K →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B),
  (∃ x, lin x = 1) →
    RhoFloor.Track94.MaskLaw (fun x => 1 / ↑(Fintype.card K) ^ 2) (fun z i => lin (z.2 * z.1 ^ ↑i))
      (↑(t + 1 - 2) / ↑(Fintype.card K))
@RhoFloor.Track94.matching_bias : ∀ {I Ω Y : Type} [inst : Fintype I] [inst_1 : Fintype Ω] [inst_2 : Fintype Y] {n : ℕ}
  (p : Ω → ℚ) (q : Y → ℚ) (Q : Ω → Option I × Bool ≃ RhoFloor.Track67.Cube n) (b : Y → RhoFloor.Track67.Word I)
  (f h : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)),
  (∀ (x : Ω), 0 ≤ p x) →
    ∑ x, p x = 1 →
      (∀ (y : Y), 0 ≤ q y) →
        ∑ y, q y = 1 →
          ∀ {δ ε : ℚ},
            0 ≤ δ →
              RhoFloor.Track94.MaskLaw q b δ →
                (RhoFloor.Track94.chance p fun x => RhoFloor.Track94.active (Q x) f h = 0) ≤ ε →
                  (RhoFloor.Track94.chance p fun x => RhoFloor.Track94.active (Q x) f h = 1) ≤ ε →
                    |∑ z,
                          p z.1 * q z.2 *
                            RhoFloor.Track94.paritySign
                              ((RhoFloor.Track67.moment f) (h ∘ ⇑(RhoFloor.Track94.switched (Q z.1) (b z.2))))| ≤
                      ε + ε + δ
@RhoFloor.Track94.crossing_law : ∀ {I Y : Type} [inst : Fintype I] [inst_1 : Fintype Y] {n : ℕ} (q : Y → ℚ)
  (Q : Option I × Bool ≃ RhoFloor.Track67.Cube n) (b : Y → RhoFloor.Track67.Word I)
  (h g : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)),
  (∀ (y : Y), 0 ≤ q y) →
    ∑ y, q y = 1 →
      ∀ {δ : ℚ},
        0 ≤ δ →
          RhoFloor.Track94.MaskLaw q b δ →
            ∀ (S : Finset (Option I)),
              S ≠ Finset.univ →
                (∀ i ∈ S, h (Q (i, false)) ≠ h (Q (i, true))) →
                  (RhoFloor.Track94.chance q fun y => h ∘ ⇑(RhoFloor.Track94.switched Q (b y)) = g) ≤ 1 / 2 ^ S.card + δ
@RhoFloor.Track94.matching_agreement : ∀ {I Ω Y : Type} [inst : Fintype I] [inst_1 : Fintype Ω] [inst_2 : Fintype Y]
  {n : ℕ} (p : Ω → ℚ) (q : Y → ℚ) (Q : Ω → Option I × Bool ≃ RhoFloor.Track67.Cube n) (b : Y → RhoFloor.Track67.Word I)
  (h g : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)),
  (∀ (x : Ω), 0 ≤ p x) →
    ∑ x, p x = 1 →
      (∀ (y : Y), 0 ≤ q y) →
        ∑ y, q y = 1 →
          ∀ {δ ε : ℚ},
            0 ≤ δ →
              RhoFloor.Track94.MaskLaw q b δ →
                ∀ (S : Ω → Finset (Option I)),
                  (∀ (x : Ω), S x ≠ Finset.univ) →
                    (∀ (x : Ω), ∀ i ∈ S x, h ((Q x) (i, false)) ≠ h ((Q x) (i, true))) →
                      ∑ x, p x * (1 / 2 ^ (S x).card) ≤ ε →
                        (RhoFloor.Track94.chance (fun z => p z.1 * q z.2) fun z =>
                            h ∘ ⇑(RhoFloor.Track94.switched (Q z.1) (b z.2)) = g) ≤
                          ε + δ
@RhoFloor.Track94.involution_prices : ∀ {I Ω Y : Type} [inst : Fintype I] [inst_1 : Fintype Ω] [inst_2 : Fintype Y]
  {n : ℕ} [DecidableEq I] {A s : ℕ} (p : Ω → ℚ) (q : Y → ℚ) (Q : Ω → Option I × Bool ≃ RhoFloor.Track67.Cube n)
  (b : Y → RhoFloor.Track67.Word I),
  (∀ (x : Ω), 0 ≤ p x) →
    ∑ x, p x = 1 →
      (∀ (y : Y), 0 ≤ q y) →
        ∑ y, q y = 1 →
          10 ≤ n →
            4 * n ^ 2 ≤ n.choose 3 →
              0 < A →
                4 * n ^ 2 ≤ 10 * A →
                  2 * Nat.clog 2 n + 6 ≤ n →
                    1 + Nat.clog 2 (32 * A) ≤ n →
                      RhoFloor.Track72.bits n 1 (n - 1 - Nat.clog 2 (32 * A)) + RhoFloor.Track72.bits n 1 s ≤ A →
                        RhoFloor.Track94.MaskLaw q b ((1 / 2) ^ (10 * A)) →
                          (∀ h ∈ RhoFloor.Track87.pool n (n - (2 * Nat.clog 2 n + 6)),
                              ∀ (a : RhoFloor.Track87.Coeffs n),
                                a ≠ 0 →
                                  ∀ (t : RhoFloor.Track67.B),
                                    (RhoFloor.Track94.chance p fun x =>
                                        RhoFloor.Track94.active (Q x) (RhoFloor.Track87.cubicWord a) h = fun x => t) ≤
                                      (1 / 2) ^ (4 * n ^ 2) + (1 / 2) ^ (10 * A)) →
                            (∀ h ∈ RhoFloor.Track87.pool n (n - 1 - Nat.clog 2 (32 * A)),
                                ∃ S,
                                  (∀ (x : Ω), S x ≠ Finset.univ) ∧
                                    (∀ (x : Ω), ∀ i ∈ S x, h ((Q x) (i, false)) ≠ h ((Q x) (i, true))) ∧
                                      ∑ x, p x * (1 / 2 ^ (S x).card) ≤ (4 / 5) ^ (32 * A) + (1 / 2) ^ (10 * A)) →
                              ∃ x y,
                                have P := RhoFloor.Track94.switched (Q x) (b y);
                                Equiv.Perm.sign P = 1 ∧
                                  Function.Involutive ⇑P ∧
                                    3 * n - 2 * Nat.clog 2 n - 11 ≤ RhoFloor.Track67.Tclean P ∧
                                      s + 2 * n - 1 - Nat.clog 2 (32 * A) ≤ RhoFloor.Track67.Tclean P ∧
                                        s < RhoFloor.Track67.MC ⇑P
@RhoFloor.Track94.cubic_expansion : ∀ {n : ℕ} (f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n))
  (a : RhoFloor.Track87.Coeffs n),
  RhoFloor.Track94.cubics f a = (RhoFloor.Track67.moment (RhoFloor.Track87.cubicWord a)) f
@RhoFloor.Track94.cubic_failure : ∀ {n k : ℕ} {Ω : Type} [inst : Fintype Ω] (law : Ω → ℚ)
  (P : Ω → Equiv.Perm (RhoFloor.Track67.Cube n)),
  (∀ (i : Ω), 0 ≤ law i) →
    ∑ i, law i = 1 →
      ∀ {δ : ℚ},
        0 ≤ δ →
          (∀ h ∈ RhoFloor.Track87.pool n k,
              ∀ (a : RhoFloor.Track87.Coeffs n),
                a ≠ 0 →
                  ∑ i,
                      law i *
                        RhoFloor.Track94.paritySign
                          ((RhoFloor.Track67.moment (RhoFloor.Track87.cubicWord a)) (h ∘ ⇑(P i))) ≤
                    δ) →
            (RhoFloor.Track94.chance law fun i => ¬RhoFloor.Track67.Layout.Detects (P i) 3 k) ≤
              2 ^ RhoFloor.Track72.bits n 1 k * (1 / 2 ^ n.choose 3 + δ)
@RhoFloor.Track94.program_failure : ∀ {n s k : ℕ} {Ω : Type} [inst : Fintype Ω] (law : Ω → ℚ)
  (P : Ω → Equiv.Perm (RhoFloor.Track67.Cube n)),
  (∀ (i : Ω), 0 ≤ law i) →
    ∀ {δ : ℚ},
      0 ≤ δ →
        (∀ h ∈ RhoFloor.Track87.pool n k,
            ∀ g ∈ RhoFloor.Track87.pool n s, (RhoFloor.Track94.chance law fun i => h ∘ ⇑(P i) = g) ≤ δ) →
          (RhoFloor.Track94.chance law fun i => ¬RhoFloor.Track67.Separated (P i) s k) ≤
            2 ^ (RhoFloor.Track72.bits n 1 k + RhoFloor.Track72.bits n 1 s) * δ
@RhoFloor.Track94.combined_clean : ∀ {n s : ℕ} (F : Equiv.Perm (RhoFloor.Track67.Cube n)) (A : ℕ),
  2 * Nat.clog 2 n + 6 ≤ n →
    1 + Nat.clog 2 (32 * A) ≤ n →
      RhoFloor.Track67.Layout.Detects F 3 (n - (2 * Nat.clog 2 n + 6)) →
        RhoFloor.Track67.Separated F s (n - 1 - Nat.clog 2 (32 * A)) →
          3 * n - 2 * Nat.clog 2 n - 11 ≤ RhoFloor.Track67.Tclean F ∧
            s + 2 * n - 1 - Nat.clog 2 (32 * A) ≤ RhoFloor.Track67.Tclean F ∧ s < RhoFloor.Track67.MC ⇑F
@RhoFloor.Track94.same_key : ∀ {n s k : ℕ} {Ω : Type} [inst : Fintype Ω] {j : ℕ} (law : Ω → ℚ)
  (P : Ω → Equiv.Perm (RhoFloor.Track67.Cube n)),
  (∀ (i : Ω), 0 ≤ law i) →
    ∑ i, law i = 1 →
      ∀ {δ ε : ℚ},
        (RhoFloor.Track94.chance law fun i => ¬RhoFloor.Track67.Layout.Detects (P i) 3 k) ≤ δ →
          (RhoFloor.Track94.chance law fun i => ¬RhoFloor.Track67.Separated (P i) s j) ≤ ε →
            δ + ε < 1 → ∃ i, RhoFloor.Track67.Layout.Detects (P i) 3 k ∧ RhoFloor.Track67.Separated (P i) s j
RhoFloor.Track94.checked_log : ∀ (x : ℚ) (e k : ℕ) (lo hi : ℚ),
  RhoFloor.Track94.checkLog x e k lo hi → ↑lo ≤ Real.log ↑x + ↑e * Real.log 2 ∧ Real.log ↑x + ↑e * Real.log 2 ≤ ↑hi
RhoFloor.Track94.log_two_bounds : 0.69314718055 ≤ Real.log 2 ∧ Real.log 2 ≤ 0.69314718057
RhoFloor.Track94.eliminate_last : ∀ (m : ℕ) (s : Finset ℕ) (last : Bool),
  s ⊆ Finset.range (m - 1) →
    (last = false → s.Nonempty) →
      (last = true → s ≠ Finset.range (m - 1)) →
        ∃ t,
          t.Nonempty ∧
            t ⊆ Finset.range (m - 1) ∧
              ∀ (b : ℕ → RhoFloor.Track67.B), RhoFloor.Track94.selectedParity m s last b = ∑ i ∈ t, b i
@RhoFloor.Track94.all_proper_masks : ∀ {K : Type} [inst : Field K] [inst_1 : Fintype K]
  [inst_2 : Algebra RhoFloor.Track67.B K] (lin : K →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B),
  (∃ x, lin x = 1) →
    ∀ (m : ℕ) (s : Finset ℕ) (last : Bool),
      s ⊆ Finset.range (m - 1) →
        (last = false → s.Nonempty) →
          (last = true → s ≠ Finset.range (m - 1)) →
            |(∑ z,
                    ∑ v,
                      RhoFloor.Track94.paritySign (RhoFloor.Track94.selectedParity m s last fun i => lin (v * z ^ i))) /
                  ↑(Fintype.card K) ^ 2| ≤
              ↑(m - 2) / ↑(Fintype.card K)
RhoFloor.Track94.crossing_forces : ∀ (u v c t : RhoFloor.Track67.B), u ≠ v → u + t * (u + v) = c → t = c + u
@RhoFloor.Track94.prescriptions : ∀ {I Ω : Type} [inst : Fintype I] [inst_1 : Fintype Ω] (p : Ω → ℚ),
  (∀ (x : Ω), 0 ≤ p x) →
    ∑ x, p x = 1 →
      ∀ (b : Ω → RhoFloor.Track67.Word I) (desired : RhoFloor.Track67.Word I) {δ : ℚ},
        0 ≤ δ →
          (∀ (a : RhoFloor.Track67.Word I), a ≠ 0 → |∑ x, p x * RhoFloor.Track94.paritySign (∑ i, a i * b x i)| ≤ δ) →
            (RhoFloor.Track94.chance p fun x => b x = desired) ≤ 1 / 2 ^ Fintype.card I + δ
RhoFloor.Track94.recurrence_constants : 0.89 / 0.9 + 1e-3 / 0.9 ^ 2 = 401 / 405 ∧
  0.996 / 0.998 + 1e-4 / 0.998 ^ 2 = 248527 / 249001 ∧ (1 - 0.49 / 2) / 0.8 + 1e-3 / 0.8 ^ 2 = 121 / 128
RhoFloor.Track94.matching_induction : ∀ (U : ℕ → ℚ) {x y r : ℚ},
  U 0 ≤ 1 →
    U 1 ≤ r →
      (∀ (n : ℕ), U (n + 2) ≤ x * U (n + 1) + y * U n) →
        0 ≤ x → 0 ≤ y → 0 ≤ r → x * r + y ≤ r ^ 2 → ∀ (n : ℕ), U n ≤ r ^ n
RhoFloor.Track94.crossing_pairs : ∀ (U : ℕ → ℚ) (A : ℕ),
  U 0 ≤ 1 →
    U 1 ≤ 1 - 0.49 / 2 →
      (∀ (n : ℕ), U (n + 2) ≤ (1 - 0.49 / 2) * U (n + 1) + 1e-3 * U n) →
        U (32 * A) ≤ (4 / 5) ^ (32 * A) ∧ U (32 * A) ≤ (1 / 2) ^ (10 * A)
RhoFloor.Track94.cubic_match : ∀ (U V : ℕ → ℚ) (n : ℕ),
  U 0 ≤ 1 →
    U 1 ≤ 0.89 →
      (∀ (i : ℕ), U (i + 2) ≤ 0.89 * U (i + 1) + 1e-3 * U i) →
        V 0 ≤ 1 →
          V 1 ≤ 0.996 →
            (∀ (i : ℕ), V (i + 2) ≤ 0.996 * V (i + 1) + 1e-4 * V i) →
              U (32 * n ^ 2) ≤ (1 / 2) ^ (4 * n ^ 2) ∧ V (2048 * n ^ 2) ≤ (1 / 2) ^ (4 * n ^ 2)
@RhoFloor.Track94.opposite_cells : ∀ {a b c d t : ℚ},
  2 * t ≤ a + b → 2 * t ≤ c + d → 2 * t ≤ a + c → 2 * t ≤ b + d → t ≤ a ∧ t ≤ d ∨ t ≤ b ∧ t ≤ c
@RhoFloor.Track94.long_failure : ∀ {A : ℕ},
  2 ^ A * ((4 / 5) ^ (32 * A) + 2 * (1 / 2) ^ (10 * A)) ≤ 3 * (1 / 2) ^ (9 * A)
@RhoFloor.Track94.bernoulli_power : ∀ {p : ℚ}, 0 ≤ p → p ≤ 1 → ∀ {d : ℕ}, 2 ≤ d → |RhoFloor.Track94.bm p d| ≤ p
@RhoFloor.Track94.centered_moment : ∀ {I Ω : Type} [inst : Fintype I] [inst_1 : Fintype Ω] {m : ℕ} (p : I → ℚ),
  (∀ (i : I), 0 ≤ p i) →
    (∀ (i : I), p i ≤ 1) →
      0 < m →
        ∀ (law : Ω → ℚ) (X : Ω → I → ℚ),
          (∀ (f : Fin m → I),
              ∑ x, law x * ∏ j, (X x (f j) - p (f j)) =
                ∏ i ∈ Finset.image f Finset.univ, RhoFloor.Track94.bm (p i) {j | f j = i}.card) →
            ∑ x, law x * (∑ i, X x i - ∑ i, p i) ^ m ≤ ↑m ^ m * max 1 ((∑ i, p i) ^ (m / 2))
@RhoFloor.Track94.even_matching : ∀ {I X : Type} [inst : Fintype I] [inst_1 : Fintype X] [inst_2 : DecidableEq X]
  [DecidableEq I] (Q : Option I × Bool ≃ X) (p : I → RhoFloor.Track67.B),
  have b := fun i => i.elim (∑ j, p j) p;
  have P := Q.permCongr (Equiv.prodCongrRight fun i => RhoFloor.Track94.slot (b i));
  Equiv.Perm.sign P = 1 ∧ Function.Involutive ⇑P
RhoFloor.Track94.active_pair : ∀ (a b u v t : RhoFloor.Track67.B),
  a * (u + t * (u + v)) + b * (v + t * (u + v)) = a * u + b * v + t * ((a + b) * (u + v))
RhoFloor.Track94.parity_add : ∀ (a b : RhoFloor.Track67.B),
  RhoFloor.Track94.paritySign (a + b) = RhoFloor.Track94.paritySign a * RhoFloor.Track94.paritySign b
@RhoFloor.Track94.cancel_seed : ∀ {K : Type} [inst : Field K] [inst_1 : Fintype K]
  [inst_2 : Algebra RhoFloor.Track67.B K] (lin : K →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B),
  (∃ x, lin x = 1) → ∀ {a : K}, a ≠ 0 → ∑ v, RhoFloor.Track94.paritySign (lin (v * a)) = 0
@RhoFloor.Track94.orientation_bias : ∀ {K : Type} [inst : Field K] [inst_1 : Fintype K]
  [inst_2 : Algebra RhoFloor.Track67.B K] (lin : K →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B),
  (∃ x, lin x = 1) →
    ∀ (s : Finset ℕ),
      s.Nonempty →
        ∀ {m : ℕ},
          (∀ i ∈ s, i ≤ m - 2) →
            have p := ∑ i ∈ s, Polynomial.X ^ i;
            |(∑ z, ∑ v, RhoFloor.Track94.paritySign (lin (v * Polynomial.eval z p))) / ↑(Fintype.card K) ^ 2| ≤
              ↑(m - 2) / ↑(Fintype.card K)
@RhoFloor.Track94.bias_width : ∀ {m n b : ℕ}, m ≤ 2 ^ n → ↑(m - 2) / 2 ^ (n + b + 1) < 1 / 2 ^ b
@RhoFloor.Track94.cubic_loss : ∀ {n k : ℕ},
  10 ≤ n →
    k ≤ n →
      4 * n ^ 2 ≤ n.choose 3 →
        ∀ {b : ℕ},
          4 * n ^ 2 ≤ b →
            2 ^ RhoFloor.Track72.bits n 1 k * (1 / 2 ^ n.choose 3 + (2 * (1 / 2) ^ (4 * n ^ 2) + 3 * (1 / 2) ^ b)) ≤
              6 * (1 / 2) ^ (n ^ 2 / 2)
@RhoFloor.Track94.key_rates : ∀ {Ω : Type} [inst : Fintype Ω] {n s k j A : ℕ} (law : Ω → ℚ)
  (P : Ω → Equiv.Perm (RhoFloor.Track67.Cube n)),
  (∀ (i : Ω), 0 ≤ law i) →
    ∑ i, law i = 1 →
      10 ≤ n →
        k ≤ n →
          4 * n ^ 2 ≤ n.choose 3 →
            RhoFloor.Track72.bits n 1 j + RhoFloor.Track72.bits n 1 s ≤ A →
              4 * n ^ 2 ≤ 10 * A →
                (∀ h ∈ RhoFloor.Track87.pool n k,
                    ∀ (a : RhoFloor.Track87.Coeffs n),
                      a ≠ 0 →
                        ∑ i,
                            law i *
                              RhoFloor.Track94.paritySign
                                ((RhoFloor.Track67.moment (RhoFloor.Track87.cubicWord a)) (h ∘ ⇑(P i))) ≤
                          2 * (1 / 2) ^ (4 * n ^ 2) + 3 * (1 / 2) ^ (10 * A)) →
                  (∀ h ∈ RhoFloor.Track87.pool n j,
                      ∀ g ∈ RhoFloor.Track87.pool n s,
                        (RhoFloor.Track94.chance law fun i => h ∘ ⇑(P i) = g) ≤
                          (4 / 5) ^ (32 * A) + 2 * (1 / 2) ^ (10 * A)) →
                    (RhoFloor.Track94.chance law fun i => ¬RhoFloor.Track67.Layout.Detects (P i) 3 k) ≤
                        6 * (1 / 2) ^ (n ^ 2 / 2) ∧
                      (RhoFloor.Track94.chance law fun i => ¬RhoFloor.Track67.Separated (P i) s j) ≤
                        3 * (1 / 2) ^ (9 * A)
@RhoFloor.Track94.key_conclusion : ∀ {Ω : Type} [inst : Fintype Ω] {n s A : ℕ} (law : Ω → ℚ)
  (P : Ω → Equiv.Perm (RhoFloor.Track67.Cube n)),
  (∀ (i : Ω), 0 ≤ law i) →
    ∑ i, law i = 1 →
      2 * Nat.clog 2 n + 6 ≤ n →
        1 + Nat.clog 2 (32 * A) ≤ n →
          0 < A →
            (RhoFloor.Track94.chance law fun i =>
                  ¬RhoFloor.Track67.Layout.Detects (P i) 3 (n - (2 * Nat.clog 2 n + 6))) ≤
                6 * (1 / 2) ^ (n ^ 2 / 2) →
              (RhoFloor.Track94.chance law fun i => ¬RhoFloor.Track67.Separated (P i) s (n - 1 - Nat.clog 2 (32 * A))) ≤
                  3 * (1 / 2) ^ (9 * A) →
                ∃ i,
                  3 * n - 2 * Nat.clog 2 n - 11 ≤ RhoFloor.Track67.Tclean (P i) ∧
                    s + 2 * n - 1 - Nat.clog 2 (32 * A) ≤ RhoFloor.Track67.Tclean (P i) ∧ s < RhoFloor.Track67.MC ⇑(P i)
@RhoFloor.Track94.rank_deficit : ∀ {n b : ℕ} (col : RhoFloor.Track67.Cube n → RhoFloor.Track67.Cube b)
  (basis : Fin b → RhoFloor.Track67.Cube n),
  (∀ (z : RhoFloor.Track67.Cube n), LinearIndependent RhoFloor.Track67.B fun i => col (z + basis i)) →
    ∀ (P : Submodule RhoFloor.Track67.B (RhoFloor.Track67.Cube b)),
      0 < b →
        have I := ↑b - ↑(Module.finrank RhoFloor.Track67.B ↥P);
        (∑ z, (I - if col z ∉ P then 1 else 0)) / ↑(Fintype.card (RhoFloor.Track67.Cube n)) ≤ (1 - 1 / ↑b) * I
@RhoFloor.Track94.coupon_iteration : ∀ {b : ℕ} (E : ℕ → ℚ),
  0 < b → E 0 = ↑b → (∀ (t : ℕ), E (t + 1) ≤ (1 - 1 / ↑b) * E t) → ∀ (t : ℕ), E t ≤ (1 - 1 / ↑b) ^ t * ↑b
@RhoFloor.Track94.normalization : ∀ {ε μ p Z V : ℚ},
  6 * ε < 1 → 0 < μ → 0 ≤ p → p ≤ 1 → |Z - μ * p| ≤ 6 * ε * μ → |V - μ| ≤ 6 * ε * μ → |Z / V - p| ≤ 12 * ε / (1 - 6 * ε)
@RhoFloor.Track94.thin_marginals : ∀ {D : ℕ → ℕ} (f a : ℕ), (∀ i < f, D i ≤ D (i + 1) + a) → D 0 ≤ D f + f * a
@RhoFloor.Track94.grade_budget : ∀ {G e n L D a m f k p δ N : ℚ},
  n = f + m →
    G ≤ e + f * L / 2 + (m * L - D) / 2 + 3 * a * m + m →
      n * L - k - 1 - f * a ≤ D →
        k ≤ p * N →
          a * n ≤ δ * N →
            0 ≤ f * a → e + m + 1 / 2 < 2 * δ * N → G ≤ e + (n * L - D) / 2 + 3 * a * m + m ∧ G < (p / 2 + 5 * δ) * N
@RhoFloor.Track94.uniform_rate : ∀ {p δ N k r T : ℚ},
  p = 2 / 3 - 12 * δ →
    p * N - 1 ≤ k → r ≤ N / 3 → 2 * N + k - r - 2 ≤ T → p / 2 + 5 * δ = 1 / 3 - δ ∧ (7 / 3 - 12 * δ) * N - 3 ≤ T
@RhoFloor.Track94.sample_cost : ∀ {M n r m : ℕ} (cost : ℕ → ℚ),
  n ≤ M → (∀ j ≤ M, cost j ≤ ↑r * ↑m) → m + r ≤ n → 4 * cost n ≤ ↑n ^ 2
RhoFloor.Track94.crossing_value : 0 < RhoFloor.Track94.optimum ∧
  RhoFloor.Track94.optimum < 1 / 2 ∧
    (1 / 2 + 7 * RhoFloor.Track94.optimum / 20) * (3 - 4 * RhoFloor.Track94.optimum) =
        2 * (1 - RhoFloor.Track94.optimum) ^ 2 ∧
      1 / 2 + 7 * RhoFloor.Track94.optimum / 20 < 0.575563
@RhoFloor.Track94.simplex_optimum : ∀ {a σ E : ℝ},
  a ≤ 1 / 2 →
    2 * E ≤ 1 + a - σ →
      6 * E ≤ 3 + 7 * σ →
        E * (3 - 4 * a) ≤ 2 * (1 - a) ^ 2 → E ≤ 1 / 2 + 7 * RhoFloor.Track94.optimum / 20 ∧ E < 0.575563
@RhoFloor.Track94.paired_rate : ∀ {s b p : ℝ},
  s ∈ Set.Icc 0 2⁻¹ →
    b ∈ Set.Icc 0 2⁻¹ →
      p * Real.log 2 ≤ Real.binEntropy s →
        p * Real.log 2 ≤ s * Real.log 2 + (1 - 2 * s) * Real.binEntropy b →
          p + s + 2 * (1 - 2 * s) * b * (1 - b) ≤ 1 → 1 + 2 * p < 2.266437
@RhoFloor.Track94.tower_irreducible : ∀ {K : Type} [inst : Field K] [CharP K 2] [Finite K]
  [inst_3 : Algebra RhoFloor.Track67.B K] (a : K),
  (Algebra.trace RhoFloor.Track67.B K) a = 1 → Irreducible (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C a)
@RhoFloor.Track94.relative_seed : ∀ {K : Type} [inst : Field K] [CharP K 2] (a : K),
  let f := Polynomial.X ^ 2 + Polynomial.X + Polynomial.C a;
  (Algebra.trace K (AdjoinRoot f)) (a • AdjoinRoot.root f) = a
RhoFloor.Track94.tower_width : ∀ (l : ℕ),
  ∃ a,
    (∀ (x : GaloisField 2 (2 ^ l)), x ^ 2 + x ≠ a) ∧
      Nonempty (GaloisField 2 (2 ^ l) ≃ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Cube (2 ^ l))
@RhoFloor.Track94.combine_assoc : ∀ {R : Type} [inst : CommSemiring R] (p q r : R × R),
  RhoFloor.Track94.combine (RhoFloor.Track94.combine p q) r = RhoFloor.Track94.combine p (RhoFloor.Track94.combine q r)
@RhoFloor.Track94.power_and_sum : ∀ {R : Type} [inst : CommSemiring R] (z : R) (m n : ℕ),
  RhoFloor.Track94.combine (z ^ m, ∑ i ∈ Finset.range m, z ^ i) (z ^ n, ∑ i ∈ Finset.range n, z ^ i) =
    (z ^ (m + n), ∑ i ∈ Finset.range (m + n), z ^ i)
@RhoFloor.Track94.shear_success : ∀ {I L R A G H : Type} [inst : Fintype A] [inst_1 : Fintype G] [inst_2 : Fintype H]
  [inst_3 : AddCommGroup L] [inst_4 : AddCommGroup R] (x z : I → L × R),
  (Function.Injective fun i => (z i).2) →
    ∀ (f : A → R → L) (g : G → L → R) (h : H → R → L) (p : A → ℚ) (q : G → ℚ) (r : H → ℚ),
      (∀ (a : A), 0 ≤ p a) →
        (∀ (b : G), 0 ≤ q b) →
          (∀ (c : H), 0 ≤ r c) →
            ∀ {ξ l t : ℚ},
              0 ≤ l →
                0 ≤ t →
                  RhoFloor.Track94.tupleLaw g q I t →
                    RhoFloor.Track94.tupleLaw h r I l →
                      (1 - ξ ≤ RhoFloor.Track94.chance p fun a => Function.Injective fun i => (x i).1 + f a (x i).2) →
                        (1 - ξ) * (t * l) ≤
                          ∑ a,
                            p a *
                              ∑ b,
                                q b *
                                  RhoFloor.Track94.chance r fun c =>
                                    ∀ (i : I), (RhoFloor.Track94.triple (f a) (h c) (g b)) (x i) = z i
@RhoFloor.Track94.first_round : ∀ {I L R A : Type} [inst : Fintype A] [inst_1 : AddCommGroup L] (x : I → L × R)
  (pairs : Finset (I × I)),
  (∀ (i j : I), i ≠ j → (i, j) ∈ pairs ∨ (j, i) ∈ pairs) →
    ∀ (f : A → R → L) (p : A → ℚ),
      (∀ (a : A), 0 ≤ p a) →
        ∑ a, p a = 1 →
          ∀ {d : ℚ},
            (∀ ij ∈ pairs,
                (RhoFloor.Track94.chance p fun a => (x ij.1).1 + f a (x ij.1).2 = (x ij.2).1 + f a (x ij.2).2) ≤ d) →
              1 - ↑pairs.card * d ≤ RhoFloor.Track94.chance p fun a => Function.Injective fun i => (x i).1 + f a (x i).2
@RhoFloor.Track94.simultaneous_escape : ∀ {Ω I : Type} [inst : Fintype Ω] [inst_1 : Fintype I] (p : Ω → ℚ)
  (bad : Fin 3 → I → Ω → ℚ),
  (∀ (x : Ω), 0 ≤ p x) →
    ∑ x, p x = 1 →
      (∀ (j : Fin 3) (i : I) (x : Ω), 0 ≤ bad j i x) →
        ∀ {η ε L : ℚ},
          0 < L →
            0 < Fintype.card I →
              (∀ (j : Fin 3) (i : I), ∑ x, p x * bad j i x ≤ η + L * ε) →
                3 * (η + L * ε) < 1 / L → ∃ x, 0 < p x ∧ ∀ (j : Fin 3), ∑ i, bad j i x ≤ ↑(Fintype.card I) / L
@RhoFloor.Track94.grade_sum : ∀ {I : Type} [inst : Fintype I] (grade cod flag : I → ℚ) {D a L : ℚ},
  (∀ (i : I), grade i ≤ cod i / 2 + 3 * a + L * flag i) →
    ∑ i, cod i = ↑(Fintype.card I) * L - D →
      L * ∑ i, flag i ≤ ↑(Fintype.card I) →
        ∑ i, grade i ≤ (↑(Fintype.card I) * L - D) / 2 + 3 * a * ↑(Fintype.card I) + ↑(Fintype.card I)
@RhoFloor.Track94.actual_uniform_bound : ∀ {n : ℕ} (F : Equiv.Perm (RhoFloor.Track67.Cube n)) (δ : ℚ),
  2 * n + ⌊(2 / 3 - 12 * δ) * ↑n⌋₊ - n / 3 - 2 ≤ RhoFloor.Track67.Tclean F →
    (7 / 3 - 12 * δ) * ↑n - 3 ≤ ↑(RhoFloor.Track67.Tclean F)
@RhoFloor.Track94.center_escape : ∀ {C G τ N p δ a m n L t D k e f : ℚ},
  n = f + m →
    G ≤ e + f * L / 2 + (m * L - D) / 2 + 3 * a * m + m →
      n * L - k - 1 - f * a ≤ D →
        k ≤ p * N →
          a * n ≤ δ * N →
            0 ≤ f * a →
              e + m + 1 / 2 < 2 * δ * N →
                (n - m / L) * (L - t) ≤ C →
                  τ * N < (n - m / L) * (L - t) → p = 2 / 3 - 12 * δ → τ * N < C ∧ G < (1 / 3 - δ) * N
@RhoFloor.Track94.split_volume : ∀ {x y : ℝ} {n m : ℕ},
  0 < x →
    x ≤ y →
      y ≤ 1 / 2 →
        ∀ S ⊆ Finset.range (n + 1) ×ˢ Finset.range (m + 1),
          (∀ z ∈ S, ↑z.1 ≤ ↑n * x ∧ ↑z.1 + ↑z.2 ≤ ↑n * x + ↑m * y) →
            ∑ z ∈ S, ↑(n.choose z.1) * ↑(m.choose z.2) ≤ Real.exp (↑n * Real.binEntropy x + ↑m * Real.binEntropy y)
RhoFloor.Track94.grade2_certificate : RhoFloor.Track94.checkRows 2 704807936 RhoFloor.Track94.rows2 = true
RhoFloor.Track94.grade3_certificate : RhoFloor.Track94.checkRows 3 4294901480 RhoFloor.Track94.rows3 = true
RhoFloor.Track94.grade5_certificate : RhoFloor.Track94.checkRows 5 4294967295 RhoFloor.Track94.rows5 = true
RhoFloor.Track94.grade_counts : RhoFloor.Track94.rows2.length = 6 ∧
  RhoFloor.Track94.rows2.length + RhoFloor.Track94.rows3.length = 26 ∧
    RhoFloor.Track94.rows2.length + RhoFloor.Track94.rows3.length + RhoFloor.Track94.rows5.length = 32 ∧
      RhoFloor.Track94.rows2.length ^ 2 = 36 ∧
        RhoFloor.Track94.rows2.length ^ 2 + 2 * RhoFloor.Track94.rows2.length * RhoFloor.Track94.rows3.length = 276 ∧
          (RhoFloor.Track94.rows2.length + RhoFloor.Track94.rows3.length) ^ 2 = 676
@RhoFloor.Track94.sixteen_bias : ∀ {K : Type} [inst : Field K] [inst_1 : Fintype K]
  [inst_2 : Algebra RhoFloor.Track67.B K],
  Fintype.card K = 16 →
    ∀ (lin : K →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B),
      (∃ x, lin x = 1) →
        ∀ (s : Finset ℕ),
          s.Nonempty →
            (∀ i ∈ s, i ≤ 6) →
              have p := ∑ i ∈ s, Polynomial.X ^ i;
              |(∑ z, ∑ v, RhoFloor.Track94.paritySign (lin (v * Polynomial.eval z p))) / 16 ^ 2| ≤ 3 / 8
```
