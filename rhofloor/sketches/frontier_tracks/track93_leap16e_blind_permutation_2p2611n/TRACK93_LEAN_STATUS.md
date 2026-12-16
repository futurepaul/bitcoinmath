# Track 93 · Lean verification record

**Qualified result.** The 39 Lean modules build and pass strict elaboration. Both foundation checks pass. The two eventual price theorems require finite hypotheses on the block samples and their counts. The unformalized inputs and runtime argument are identified in [PROOF_DRAFT.md](PROOF_DRAFT.md). An audit verifies the stated theorems including their premises.

## How to read this record

The commands below are the release verification suite, run from the `rhofloor` directory of the Leap 16E worktree. The base and branch were recorded before the local commit. Command fences are followed by exact stdout fences. The stated byte counts and SHA-256 digests include final line feeds. An empty fence means zero bytes. The transient systemd scope identifiers go to stderr. Build progress and timing can vary between runs. The negative controls deliberately fail, as marked. The strict loop uses a single memory-limited, CPU-pinned process tree and stops on the first failure.

The EOF tests use a new temporary directory and a fresh audit copy for each suffix. Diagnostic paths include the run-specific directory name. The trailing declaration and command must fail in both modes. A nested trailing comment must pass.

The elaborator renders all 182 human-readable signatures. Both the elaborator and runtime verify a pinned 64-bit Lean hash for each pair of brief entry and full kernel type representation, including the name and universe parameters. Both check reachability of ordinary and opaque definitions. The unchanged runtime and foundation output still matches the transcript in the proof draft. The last command tests mutations in temporary copies, including a separate runtime test with the elaboration guard removed from the copy. It checks the rejection reasons on stdout or stderr before reporting success.

### Branch

```bash
git branch --show-current
```

Passed · 35 stdout bytes · SHA-256 `5678087b46d404beddb1f123460acf3f55e74f100e71440979bb66c005c25e15`

```text
explore/leap-16e-blind-permutation
```

### Revision base before the audit fixes

```bash
git rev-parse HEAD
```

Passed · 41 stdout bytes · SHA-256 `4c557c78118b7297cb63a215a92941c9870eee8227e99c5e3aa781fba4771e57`

```text
eeaea6d8e3e1f7c82a77d5e28601567dda4acdaa
```

### Stage 1 provenance

```bash
sha256sum sketches/blueprints/leap_16e_blind_permutation/{LEAP_REPORT.md,probe_leap16e.py}
```

Passed · 258 stdout bytes · SHA-256 `2cf13ba19ec916381e85d466500602b12cbce1a104772e0d3f86f833edce48ae`

```text
6aabcdedb42880219178f4c1e865bddaf3bc6147914d156e5c29559780115ff4  sketches/blueprints/leap_16e_blind_permutation/LEAP_REPORT.md
d76db2a843be4c166b9587f208f661aeaeb52394e2ad378d8d7d057631a32fa3  sketches/blueprints/leap_16e_blind_permutation/probe_leap16e.py
```

### Lean toolchain

```bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0 env LEAN_NUM_THREADS=1 lean --version
```

Passed · 106 stdout bytes · SHA-256 `01f8629898949bce2261924a9749745e5434241a5957e710f418ad7aff6dc7a2`

```text
Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
```

### Python interpreter

```bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0 env LEAN_NUM_THREADS=1 python3 -W error -B --version
```

Passed · 15 stdout bytes · SHA-256 `8fca179ec6689be606a9386237f2c3b771c5880c0739f1be0fcf982b6ea8c631`

```text
Python 3.14.10
```

### Targeted incremental build

```bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0 env LEAN_NUM_THREADS=1 lake build RhoFloor.Frontier.Track93
```

Passed · 42 stdout bytes · SHA-256 `ff3cd8ab7370447484225e209b154044e2487978d6d75c1d733b4f4b95f03f4f`

```text
Build completed successfully (5525 jobs).
```

### Targeted build replay

```bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0 env LEAN_NUM_THREADS=1 lake build RhoFloor.Frontier.Track93
```

Passed · 42 stdout bytes · SHA-256 `ff3cd8ab7370447484225e209b154044e2487978d6d75c1d733b4f4b95f03f4f`

```text
Build completed successfully (5525 jobs).
```

### Strict elaboration of every module

```bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0 env LEAN_NUM_THREADS=1 lake env bash -ec 'for src in RhoFloor/Frontier/Track93*.lean; do lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true "$src"; done'
```

Passed · 0 stdout bytes · SHA-256 `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`

```text
```

### Audit elaboration

```bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0 env LEAN_NUM_THREADS=1 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true sketches/frontier_tracks/track93_leap16e_blind_permutation_2p2611n/Audit.lean
```

Passed · 88 stdout bytes · SHA-256 `5277df53e211f8924c270b48d7a3ed1fa95cd34634d684580cf0df075201c332`

```text
PASS 182 kernel signatures match BRIEF.md
PASS 9 ranged definitions reachable from main
```

### Kernel audit

```bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0 env LEAN_NUM_THREADS=1 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --run sketches/frontier_tracks/track93_leap16e_blind_permutation_2p2611n/Audit.lean
```

Passed · 2411 stdout bytes · SHA-256 `b5305a370936c289ae9d0bcab9c0aab119bd8b9afce7092c48da470de03700b0`

```text
PASS 182 kernel signatures match BRIEF.md
PASS 9 ranged definitions reachable from main
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track93 1 0 1 1 0 1 0
RhoFloor.Frontier.Track93Assembly 11 2 13 4 0 6 2
RhoFloor.Frontier.Track93Calibration 18 5 23 9 0 14 5
RhoFloor.Frontier.Track93Collision 3 4 7 3 0 3 4
RhoFloor.Frontier.Track93Construction 7 1 8 5 0 6 1
RhoFloor.Frontier.Track93Cycles 6 0 6 5 0 5 0
RhoFloor.Frontier.Track93DetectEight 4 8 12 3 1 4 8
RhoFloor.Frontier.Track93Draws 15 2 17 9 0 12 2
RhoFloor.Frontier.Track93Eight 20 21 41 8 0 14 21
RhoFloor.Frontier.Track93Energy 15 7 22 4 2 10 7
RhoFloor.Frontier.Track93Entropy 7 20 27 5 10 6 20
RhoFloor.Frontier.Track93Events 8 4 12 5 0 6 4
RhoFloor.Frontier.Track93Failure 15 4 19 8 0 12 4
RhoFloor.Frontier.Track93Fixed 5 1 6 3 0 4 1
RhoFloor.Frontier.Track93Geometry 11 5 16 5 1 7 5
RhoFloor.Frontier.Track93Greedy 5 2 7 3 0 4 2
RhoFloor.Frontier.Track93Isolation 3 2 5 3 0 3 2
RhoFloor.Frontier.Track93Log 4 1 5 2 0 2 1
RhoFloor.Frontier.Track93Matching 3 6 9 2 1 2 6
RhoFloor.Frontier.Track93Matrix 10 0 10 4 0 8 0
RhoFloor.Frontier.Track93Means 5 12 17 3 0 4 12
RhoFloor.Frontier.Track93Pairs 5 5 10 4 0 4 4
RhoFloor.Frontier.Track93Projection 8 2 10 3 0 5 2
RhoFloor.Frontier.Track93Ramsey 4 5 9 3 1 3 5
RhoFloor.Frontier.Track93Rank 10 1 11 5 0 7 1
RhoFloor.Frontier.Track93Rates 7 2 9 4 0 6 2
RhoFloor.Frontier.Track93Readings 7 4 11 5 0 5 4
RhoFloor.Frontier.Track93Retained 4 8 12 3 3 4 8
RhoFloor.Frontier.Track93Risk 3 4 7 3 0 3 4
RhoFloor.Frontier.Track93Rows 17 7 24 9 0 13 7
RhoFloor.Frontier.Track93Savings 6 7 13 5 0 5 7
RhoFloor.Frontier.Track93Selection 10 8 18 4 0 5 8
RhoFloor.Frontier.Track93Simplex 6 0 6 5 0 6 0
RhoFloor.Frontier.Track93Slope 9 0 9 8 0 8 0
RhoFloor.Frontier.Track93Syndrome 5 2 7 5 0 5 2
RhoFloor.Frontier.Track93Table 9 1 10 5 0 6 1
RhoFloor.Frontier.Track93Tail 8 7 15 3 3 5 7
RhoFloor.Frontier.Track93Tiles 17 0 17 8 0 11 0
RhoFloor.Frontier.Track93Uniform 12 1 13 7 0 9 1
PASS 39 modules 494 entries 323 public 171 private, 494 distinct kernel names
PASS 182 source components + 1 capstone, 22 private source theorems, 60 public helpers
PASS direct proof constants and isDefEq 182/182
PASS 80 ranged definitions reachable from RhoFloor.Track93.track93_master_capstone
Closure 35981 constants, assumptions #[propext, Classical.choice, Quot.sound]
```

### Repository foundation audit

```bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0 env LEAN_NUM_THREADS=1 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --run scripts/Axioms.lean RhoFloor/Frontier/Track93*.lean
```

Passed · 2372 stdout bytes · SHA-256 `67a0642273f10914fa458307a04b316895e06cd650bb23d7ae7053b1471cf1e8`

```text
RhoFloor.Frontier.Track93: 1 decls checked, bad=0
RhoFloor.Frontier.Track93Assembly: 13 decls checked, bad=0
RhoFloor.Frontier.Track93Calibration: 23 decls checked, bad=0
RhoFloor.Frontier.Track93Collision: 7 decls checked, bad=0
RhoFloor.Frontier.Track93Construction: 8 decls checked, bad=0
RhoFloor.Frontier.Track93Cycles: 6 decls checked, bad=0
RhoFloor.Frontier.Track93DetectEight: 12 decls checked, bad=0
RhoFloor.Frontier.Track93Draws: 17 decls checked, bad=0
RhoFloor.Frontier.Track93Eight: 41 decls checked, bad=0
RhoFloor.Frontier.Track93Energy: 22 decls checked, bad=0
RhoFloor.Frontier.Track93Entropy: 27 decls checked, bad=0
RhoFloor.Frontier.Track93Events: 12 decls checked, bad=0
RhoFloor.Frontier.Track93Failure: 19 decls checked, bad=0
RhoFloor.Frontier.Track93Fixed: 6 decls checked, bad=0
RhoFloor.Frontier.Track93Geometry: 16 decls checked, bad=0
RhoFloor.Frontier.Track93Greedy: 7 decls checked, bad=0
RhoFloor.Frontier.Track93Isolation: 5 decls checked, bad=0
RhoFloor.Frontier.Track93Log: 5 decls checked, bad=0
RhoFloor.Frontier.Track93Matching: 9 decls checked, bad=0
RhoFloor.Frontier.Track93Matrix: 10 decls checked, bad=0
RhoFloor.Frontier.Track93Means: 17 decls checked, bad=0
RhoFloor.Frontier.Track93Pairs: 10 decls checked, bad=0
RhoFloor.Frontier.Track93Projection: 10 decls checked, bad=0
RhoFloor.Frontier.Track93Ramsey: 9 decls checked, bad=0
RhoFloor.Frontier.Track93Rank: 11 decls checked, bad=0
RhoFloor.Frontier.Track93Rates: 9 decls checked, bad=0
RhoFloor.Frontier.Track93Readings: 11 decls checked, bad=0
RhoFloor.Frontier.Track93Retained: 12 decls checked, bad=0
RhoFloor.Frontier.Track93Risk: 7 decls checked, bad=0
RhoFloor.Frontier.Track93Rows: 24 decls checked, bad=0
RhoFloor.Frontier.Track93Savings: 13 decls checked, bad=0
RhoFloor.Frontier.Track93Selection: 18 decls checked, bad=0
RhoFloor.Frontier.Track93Simplex: 6 decls checked, bad=0
RhoFloor.Frontier.Track93Slope: 9 decls checked, bad=0
RhoFloor.Frontier.Track93Syndrome: 7 decls checked, bad=0
RhoFloor.Frontier.Track93Table: 10 decls checked, bad=0
RhoFloor.Frontier.Track93Tail: 15 decls checked, bad=0
RhoFloor.Frontier.Track93Tiles: 17 decls checked, bad=0
RhoFloor.Frontier.Track93Uniform: 13 decls checked, bad=0
TOTAL: 39 modules, 494 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

### Frozen probe

```bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0 env LEAN_NUM_THREADS=1 python3 -W error -B sketches/blueprints/leap_16e_blind_permutation/probe_leap16e.py
```

Passed · 723 stdout bytes · SHA-256 `c6d1972ee82d7031fb6ccb83635b6cb1c66bf7ff04331f3d6fbab2672fc21307`

```text
certified 0.6020278721 0.6020444808 0.7920063559 0.3408303023 2.2611
equalities only 0.603520235 0.147488821 0.165297071 2.261481976
punctured 6 2 21 20 [6] coverage [17, 16] overlap 12 lower changes [7, 8]
punctured 7 3 63 62 [7] coverage [55, 55] overlap 51 lower changes [16, 16]
punctured 8 3 92 90 [7, 7, 7] coverage [84, 52] overlap 44 lower changes [16, 45]
two-product evasion [78, 14] rank 90
punctured 9 3 129 128 [9] coverage [100, 107] overlap 78 lower changes [44, 43]
punctured 10 3 175 174 [9] coverage [138, 153] overlap 116 lower changes [44, 43]
scaled 176 175 497 [846, 2] 175 [840, 715] 707 [16, 196] reduced flat cases 28672
paired center checks 5130
local list 8 of 9 centers 3015 subsets 10368 draws
```

### Independent replay and scanner controls

```bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0 env LEAN_NUM_THREADS=1 python3 -W error -B sketches/frontier_tracks/track93_leap16e_blind_permutation_2p2611n/verify_track93.py
```

Passed · 618 stdout bytes · SHA-256 `c99db8ed0d9f8c78dd7f67c6d5ac9d8c619a009ca7943849dfac374bc498169e`

```text
PASS rational entropy intervals, both fixed L=10^30 budgets, 200000 floor residues and both collision cutoffs
PASS widths 6 to 10, positive ranks 20 62 90 128 174, N=8 blind 78+14 and detecting 71+21
PASS split 846+2, rank 175, all 672 dual rows, pairwise overlap 670
PASS 5130 pair checks, 8/9 centers, 3015 subsets, 10368 local draws, 255 supports and 4096 quadruples
PASS CPU 0, hashes 2/2 frozen + 43 pinned, 39 modules plus Audit, raw Lean bans 0, unused Python functions 0
PASS 182 public components plus capstone, 88 non-entry definitions and abbreviations, unused 0
PASS 338 category-checked negative controls
```

### EOF setup for declaration

```bash
scratch=$(mktemp -d /tmp/track93-fix.XXXXXXXX)
cp sketches/frontier_tracks/track93_leap16e_blind_permutation_2p2611n/Audit.lean "$scratch/Trailing.lean"
printf '\nprivate def deadTail : Nat := 1\n' >> "$scratch/Trailing.lean"
```

Passed · 0 stdout bytes · SHA-256 `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`

```text
```

### Strict elaboration with trailing declaration

```bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0 env LEAN_NUM_THREADS=1 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true "$scratch/Trailing.lean"
```

Rejected as expected · 119 stdout bytes · SHA-256 `aa6ea7fa262e734b498d7808aed3b9c50d53054ca0a13d8d2de31b2966aa052c`

```text
/tmp/track93-fix.Qds28f4n/Trailing.lean:324:0: error: Expected a single final body <input>:31:0: expected end of input
```

### Runtime audit with trailing declaration

```bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0 env LEAN_NUM_THREADS=1 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --run "$scratch/Trailing.lean"
```

Rejected as expected · 119 stdout bytes · SHA-256 `aa6ea7fa262e734b498d7808aed3b9c50d53054ca0a13d8d2de31b2966aa052c`

```text
/tmp/track93-fix.Qds28f4n/Trailing.lean:324:0: error: Expected a single final body <input>:31:0: expected end of input
```

### EOF setup for command

```bash
cp sketches/frontier_tracks/track93_leap16e_blind_permutation_2p2611n/Audit.lean "$scratch/Trailing.lean"
printf '\n#check Nat\n' >> "$scratch/Trailing.lean"
```

Passed · 0 stdout bytes · SHA-256 `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`

```text
```

### Strict elaboration with trailing command

```bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0 env LEAN_NUM_THREADS=1 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true "$scratch/Trailing.lean"
```

Rejected as expected · 130 stdout bytes · SHA-256 `b264aa8271a0e55764b10665f24435348a5d9ad7eb07590577ebc1663d744a22`

```text
/tmp/track93-fix.Qds28f4n/Trailing.lean:324:0: error: Expected a single final body <input>:31:0: expected end of input
Nat : Type
```

### Runtime audit with trailing command

```bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0 env LEAN_NUM_THREADS=1 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --run "$scratch/Trailing.lean"
```

Rejected as expected · 130 stdout bytes · SHA-256 `b264aa8271a0e55764b10665f24435348a5d9ad7eb07590577ebc1663d744a22`

```text
/tmp/track93-fix.Qds28f4n/Trailing.lean:324:0: error: Expected a single final body <input>:31:0: expected end of input
Nat : Type
```

### EOF setup for comment

```bash
cp sketches/frontier_tracks/track93_leap16e_blind_permutation_2p2611n/Audit.lean "$scratch/Trailing.lean"
printf '\n/- nested /- final -/ comment -/\n' >> "$scratch/Trailing.lean"
```

Passed · 0 stdout bytes · SHA-256 `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`

```text
```

### Strict elaboration with trailing comment

```bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0 env LEAN_NUM_THREADS=1 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true "$scratch/Trailing.lean"
rm -r "$scratch"
```

Passed · 88 stdout bytes · SHA-256 `5277df53e211f8924c270b48d7a3ed1fa95cd34634d684580cf0df075201c332`

```text
PASS 182 kernel signatures match BRIEF.md
PASS 9 ranged definitions reachable from main
```

### Staged whitespace check

```bash
git diff --cached --check
```

Passed · 0 stdout bytes · SHA-256 `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`

```text
```

### Isolated type and reachability mutations

```bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0 env LEAN_NUM_THREADS=1 lake env bash -e <<'CHECK'
set -eu
root=$PWD
d=sketches/frontier_tracks/track93_leap16e_blind_permutation_2p2611n
stage=sketches/blueprints/leap_16e_blind_permutation
mod=RhoFloor/Frontier/Track93Construction
audit=$d/Audit.lean
scratch=$(mktemp -d /tmp/track93-mutations.XXXXXXXX)
trap 'rm -rf "$scratch"' EXIT
mkdir -p "$scratch/$d" "$scratch/$stage" "$scratch/RhoFloor/Frontier" "$scratch/out"
cp "$d"/* "$scratch/$d/"
cp "$stage"/{LEAP_REPORT.md,probe_leap16e.py} "$scratch/$stage/"
cp RhoFloor/Frontier/Track93*.lean "$scratch/RhoFloor/Frontier/"
cp -r .lake/build/lib/lean/RhoFloor "$scratch/out/"
cd "$scratch"
export LEAN_PATH="$scratch/out:$LEAN_PATH"
strict() { lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true "$@"; }
expect_failure() {
    local reason=$1
    shift
    if "$@" >stdout 2>stderr; then echo "Unexpected success"; exit 1; fi
    cat stdout
    grep -F "$reason" stdout stderr >/dev/null
}
for change in arithmetic auditOpaque libraryOpaque; do
    cp "$root/$audit" "$audit"
    cp "$root/$mod.lean" "$mod.lean"
    reason='Unreachable definition'
    case $change in
        arithmetic)
            sed -i 's/793:ℝ/793:ℕ/' "$mod.lean"
            reason='Explicit kernel type or BRIEF.md mismatch at RhoFloor.Track93.baseline_slack' ;;
        auditOpaque) sed -i '/^def main/i private opaque dead : Nat := 23' "$audit" ;;
        libraryOpaque) sed -i '/^theorem baseline_slack/i private opaque dead : Nat := 23' "$mod.lean" ;;
    esac
    strict -o "out/$mod.olean" "$mod.lean"
    strict -o out/RhoFloor/Frontier/Track93.olean RhoFloor/Frontier/Track93.lean
    expect_failure "$reason" strict "$audit"
    expect_failure "$reason" strict --run "$audit"
    if [[ $change == arithmetic ]]; then
        # Exercise main independently of the earlier elaboration failure.
        sed '/^run_cmd do/,$d' "$audit" > Runtime.lean
        expect_failure "$reason" strict --run Runtime.lean
        echo 'PASS independent runtime digest rejection'
    else
        expect_failure "unused declarations ['dead']" python3 -W error -B "$d/verify_track93.py"
        echo "PASS Python unused declaration rejection for $change"
    fi
done
CHECK
```

Passed · 1444 stdout bytes · SHA-256 `7b9ad3f7b070d4e35629b6467ce8862fc0fca9060e6b462435adeb35fbe8307f`

```text
sketches/frontier_tracks/track93_leap16e_blind_permutation_2p2611n/Audit.lean:324:0: error: Explicit kernel type or BRIEF.md mismatch at RhoFloor.Track93.baseline_slack
sketches/frontier_tracks/track93_leap16e_blind_permutation_2p2611n/Audit.lean:324:0: error: Explicit kernel type or BRIEF.md mismatch at RhoFloor.Track93.baseline_slack
PASS independent runtime digest rejection
PASS 182 kernel signatures match BRIEF.md
sketches/frontier_tracks/track93_leap16e_blind_permutation_2p2611n/Audit.lean:325:0: error: Unreachable definition _private.sketches.frontier_tracks.track93_leap16e_blind_permutation_2p2611n.Audit.0.dead
PASS 182 kernel signatures match BRIEF.md
sketches/frontier_tracks/track93_leap16e_blind_permutation_2p2611n/Audit.lean:325:0: error: Unreachable definition _private.sketches.frontier_tracks.track93_leap16e_blind_permutation_2p2611n.Audit.0.dead
PASS Python unused declaration rejection for auditOpaque
PASS 182 kernel signatures match BRIEF.md
sketches/frontier_tracks/track93_leap16e_blind_permutation_2p2611n/Audit.lean:324:0: error: Unreachable definition _private.RhoFloor.Frontier.Track93Construction.0.RhoFloor.Track93.dead
PASS 182 kernel signatures match BRIEF.md
sketches/frontier_tracks/track93_leap16e_blind_permutation_2p2611n/Audit.lean:324:0: error: Unreachable definition _private.RhoFloor.Frontier.Track93Construction.0.RhoFloor.Track93.dead
PASS Python unused declaration rejection for libraryOpaque
```
