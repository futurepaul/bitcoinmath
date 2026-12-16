# Track 109 · Lean status and replay

The checked entry point is `RhoFloor.Track109.track109_master_capstone`
on Lean 4.36.0 with the repository's locked Mathlib. See [BRIEF.md](BRIEF.md)
for the 185 component types and [PROOF_DRAFT.md](PROOF_DRAFT.md) for
their mathematical interpretation. The finite cuts, probability spaces,
advice stages and transfer hypotheses are explicit. The raw graph
extraction, machine encodings and the analytic rectangle estimate remain
paper arguments as detailed in the draft.

## Replay from the rhofloor directory

```bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 3 env LEAN_NUM_THREADS=1 bash -lc '
  set -e
  v=sketches/frontier_tracks/track109_seam23b_nonneg_volume_n_closure_and_lower_bounds/verify_track109.py
  t=$(mktemp -d)
  for n in 1 2
  do
    python3 -W error -B "$v" >"$t/$n.out" 2>"$t/$n.err"
    test ! -s "$t/$n.err"
  done
  cmp "$t/1.out" "$t/2.out"
  cat "$t/1.out"
  rm "$t/1.out" "$t/2.out" "$t/1.err" "$t/2.err"
  rmdir "$t"
'
```

The scope launcher prints its own unit identifier outside the captured
streams. The verifier checks CPU affinity, thread count and the cgroup
memory and swap limits before starting subprocesses. It targets
`lake build RhoFloor.Frontier.Track109` and re-elaborates every library
module and the audit with `-DautoImplicit=false`,
`-DrelaxedAutoImplicit=false` and `-DwarningAsError=true`.

[Audit.lean](Audit.lean) compares the recorded rendering, fully explicit
rendering and kernel expression of each component type. It checks the
direct proof constant and definitional equality at every conjunction
leaf. Its module inventory includes private declarations, and the
dependency traversal follows types, theorem proofs, definitions and
recursor rules. The allowed foundation consists of `propext`,
`Classical.choice` and `Quot.sound`. The first command after the imports and
`open` scans the complete source for `#exit`. The final command checks
the source seal, adjacency to `main` and parser exhaustion. It also checks every
local declaration against an allowlist that excludes opaque declarations
and axioms, even when unreachable from `main`. Normal elaboration
checks the imported environment. Standalone execution additionally
imports all components in a fresh environment and repeats the audit.

**Acceptance requires both external checks.** An `#exit` before the
first guard can prevent all in-file checks. With warnings disabled and
a replacement `main`, even a successful `--run` can omit the audit.

1. Verify the exact SHA-256 of `Audit.lean` and scan its raw source for
   forbidden substrings and `#exit` before running Lean.
2. Require success, empty stderr and the exact PASS transcript in strict
   elaboration, plain `--run` and strict `--run`. The sealed stdout block
   below records elaboration from the first signature line through the
   closure line. Both standalone runs must append the entire section
   from the second signature line through that same closure line.

[verify_track109.py](verify_track109.py) pins directory-qualified paths
and hashes, including the status record and a self-hash with the digest
field zeroed. It separately pins both Stage 1 inputs. The inventory is
relative to the Lean root. The track directory must contain exactly
the five sealed regular files. Hidden directories and symlinks are
rejected. Frontier may contain neither a duplicate track basename nor
an extra Track109 module. The verifier compares the master header
literally, then skips line and nested block comments, character literals,
strings and raw strings when scanning for diagnostic commands.
Source controls include a hidden file, a directory symlink,
a duplicate Frontier basename, reversed imports masked by a comment
and exits before the guard with and without a replacement entry point.
The scanner consumes whole identifiers such as `foo!'` and skips the contents
of `«…»`. A standalone `!` leaves the following character literal intact.
Between two uses of `!'"'.isAlpha`, the controls reject a real `#check Nat`
and accept `"#check example here"`. Escaped characters and diagnostic
text in comments and raw strings are also allowed.
Python reachability uses observed function calls with source locations.
The controls include empty named ranges, Boolean and chained comparisons,
replacing decorators and truthiness without invocation. Isolated Lean
mutations use a temporary import path. All three modes must reject
early exits before `main` and before the final guard, changed types
with additional `Nat` or `Real` parameters, an interposed command
and a trailing command. Two further mutations refresh the source seal
before testing rejection of a local opaque declaration and a local axiom.

The independent arithmetic and support checks precede the unmodified
Stage 1 probe. The verifier compares its full report with the block
below. The repeated signature and proof lines are intentional checks in
the two elaborator environments.

### Verbatim stdout

```text
PASS 33 sealed paths, 2 frozen SHA-256 digests, CPU 3, 8 GiB, no swap
PASS 27 source controls and 23 Python controls
PASS 625 polynomial seeds, 96 first-trigger orders/prefixes, 61 dyadic scales
PASS 3 x 16777216 support triples, 24 orders, 4096 batch comparisons
PASS path prior 1/4 vs 1/8, 16 signed identities, 1642 retention tests
Boolean operations: NOT minor, OR minor, allowed [65368, 151, 17]
empty transcripts, uniform singleton rules, pair payments 8192 132 404
monotone group inequalities, first-trigger poison bounds 240 1800
thinning moments: 5 parity laws and 32 binomials, power-of-two targets through 100
log products and distinct-output endpoint patterns 80 6651
symmetric games on all 2 x 2 x 2 matrices 256
affine nonempty and individual isolation laws 1020
hidden-row transcript reconstructions 3072
four-bit table: 16 signed and positive contractions, pair ranks [4, 4, 3]
cycle supports: halves, orbit reps, image, targets, candidates 8776 2344 49680 12 1232
cyclic matrix powers, IP/disjoint ranks through 5, UDISJ maxima [2, 4, 8, 16]
index rectangle laws, exponent comparisons, two-bank junta payments 68 48 550
balanced layout checks 307
cut KL finite, strict, exact equality entropy 551 543 2
product terms, varying mixtures, adaptive leaf entropy 600 100 2.5
Seam 23B finite checks passed
PASS strict elaboration of 28 library modules and exact audit stdout in all 3 modes
PASS 185 kernel signatures match BRIEF.md and explicit type hashes
PASS direct proof constants and isDefEq 185/185
PASS 36 kernel definitions reachable from main
PASS 185 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track109 1 0 1 1 0 1 0
RhoFloor.Frontier.Track109Counting 11 6 17 9 1 10 6
RhoFloor.Frontier.Track109Cycle 21 31 52 2 10 8 31
RhoFloor.Frontier.Track109Exterior 8 1 9 6 0 7 1
RhoFloor.Frontier.Track109Finner 12 3 15 7 1 9 3
RhoFloor.Frontier.Track109Fusion 2 0 2 2 0 2 0
RhoFloor.Frontier.Track109Gadget 8 3 11 5 0 7 3
RhoFloor.Frontier.Track109Games 24 0 24 8 0 12 0
RhoFloor.Frontier.Track109Grouping 5 14 19 3 1 4 14
RhoFloor.Frontier.Track109Information 11 4 15 8 0 10 4
RhoFloor.Frontier.Track109Laws 15 6 21 7 0 8 6
RhoFloor.Frontier.Track109Layouts 11 20 31 7 0 8 20
RhoFloor.Frontier.Track109Moments 13 11 24 5 1 8 11
RhoFloor.Frontier.Track109Oracle 15 3 18 14 0 14 3
RhoFloor.Frontier.Track109Precision 9 0 9 6 0 8 0
RhoFloor.Frontier.Track109Ranks 29 54 83 10 1 19 54
RhoFloor.Frontier.Track109Rectangles 13 8 21 8 2 9 8
RhoFloor.Frontier.Track109Scales 5 1 6 5 0 5 1
RhoFloor.Frontier.Track109Seeds 10 5 15 6 0 8 5
RhoFloor.Frontier.Track109Separators 14 4 18 10 1 11 4
RhoFloor.Frontier.Track109Tables 25 9 34 7 1 10 9
RhoFloor.Frontier.Track109Thinning 7 4 11 4 0 6 4
RhoFloor.Frontier.Track109Transmission 5 3 8 4 0 5 3
RhoFloor.Frontier.Track109Trees 4 3 7 2 1 2 3
RhoFloor.Frontier.Track109Triggers 13 7 20 11 1 11 7
RhoFloor.Frontier.Track109Volume 14 25 39 9 0 9 25
RhoFloor.Frontier.Track109Width 13 18 31 11 1 11 18
RhoFloor.Frontier.Track109Witnesses 9 3 12 9 0 9 3
PASS 28 modules 573 entries 327 public 246 private, 573 distinct kernel names
PASS 185 source components + 1 capstone, 22 private source theorems, 45 public helpers
PASS direct proof constants and isDefEq 185/185
PASS 96 kernel definitions reachable from RhoFloor.Track109.track109_master_capstone
Closure 33477 constants, assumptions #[propext, Classical.choice, Quot.sound]
PASS 24 audit rejections across all 3 modes
PASS 21 verifier functions invoked
```
