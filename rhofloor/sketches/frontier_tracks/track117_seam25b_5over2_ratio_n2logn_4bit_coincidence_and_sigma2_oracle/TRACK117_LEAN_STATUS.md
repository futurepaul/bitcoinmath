# Track 117 Lean status

**Partial formalization of Seam 25B.** [The master](../../../RhoFloor/Frontier/Track117.lean)
combines 202 public theorem components in a balanced conjunction. The
39 library modules include 589 declarations, 206 private. The audit itself
is separate. The [ordered signatures](TRACK117_BRIEF.md) and
[proof draft](TRACK117_PROOF_DRAFT.md) give the hypotheses and scope.

## Custody

The immediate parent of Track 117 is the frozen Stage 1 commit
`5d7c18ae2a975f0713cbd2125d45e6e555be8bbc`. The pre-Stage-1 base is
`8c8aa4ef6d71f977b50814af282c53db9f37af48`. All 44 tracked changes are
additions on `explore/seam-25b-unrestricted-nonneg-volume-5cycle-lift-and-sat-ph`.

| Frozen item | SHA-256 |
|---|---|
| [Seam report](../../blueprints/seam_25b_unrestricted_nonneg_volume_5cycle_lift_and_sat_ph/SEAM_REPORT.md) | `65340600e234fe8b555ee972755258e7c2e77aee878851b837dc3418952df242` |
| [Probe](../../blueprints/seam_25b_unrestricted_nonneg_volume_5cycle_lift_and_sat_ph/probe_seam25b.py) | `4450f192f32f880de6f0506df241bcbe63e2b7da9bc0ad4b2e092aa3b758cdc1` |
| Probe stdout | `37383b6d094067c7ea7bd087ee3f4d46f977e734236913a198e081a6c8415291` |

## Referee corrections

* **P2** applies the distance bound to the even-length systematic code.
  The unpinned odd predicate accepts $0^{2m+1}$ and $0^{2m}1$ at distance
  one. See `odd_distance_one`.
* **P3** restricts terminal positivity to the final basis cone.
  `quadratic_basis` and `cone_counterexample` check the positive element
  $10/7-\sqrt2$ and its negative image $-1/14$ under coordinate averaging.
* **P3** requires the independent contraction to check signed and unit
  ranges locally. The verifier checks both masks at every input. The
  refreshed self-hash control injecting `t = u = 2` at input three must
  fail on the range assertion.

### Stage 2B verifier corrections

The verifier changes after `5fb8d5a3314bcac9234b16a96a62a18e6f0a97fa`
leave the Lean sources, brief, proof draft and frozen inputs unchanged.

* **P2** checks the planned commands and the arguments of completed audits
  against three independently specified command lines. Each clean run must
  cover all three exactly once. The live rejection and edited transcript
  checks must cover their full products with these modes.
* **P3** checks the completed disk controls against nine distinct symlink
  paths, four reserved names and the master and example pairs for tracks
  109–116 and 211. Each of six replay loops must reject a shortened,
  shifted and duplicated sequence, with 18 distinct script hashes. Each
  audit mode must report the public outsider `RhoFloor.Track117.extra`
  and the private outsider `_private.Stray117.0.RhoFloor.Track117.foreign`.

The following isolated edits each had a refreshed normalized self-hash,
passed inventory and exited with status 1 at the indicated check.

| Edit | Invocation | Failed check |
|---|---|---|
| Repeat strict elaboration three times | Standard and `--audit-controls` | Audit modes |
| Repeat shortening in place of duplication | `--audit-controls` | Distinct loop mutations |
| Skip the sibling loop | `--audit-controls` | Sibling coverage |
| Repeat `Track1170.lean` in place of `Track1170Payload.lean` | `--audit-controls` | Reserved-name coverage |

## What the kernel proves

| Area | Checked | Remaining obligations |
|---|---|---|
| Codes and joint laws | Fiber and Hamming ball bounds, diagonal generator against the trivalent slot model, prefix quantifiers, XOR block costs, pair selection, common varying component, product law | Raw graph translation, asymptotic compiler, complexity of prefix search, sparse linear encoder and trimming construction |
| Five inputs | Two contractions, 15 cuts, packed three-site and outside-cycle tests, complete packed center test for the 30 normalized orders, least prices 10 and 25 in the reduced models | Derive the reduced predicates and witness membership for arbitrary tensor multigraphs |
| Four inputs | Packed classification counts, both named upper witnesses, obstruction identities and conditional transfer of minima | Rank-to-rectangle and graph conversion, weighted cycle enumeration and remaining upper witnesses. The finite search runs in Python |
| Scalars | Positive basis construction, fixed-space rational matrix chain, terminal functional, counterexample, local projection and quadratic identities | Trivalent compiler, variable-field chain and polynomial span budget for towers |
| Adaptive oracle | Address recovery, inactive fibers, path and history arguments, enumeration, switching bound given decoder laws, transcript product, moment and tail inequalities, conditional separation | Construct the oracle probability space, machine translations, switching decoder and joint exposure estimates in `stageBound` |
| Side prediction and books | Envelope thinning, side margin, short tournament advice, complementation test, decreasing-length book elimination for commutative-ring transcript sums | Ticket and machine compilers, uniform collapse and infinite oracle diagonalization |

The class separation is conditional in Lean. Fortnow Problem 6.1 on an
infinite polynomial hierarchy with NP equal to UP remains open here.
The two oracle arguments concern different worlds. The five-bit ratio
requires binary wires. The four-state tree attains price ten if the
internal indices are enlarged without changing the charge.

## Acceptance

Use Lean v4.36.0 and the locked packages. From the project’s `rhofloor`
directory on Linux run the following commands.

```sh
track=sketches/frontier_tracks/track117_seam25b_5over2_ratio_n2logn_4bit_coincidence_and_sigma2_oracle
run_track117() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 2 env LEAN_NUM_THREADS=1 "$@"
}
run_track117 python3 -W error -B "$track/verify_track117.py"
run_track117 python3 -W error -B "$track/verify_track117.py"
run_track117 python3 -W error -B "$track/verify_track117.py" --audit-controls
```

The [verifier](verify_track117.py) checks the cgroup, affinity and thread
setting. Its child processes inherit that scope. The frozen probe also
receives niceness at least 10 and a one-GiB virtual memory limit. The only
build target is `lake build RhoFloor.Frontier.Track117`. Each module and
[Audit.lean](Audit.lean) must pass strict elaboration with
`-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`.
The audit runs in strict elaboration, plain `--run` and strict `--run`.

Acceptance requires all source SHA-256 values including the normalized
self-hash, the canonical master header, a zero exit status, empty stderr
and exactly the four consecutive PASS and Closure lines below for each
audit. The first Lean guard rejects the early-exit token anywhere in the
source. A stop before that guard can bypass all later commands, even
with a successful return code. This is why source and transcript checks
are both mandatory. The two pre-guard controls test that condition in
every mode. The other live cases cover parser boundaries, outsiders
including a private import, changed signature and kernel pins, and
refreshed preamble seals with local assumptions and opaque constants.
The library inventory and the master are traversed separately.

The verifier seals every file of this track and both frozen inputs.
It zeroes the 64 digits of the self field for the verifier hash.
It reserves the full Track117 prefix, accepts other numbered tracks
above 105 with their own master, and checks all directory ancestors
and the script itself before replay. Completed replay keys are checked
in order. Scratch controls use temporary directories.

Both standard runs exited zero with identical stdout and empty stderr.
The control run exited zero with empty stderr. Scope announcements
are outside the captured process streams. The hashes include the
final newline in each transcript.

| Invocation | Stdout bytes | Stdout SHA-256 |
|---|---|---|
| Standard, both runs | 758 | `3b62f76fbb77b7ff9033d11585a69526b273151347aee212894bd7c636118175` |
| `--audit-controls` | 323 | `59b091fddc1e72de063a0b7ef1dd01d504c730c21a77620b5470342a70f93891` |

## Standard stdout on both runs

```text
Inventory | 44 sealed additions, canonical header, 2 frozen inputs, CPU 2, 8 GiB, no swap
Frozen probe | exact stdout SHA-256 and 12 anchored records
Promise | 32 direct 11-wire and signed contractions, 15 fooling cuts
Codes | 512 distinct systematic generators, odd distance 1, cone image -1/14
Census | 402 orbits, 87 hard, 65536 tables, 6=2602 7=11910 12=40104 17=10920
Prediction | 16 exact side margins
Lean | targeted build, 39 strict modules, 3 sealed audits
PASS 39 modules, 589 declarations (206 private)
PASS 202 ordered signatures, kernel types, body hashes and direct proofs
Closure 24479 constants, assumptions #[propext, Classical.choice, Quot.sound]
Closure 24415 constants, assumptions #[propext, Classical.choice, Quot.sound]
PASS Track 117
```

## Control stdout

```text
Inventory | 44 sealed additions, canonical header, 2 frozen inputs, CPU 2, 8 GiB, no swap
Disk | 9 symlinks, 4 reserved names, siblings accepted, orphan rejected
Replay | 18 refreshed loop mutations rejected, t=u=2 rejected at input 3
Controls | 20 mutation families, 3 clean audits, 60 live rejects, 15 transcript rejects
```
