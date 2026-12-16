# Track 119 · Lean status

The immediate parent is the frozen Stage 1 commit
`6a11bcb53ac25ebdbf4c07642a452f4fb714f2c3`. The pre-Stage-1 base is
`cd5f345cbc8439162ed4c465ac9b5f529ca1aa98`. The local branch is
`explore/seam-26a-wide-bypass-mc-propagation-paired-and-global-signed-pcp`.
The 25 additions consist of a master, 19 helpers and five files in this
track directory. No existing file is part of the change.

| Frozen input | SHA-256 before and after |
|---|---|
| SEAM_REPORT.md | `91b02fb35c198c9bbb8b6f8a152f04e24aed20d977affe58ca824f12aa741c81` |
| probe_seam26a.py | `ce43b1aa7ef965e1919a409cdc61858b91fa4acf78d227ec78677b802340b9b7` |
| Probe stdout, all 15 lines | `8e5a0073f6520d0b5c4e7a8951a5259434125a580761073078429e8aa2e589a6` |

## Scope of the kernel check

Lean 4.36.0 with the locked Mathlib dependencies checks the single master
`RhoFloor.Track119.track119_master_capstone`. Its 203 conjuncts are
143 local theorem statements and 60 directly imported proofs. The
[brief](TRACK119_BRIEF.md) records the exact order. The
[proof draft](TRACK119_PROOF_DRAFT.md) gives the paper connections.

* The width conclusion uses forest and suffix certificates, a log-scale
  nonconstancy assumption and the stated eventual budgets. Compiling each
  graph description to the certificates is on paper.
* The triangular programs, clipped quotient ranks, finite-difference pivot
  argument, density intersection and union estimate are formal. The strongest
  plain construction `dense_plain` assumes the one-step stationary survival
  count on each chart. For general width, `dense_construction` assumes the
  exceptional-position decomposition and conditional counts. The expansion
  of general raw private products, conditioning on the growing mask span,
  and the derivation of these probability inputs remain paper arguments.
* Mask and potential theorems use formal scans, coordinate bijections and
  history trees. The exact exponent includes the empty case. Runtime,
  memory, compilation, tape sorting, padding and bit complexity are paper
  analyses. The transfer assumes the hierarchy, simulation, verifier gap
  and canonical-word membership.
* The nonlinear bound uses a decomposition into bounded flat contributions.
  Program-to-flat compilation and the tight general equality example are on
  paper. Grid invariance, integral realization, sparse margins, projection,
  error inequality and rank 101 are kernel results. The hierarchy conclusion
  assumes a fast transcript simulation and the hierarchy separation.
* External inputs are [Braulov et al., PDF page 5](https://arxiv.org/pdf/2612.22834#page=5),
  [Williams, PDF page 8](https://people.csail.mit.edu/rrw/improved-algs-lbs2.pdf#page=8)
  and [Ben-Sasson–Viola, PDF page 3](https://eccc.weizmann.ac.il/report/2014/017/download/#page=3).
  No unconditional complexity-class separation is asserted.

**P2-1.** The dense construction requires at least half the unrestricted
slots occupied. The center of the symmetric distribution has positive mass.
The separate sparse witness has 162 products, no older nonpredecessor
incidences and a cubic obstruction on all 4,094 hyperplanes.

**P3-1.** Final visibility only lowers the certified second bill. The
three-gate regression evaluates both routes on both histories. The signed
sum is zero and one additional active row becomes visible on each path.

**P3-2.** In the frozen probe the preliminary EPS, NU, MU assignment at
line 255 is overwritten at line 257 before use. The new verifier defines
only the effective constants. Replay preserves the original bytes and
runs the extra three-gate regression after the frozen output is complete.

## Reproduction

Run from the Lean package root. The resource wrapper uses CPU 1, one Lean
thread, 8 GiB and no swap. The quiet flag suppresses transient scope IDs.
The verifier wraps every child separately. The frozen replay also sets
a one-GiB address-space bound, raises niceness and checks positive finite
process CPU time outside the deterministic transcript.

```bash
track119_scope() {
  systemd-run --user --scope --quiet -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 "$@"
}
track=sketches/frontier_tracks/track119_seam26a_wide_bypass_deg_kill_paired_mc_and_signed_margins
track119_scope lake build RhoFloor.Frontier.Track119
export LEAN_PATH="$(track119_scope lake env printenv LEAN_PATH)"
flags=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
for source in RhoFloor/Frontier/Track119*.lean "$track/Audit.lean"
do
  track119_scope lean "${flags[@]}" "$source"
done
track119_scope lean --run "$track/Audit.lean"
track119_scope lean "${flags[@]}" --run "$track/Audit.lean"
track119_scope python3 -W error -B "$track/verify_track119.py"
track119_scope python3 -W error -B "$track/verify_track119.py"
track119_scope python3 -W error -B "$track/verify_track119.py" --audit-controls
```

The build and strict elaborations passed with zero warnings. The individual
audit runs emitted exactly the four lines beginning with PASS 20, PASS 203
and Closure in the ordinary transcript below. The first closure starts
from every declaration in the modules, the second from the master. Both
visit types and bodies. Audit.lean rejects unexpected local declaration
kinds and scans private names after converting them to user names.
An in-file guard cannot execute if Lean exits before parsing it. The
verifier also requires the byte pin, token check and exact transcript.
Integrity here is relative to the committed verifier and Lean toolchain.

## Ordinary verifier stdout

Both consecutive runs exited 0 with empty stderr and byte-identical stdout.

```text
Inventory | 25 sealed additions, 2 frozen inputs, canonical master, clean paths
Finite | 4094 hyperplanes, 48 exchange seeds, exact powers, bins 0..8, grid rank 101, escapes 7/8
Replay | frozen stdout SHA-256 matched, 21581 descriptions, paired witness 0, visibility 1/2 and 2/3
PASS 20 modules, 527 declarations (158 private)
PASS 203 ordered signatures, kernel types, body hashes and direct proofs
Closure 30455 constants, assumptions #[propext, Classical.choice, Quot.sound]
Closure 30370 constants, assumptions #[propext, Classical.choice, Quot.sound]
Audit | strict elaboration, plain run, strict run verified independently
PASS Track 119
```

## Audit controls stdout

The controls exited 0 with empty stderr. All mutation work was isolated
in a temporary directory or in memory.

```text
Inventory | 25 sealed additions, 2 frozen inputs, canonical master, clean paths
Finite | 4094 hyperplanes, 48 exchange seeds, exact powers, bins 0..8, grid rank 101, escapes 7/8
Replay | frozen stdout SHA-256 matched, 21581 descriptions, paired witness 0, visibility 1/2 and 2/3
Replay controls | 8 CPU values, 4 stdout mutations, 6 noncanonical command lists rejected
Execution controls | 20 distinct empty loops, 4 aliased inputs, 4 altered contracts rejected
Disk controls | 36 symlinks, 7 reserved names, 13 sibling tracks, 27 byte changes, orphan and extra
Audit controls | 3 positives, 48 Lean mutations, 12 transcript mutations
PASS Track 119 audit controls
```
