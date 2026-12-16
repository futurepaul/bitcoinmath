# Track 120 Lean status

**Partial formalization of Seam 26B.** The [master](../../../RhoFloor/Frontier/Track120.lean)
has 111 ordered theorem leaves. Its 18 modules contain 586 declarations,
333 private. The [audit](Audit.lean) traverses the whole library and the
master separately. See the [signatures](TRACK120_BRIEF.md) and
[proof draft](TRACK120_PROOF_DRAFT.md) for all hypotheses.

## Custody

The immediate parent of Track 120 is the frozen Stage 1 commit
`7307e8ff6fdf0c6dd21e77c294e20ebfbce5169e`. The pre-Stage-1 base is
`cd5f345cbc8439162ed4c465ac9b5f529ca1aa98`. The branch is
`explore/seam-26b-growing-nonneg-ratio-general-rational-and-infinite-ph-oracle`.
The 23 additions are 18 library sources and five files in this directory.

| Frozen input or output | SHA-256 |
|---|---|
| [Report](../../blueprints/seam_26b_growing_nonneg_ratio_general_rational_and_infinite_ph_oracle/SEAM_REPORT.md) | `632c7d93b897075c91ef6cd90a3f6888b1b5c1325629a0e92f1a977082e279d0` |
| [Probe](../../blueprints/seam_26b_growing_nonneg_ratio_general_rational_and_infinite_ph_oracle/probe_seam26b.py) | `57b38a9c986e90b08c2156b887420ce681024a1b734fa9746090468054b45ca8` |
| Probe stdout | `cd878b7078d844167c96a476454c3b2a4ae2c6d89e3c2ee0b6c062cea1704386` |

## Scope

| Result | Kernel checks | Outside the kernel |
|---|---|---|
| Ratio three and total five-bit gap | Exact cells, all cuts, three-site search, two fork searches, residual equations, degree parity and transfer | Reduction from raw graphs, exhaustive pair and star searches producing the residual evidence |
| Four-bit field gap | Exact coefficient pairs, rational obstruction for all normalized cycles, unit table | Normalization of graph orders and hidden labels |
| Product prices | Tensor identities, fooling products, five-color alternatives, pivot and opposite-slice transfer, incidence arithmetic | Extracting the cuts, pins, post-deletion chain and center data from joint graphs |
| Ambiguity simulation | Nearest-point and bit bounds given matrix data, error margins, order statistic, first passage and exact indicator sum | Constructing and encoding a tight basis, dyadic circuit, certificate encoding and compilation |
| Barriers | Rank bound given coefficient maps, missing-pattern identity, random-check bound, positive and zero fiber laws | Asymptotics, coefficient maps, sparse encoder and network construction |
| Oracle | Well-founded activities, inactive fibers, literal polarity, length and round bounds, local recovery, mass and posterior inequalities, conditional common-oracle theorem | Machine translations, probability space, general switching decoder laws, joint estimates and summability |

Level one permits unrestricted coNP queries with polynomial advice.
Higher-level separation requires a query-length or dependency-depth
bound. Fortnow Problem 6.1 remains open.

## Referee changes

* P2-1 uses a majority tip on a double arm. `incidence_witness` checks
  AA | AB | A → AA | A | empty and the distinction between the trivalent
  center and the bivalent remaining site.
* P2-2 checks every rectangle before contraction and rejects 2576.
* P3-1 keeps the frozen 11,973-case record and independently runs all
  49,152 error vectors on 128 ordered compositions with one to eight
  parts, checking all 4,892,106 nonempty sublists.
* P3-2 normalizes positive-mass fibers only. Zero-mass fibers contribute
  zero.

## Stage 2B verifier coverage

* P2-1 decodes the composition and errors from the sorted values used
  for sublist sums. For each composition an independent stable sort and
  linear scan check the complete ordered sequence of weights, errors,
  indexed values and first-passage lengths.
* P2-2 pins 21 distinct SHA-256 hashes in family order and reads the
  payload back from disk before each of the 63 Lean invocations. A
  separate control substitutes the theorem tail for the assumption tail
  and requires rejection before Lean runs.
* P3-1 records each coin and address while counting posterior worlds
  and checks their exact sequence for all 44 cases.
* P3-2 checks the exact rectangle cells, prefix positions and adjacent
  pairs visited. A one-part composition has zero adjacent pairs. The
  ancestor and forbidden-word checks also verify their full sequences.
* P3-3 checks symlink, reserved-name, sibling and mutation replay order
  with multiplicity. The 11 additional replay controls cover aliased
  values, a wrong passage length, duplicated addresses, three empty
  loops and five changes of order.

## Reproduction

From the Lean v4.36.0 project root with the locked dependencies, run

```sh
track=sketches/frontier_tracks/track120_seam26b_ratio_3_real_rat_unit_gaps_and_poly_ambig
run_track120() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 2 env LEAN_NUM_THREADS=1 "$@"
}
run_track120 python3 -W error -B "$track/verify_track120.py"
run_track120 python3 -W error -B "$track/verify_track120.py"
run_track120 python3 -W error -B "$track/verify_track120.py" --audit-controls
```

The [verifier](verify_track120.py) checks affinity and cgroup limits.
All children inherit the scope. The frozen probe also runs with niceness
at least 10 and a one-GiB address-space limit. The only build target is
`lake build RhoFloor.Frontier.Track120`. Strict elaboration uses
`-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`.
The three command lines are checked against an independent tuple after
completion. Each audit must return zero, with exactly the four audit
lines and empty stderr. A pre-guard stop can bypass all in-file checks.
The verifier therefore requires both byte and transcript seals.

The script reserves the Track120 prefix and checks symlinks through
the script path and all ancestors. It pins the master header and file
bytes, replacing only the 64 digits of its own SELF assignment by zeros
for hashing. A verifier running from a modified trust root cannot
authenticate itself against a coordinated rewrite of all reference
values. The commit supplies the independent source record.

The controls use disposable copies and compiled public and private
outsiders. The expected private name is
`_private.Stray120.0.RhoFloor.Track120.foreign`. Mutation controls
refresh the verifier digest before replaying a changed loop. The three
clean audit runs and 63 live rejects cover all three command lines.

## Standard stdout on both consecutive runs

Both runs exited zero with byte-identical stdout and empty process stderr.
The systemd scope announcement is separate from the verifier streams.

```text
Inventory | 23 sealed additions, canonical header, 2 frozen inputs, CPU 2, 8 GiB, no swap
Frozen probe | exact stdout SHA-256 and 16 anchored records
Tables | 22 rectangle masks, 2576 rejected, 16 field and unit cells, 32 signed, dyadic and both unit cells
Prefixes | 128 ordered compositions of 8, 1 through 8 parts, 49152 error vectors, 4892106 sublists
Projections | 64 flag/address seeds, 512 assignments, 44 exact posteriors
Lean | targeted build, 18 strict modules, 3 sealed audits
PASS 18 modules, 586 declarations (333 private)
PASS 111 ordered signatures, kernel types, body hashes and direct proofs
Closure 27951 constants, assumptions #[propext, Classical.choice, Quot.sound]
Closure 27902 constants, assumptions #[propext, Classical.choice, Quot.sound]
PASS Track 120
```

## Control stdout

The controls exited zero with empty process stderr.

```text
Inventory | 23 sealed additions, canonical header, 2 frozen inputs, CPU 2, 8 GiB, no swap
Rules | 5 invalid CPU reports and 3 noncanonical audit schedules rejected
Coverage | 11 value, address, inner loop and order mutations rejected
Disk | 9 symlinks, 4 reserved names, 12 siblings, orphan rejected
Replay | 63 distinct loop mutations, 2 seed aliases, mask 2576 and out-of-range weight rejected
Controls | 21 mutation families, 3 clean audits, 63 live rejects, 15 transcript rejects
```
