# Track 115 · Lean and verification status

## Custody

The Track 115 immediate parent is the frozen Stage 1 commit `e2250afe1e0a749884103b3d57f822af60b90efc`. The pre-Stage-1 base is `8c8aa4ef6d71f977b50814af282c53db9f37af48`. This track adds 24 library modules and five companion files. It leaves the prior library, configuration, reports and probe unchanged.

| Frozen Stage 1 input | SHA-256 |
| --- | --- |
| [SEAM_REPORT.md](../../blueprints/seam_25a_general_fanout_mc_paired_capp_and_aggregate_pcp/SEAM_REPORT.md) | `a544410bd11047ea16e85c1f164882657c760e9e1dcb957ea6bfc590686e781f` |
| [probe_seam25a.py](../../blueprints/seam_25a_general_fanout_mc_paired_capp_and_aggregate_pcp/probe_seam25a.py) | `8d493d579d94aefbe590889b06ac6d1dd3db721e4e410e5ab5727b86e906f285` |

## Formal boundary

The [master](../../../RhoFloor/Frontier/Track115.lean) directly conjoins 127 existing Track 114 theorems and 152 new public source theorems. The [brief](TRACK115_BRIEF.md) lists the exact signature order. The [proof draft](TRACK115_PROOF_DRAFT.md) supplies the mathematical reductions and separates the following inputs from the checked conclusions.

| Area | Verified statements and hypotheses |
| --- | --- |
| Restriction | Slot paths, disjoint first-root basins, charge and width induction, recursive sealing on every subflat, odd retirement ledger, exact common-zero degree sum and the uniform deficit. The continuation syntax represents a compiled graph. Constructing this syntax for a concrete circuit and supplying a dispersing family are paper inputs. |
| Wide correction | Greedy prefix spans, causal graph reconstruction from local pin and gate hypotheses, common-flat projection and rank tradeoffs. Formal flat construction with graph witnesses and the asymptotic growth estimate for a specified rank function are supplied separately. |
| Simultaneous quadratics | Pinning, cubic pivot and wedge injections, four-case arithmetic, existence for the displayed gates given the chart counts, and the finite leading bound. The conditional counts for uniform restrictions use the paper geometry. Enumeration supplies the dimension-three and dimension-four numerators. |
| Counting | Exact finite Walsh identities, quadratic pivots, cyclic and unary prices, joint mask uniqueness and phase, moment inequalities, binary ceilings and induction on arbitrary exposure trees including the empty program. Elimination schedules, lowering from general programs to these trees, and polynomial overhead and space are algorithmic arguments. |
| Transfer | The hierarchy, simulation class, projected-PCP gap and canonical word membership are explicit hypotheses. A finite description family witnesses consistency of the interface. The [Williams reference](https://people.csail.mit.edu/rrw/improved-algs-lbs2.pdf#page=8) is printed page 7, PDF page 8. No complexity-class separation is asserted unconditionally. |
| Additive | Majority and separate marginal errors, rare monomial counts, moment iteration, determinant parity and exact independent column count, and an adaptive hidden-slice adversary. The product estimate uses an explicit grouping equivalence. Degree two in the minimal witness gives sign gap one and total variation one half. |
| Verification | Rational support covering, prefix tests, adaptive extension, hash orthogonality, flips, squared weights and averaging, cell inversion and filling, nonnegative local minima and quotient conflict checking, hierarchy implication and filtered splicing. Conditional expectation evaluation, list generation and multitape sort implementations are paper algorithms. The fast-class premise is explicit. |

The frozen probe's 2,294 checks use a shared simulator for two structural constructions, comprising 1,202 ordinary and 1,092 correction calls. The 21,381 audited descriptions have 28,914 compared history leaves. The verifier observes completed calls through CPython monitoring without changing either frozen file. Its separate mask replay always checks the work inequality, including `cut > l`. The block comparisons are `9983/64 < 512` and `9199/64 < 512`. The latter uses dimension four.

## Acceptance contract

Run from the Lean package directory on Linux with Lean and Mathlib v4.36.0 and CPython supporting `sys.monitoring`. The independent wrapper keeps each tool on core zero in an 8 GiB scope with swap disabled. The probe additionally retains nice value 10 and a 1 GiB address-space limit. The shell uses quiet scope creation so unit metadata stays outside the captured streams.

```bash
track=sketches/frontier_tracks/track115_seam25a_shared_root_paired_mc_and_aggregate_verifiers
run_track115() {
  systemd-run --user --scope --quiet -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0 env LEAN_NUM_THREADS=1 "$@"
}
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
run_track115 lake build RhoFloor.Frontier.Track115
for source in RhoFloor/Frontier/Track115*.lean "$track/Audit.lean"; do
  run_track115 lake env lean "${strict[@]}" "$source" || exit 1
done
run_track115 lake env lean --run "$track/Audit.lean"
run_track115 lake env lean "${strict[@]}" --run "$track/Audit.lean"
run_track115 python3 -W error -B "$track/verify_track115.py"
run_track115 python3 -W error -B "$track/verify_track115.py"
run_track115 python3 -W error -B "$track/verify_track115.py" --audit-controls
```

The mandatory acceptance test combines the source SHA-256 of [Audit.lean](Audit.lean), exit zero, empty stderr and the exact four-line stdout below, including its final newline. The audit source digest is `1b26f78be64c5643a8aac64f599a0f0a9bddd197f3ec80fa35f24479a3e95655`. Anchor the verifier itself to the reviewed commit. Its normalized self-digest detects drift and cannot authenticate a coordinated replacement of the checker and all its pins.

An early `#exit` before the first guard can prevent execution of every in-file check. A dummy main can even exit successfully under `--run`. The external contract rejects both, and also rejects substituted source paired with a copied good transcript. After the guard, the in-file source check, final parser check, seal, declaration allowlist, private-name normalization and two dependency traversals apply. In controls, local assumptions and opaque declarations receive fresh source seals so rejection tests the declaration policy. All negative files are created in temporary directories.

The targeted build and strict elaboration of all 24 modules passed without warnings. Strict audit elaboration, plain run and strict run produced the same output.

```text
PASS 24 modules, 488 declarations (133 private)
PASS 279 ordered signatures, kernel types, body hashes and direct proofs
Closure 30503 constants, assumptions #[propext, Classical.choice, Quot.sound]
Closure 30380 constants, assumptions #[propext, Classical.choice, Quot.sound]
```

The [verifier](verify_track115.py) checks a closed track inventory alongside sibling tracks with masters. It reserves every basename beginning with `Track115`. Frozen stdout has a pinned deterministic prefix and a pinned complete form with variable RSS normalized. CPU time is observed separately and must be finite and positive.

## Completed replay inputs

The P3-1 follow-up to `bdb59553e3a2b9eee8ed8e970cbf9a94e9fbbf43` changes only the verifier and this record. The Lean sources, audit, brief, proof draft and frozen inputs keep their original hashes. The transcripts below were checked with CPython 3.14.10.

Each replay driver compares the keys returned by its case helpers with a separately enumerated domain. For each history leaf the verifier checks the two traces, fixed differences and reduced assignments for each input, then requires the completed input list to equal `[0, 1, 2, 3]`. The 613 leaves contribute exactly 2,452 evaluations. The signed verifier returns the seed used for its fixture after checking cylinders, shifts, cells, prescriptions and penalty words. The returned seeds must run from 0 through 95 in order.

## Normal runs

Two consecutive runs returned zero with empty stderr and byte-identical stdout.

The 704-byte stdout has SHA-256 `095c9548305cb315f2706779757e8bc2a48f760f2535b8693fb71de12e4057d9`.

```text
Inventory | 29 additions, 24 modules, 2 frozen inputs, canonical imports
Clocks | 5488 dispatch cases, exact powers and late-success discount
Structure | 4166 slot graphs, scaled probabilities 9983/64 and 9199/64
Reverse | 300 work checks, 141 guess-only, 32 dual-stream
History | 288 descriptions, 613 fixed/reduced/actual comparisons, 2452 inputs, 99 late successes
Sampling | 66064 determinant checks, sign gap 1 and total variation 1/2
Additive | 256 unequal-image prediction comparisons
Verifiers | 96 signed, cell and local tests, 32 tag masks
Frozen replay | 21381 descriptions audited per history, 28914 compared leaves, 1202 ordinary + 1092 correction calls through one simulator
PASS Track 115
```

## Hostile controls

The controls run returned zero with empty stderr. The 44 replay controls comprise 27 shortened, rotated or duplicated driver domains, nine calls with aliased arguments and eight inner mutations. These include skipping every history input and replacing seed 95 with seed 0 via `seed % 95`. Each mutant passes inventory with a refreshed normalized self-digest before the designated replay assertion rejects it.

The 514-byte stdout has SHA-256 `16c569c5efe7209ea786d0171febd7a905a92e828626bb76e5fa3f7b5966c6fe`.

```text
Inventory | 29 additions, 24 modules, 2 frozen inputs, canonical imports
Inventory controls | 9 symlinks, reserved prefixes, orphan and sibling coexistence
Replay controls | 44 refreshed-SELF mutations rejected
Frozen replay | 21381 descriptions audited per history, 28914 compared leaves, 1202 ordinary + 1092 correction calls through one simulator
Probe controls | 500-digit CPU overflow, zero, suffix, truncation and false counts rejected
Audit controls | 3 positives, 16 families, 48 rejections
PASS Track 115
```
