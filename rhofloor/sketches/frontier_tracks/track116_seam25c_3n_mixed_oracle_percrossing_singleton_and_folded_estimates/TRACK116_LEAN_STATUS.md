# Track 116 · Lean and verification status

## Custody

The immediate parent of the Track 116 addition is the frozen Stage 1
commit `e5f8ff9b7f5332f002f30150d661a5d4631b2d4e`. The pre-Stage-1
base is `8c8aa4ef6d71f977b50814af282c53db9f37af48`. The local branch
is `explore/seam-25c-universal-mixed-constant-charged-cuts-and-folded-counting`.
The change consists solely of 27 new Lean library modules and the five
files in this directory. No root imports, existing tracks, package files
or Stage 1 inputs change.

The Stage 2B revision starts from `04a99320fc7eebbe4a0e7044dc34f358c356acb0`.
Only the verifier and this status record change. All Lean sources,
the brief, the proof draft and the two frozen inputs retain their hashes.

| Frozen input | SHA-256 |
| --- | --- |
| [Report](../../blueprints/seam_25c_universal_mixed_constant_charged_cuts_and_folded_counting/SEAM_REPORT.md) | `58a35c7ab0a5f9c7a8dc25c9778944ffacd4cd87ef616abec5d3575bcd9ef165` |
| [Probe](../../blueprints/seam_25c_universal_mixed_constant_charged_cuts_and_folded_counting/probe_seam25c.py) | `a61a4638a7383d7d0d7d348469730f60706877d1e0b8536daa78d54fd6a9d69e` |

## Proof boundary

The [master](../../../RhoFloor/Frontier/Track116.lean) is a conjunction
of 170 direct components in the [brief's order](TRACK116_BRIEF.md).
These include 157 named theorems, ten propositional projections of
`Ledger` and three order instances. The [proof draft](TRACK116_PROOF_DRAFT.md)
explains their use. The formalization follows the finite-model conventions
of Tracks 112 and 114. It has no internal model of Turing machine runtime.

| Area | Kernel checks | Remaining mathematical interface |
| --- | --- | --- |
| Mixed circuits | Graph extraction with loops and multiplicities, entropy inequalities, incidence and marks, representative selection, intervention in both directions, named-leaf encoding and recovery, global integer label choice and one uniform length threshold | The headline uses the pruned `Ledger` presentation. The draft converts a gate DAG into that presentation. No Lean translation from arbitrary Track 112 schedules to ledgers is claimed. The operation count bounds the loop product given the per-iteration allowance. |
| Storage | Column injection, hitting threshold, fresh-coordinate filling, summation, rounded real price and capacity inequality, fixed-clock comparison, exact tower factor | Preserving witness computations, enumerating machines and passing to the infinite oracle follow the erased-tape forcing argument in the draft. |
| Crossings | Exact aggregate use bill, constant stops, gaps, discovery length inequalities, mask evaluation, packet ceiling estimates, multiplicity descent on enumerated boxes, sorting permutation and zero crossings | The encoding and coverage of concrete circuit families by the local lists, implementation of enumeration and the limits for the two scales are paper steps. The order-family theorem consumes the stated index and local code bounds. |
| Conditional support | Disjoint lookup axes, product-image cardinality, triangular translation, dual-bank separation and raw-rank loss, promise degree via Track 112 | Actual layout of the lookup, the post-bank projections and the child patch in the folded syntax are supplied by the constructions in the draft. |
| Counts | First-visit recursion, exact cylinder weighting and retained sum, fallback bootstrap, modular CDF and discrete geometric tail induction, all-length zero floor, both two-slot counts, histogram bounds and modular collision | The first-visit and unfolding couplings, recurrence instantiation for independent fields, half-mask gate budget and limit arguments are on paper. Relative estimates consume the discarded-mass bound. |

The direct ball proof and global label assignment replace the small-ball
walk extraction and the disjoint-cube allocation in the frozen report.
The independent entropy lemmas and earlier merger tests remain audited.
The modular comparison uses a finite recurrence in place of exponential
waiting times. Referee corrections P2-1, P3-1 and P3-2 are recorded in
both accompanying documents. In particular the printer depends on the
enumerator, $257/16$ exceeds 16, and prescribing $M/64$ coordinates
leaves the others unconstrained.

## Exact acceptance contract

The [audit](Audit.lean) checks exact module, private and total declaration
counts, module name digests, ordered signatures, full kernel type hashes,
proof hashes and the direct conjunction tree. It inspects local declaration
kinds using a positive allowlist and normalizes private names before
checking for outsiders. Both dependency traversals require precisely
`[propext, Classical.choice, Quot.sound]` as their combined assumptions.
An individual declaration can use a subset. The two closure lines are
for all roots and the master alone, in that order.

An in-source guard rejects an early exit after the guard starts. A
pre-guard exit can suppress the entire file, including its own seal and
entry point. Acceptance therefore **requires all** of the following.
The source must match SHA-256
`e44f05ccfdb8a0c2e0cb5d17df8b2910f40bc10ced885b91de49d3fd8e5b93bc`,
pass the forbidden-token check, exit zero, have empty stderr and emit
exactly the following stdout including the final newline. The verifier
enforces this contract independently. An exit code alone never suffices.

~~~text
PASS 27 modules, 551 declarations (208 private)
PASS 170 ordered signatures, kernel types, body hashes and direct proofs
Closure 30127 constants, assumptions #[propext, Classical.choice, Quot.sound]
Closure 30025 constants, assumptions #[propext, Classical.choice, Quot.sound]
~~~

[The verifier](verify_track116.py) pins each library file, the audit,
all three Markdown files, both frozen files and itself. In the self
digest only the 64 digits of the unique `SELF` line become zeroes.
It checks lexical paths against strict resolution, rejects links and
unexpected entries, reserves the full Track 116 prefix, and allows
other post-105 families with an existing numeric master. The header is
compared literally. The normalized digest detects drift relative to
this checkout. The commit is the trust anchor against replacement of
both the checker and all of its digests.

Each replay helper returns the family and input it checked. The verifier
compares completed cases with the pinned plan, including order, uniqueness
and per-family counts. For each graph it records each mask after the
contraction assertions and compares the sequence with the complete range.
For $k$ edges there are $\binom{k+5}{5}$ multigraphs and $2^k$ masks per
graph. Summing over $1 \le k \le 6$ gives 40,192 completed mask checks.
The other families check their inner domains too, including guesses,
prefix splits, cuts, packet boundaries, folded inputs and tail steps.

The controls compare twelve distinct symlink targets with an independent
list of repository-relative paths. They run eight resealed copies of the
verifier with a truncated, rotated, extended or duplicated plan, an aliased
shift argument, or empty, reversed or duplicated graph masks. Separate
scratch runs also rejected a cyclic mask shift, substitution of the audit
for the script link, and two public guests under different labels.

The outsider controls require one public and one private theorem. They
check the generated source and the kernel name printed by the audit
after importing each compiled guest. The public diagnostic must name
`RhoFloor.Track116.outsidePublic` and the private one must name
`_private.PrivateGuest.0.RhoFloor.Track116.outsidePrivate`. Other controls
cover an assumption with a refreshed Lean seal, opaque declarations,
changed pins and master hashes, parser tails and early exits in every mode.
Temporary trees are deleted on exit.

The probe runs under the same scope at niceness ten with a 1 GiB
address-space cap. Its stdout has ten fixed lines, SHA-256
`23ecb1d857a4790de11f90894fc42e0eb930db68bab954ff4f81a96a85ba7b79`.
It reports no CPU-time field. An appended overflow-sized CPU value,
a changed counter or a missing newline all fail the transcript check.

## Reproduction

Run from the Lean package directory under Lean and Mathlib v4.36.0.
All child processes inherit the scope, affinity and thread setting.
The system service manager's informational banner is separate from the
verifier's stderr.

~~~bash
track=sketches/frontier_tracks/track116_seam25c_3n_mixed_oracle_percrossing_singleton_and_folded_estimates
run_track116() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 "$@"
}
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
run_track116 lake build RhoFloor.Frontier.Track116
for file in RhoFloor/Frontier/Track116*.lean "$track/Audit.lean"; do
  run_track116 lake env lean "${strict[@]}" "$file" || exit 1
done
run_track116 lake env lean "$track/Audit.lean"
run_track116 lake env lean --run "$track/Audit.lean"
run_track116 lake env lean "${strict[@]}" --run "$track/Audit.lean"
run_track116 python3 -W error -B "$track/verify_track116.py"
run_track116 python3 -W error -B "$track/verify_track116.py"
run_track116 python3 -W error -B "$track/verify_track116.py" --audit-controls
~~~

The original targeted build and all 28 strict file elaborations passed
without warnings. Plain and strict elaboration and both run modes emitted the
four audit lines above. The two consecutive verifier runs exited zero
with empty stderr and byte-identical stdout, SHA-256
`f696d7789e30e0615c950477a3d50c89f14df187e00a734a9fff4acb39fa7ce0`.

~~~text
Inventory | 32 additions, 27 modules, 2 frozen inputs, canonical imports
Independent replay | 3074 identities, 40192 graph masks | graph 923, head 16, labels 4, storage 4, orders 256, cuts 512, packet 8, fold 2, mod 1088, fallback 6, shift 255
Frozen replay | 923 multigraphs, 5339 mixed windows, 5421 histograms, 44 tails, 255 shifts
PASS 27 modules, 551 declarations (208 private)
PASS 170 ordered signatures, kernel types, body hashes and direct proofs
Closure 30127 constants, assumptions #[propext, Classical.choice, Quot.sound]
Closure 30025 constants, assumptions #[propext, Classical.choice, Quot.sound]
PASS Track 116 verification
~~~

The controls run exited zero with empty stderr. Its stdout has SHA-256
`cd863c72410c21e997c57359b0fe93962a760cfd9e043f57777cc72d90112411`.

~~~text
Inventory | 32 additions, 27 modules, 2 frozen inputs, canonical imports
Independent replay | 3074 identities, 40192 graph masks | graph 923, head 16, labels 4, storage 4, orders 256, cuts 512, packet 8, fold 2, mod 1088, fallback 6, shift 255
Inventory controls | 12 symlink cases, 4 reserved names, sibling accepted, 8 resealed replay mutations rejected
Audit controls | 4 positives, 30 hostile source cases, 16 bad transcripts rejected
PASS Track 116 controls
~~~
