# Track 118 · Lean status

The baseline for the 25 additions is the frozen Stage 1 commit
`db5a01a3a316593d59ab84cca040ab3c83e62a77`. The pre-Stage-1 base is
`cd5f345cbc8439162ed4c465ac9b5f529ca1aa98`. The branch is
`explore/seam-26c-mixed-oracle-past-3n-once-paid-cuts-and-rare-folded-counting`.
All 25 additions belong to this track. The frozen inputs retain these SHA-256 values.

| Input | SHA-256 |
| --- | --- |
| `SEAM_REPORT.md` | `0c9a1bcdc6873fa812b072cd8e3c23f55f4699a163c5a195092a9bc0a2b486eb` |
| `probe_seam26c.py` | `247a85f8789385c9bba4cff25d5de177558a0ef18dd6c7048a932bd56b137bd3` |

## What Lean checks

Lean 4.36.0 checks `RhoFloor.Track118.track118_master_capstone` in
[Track118.lean](../../../RhoFloor/Frontier/Track118.lean).
The [brief](TRACK118_BRIEF.md) lists its 166 components in order,
including the projections of `Compilation` and `Transform`. Read each
component with all its hypotheses. The [draft](TRACK118_PROOF_DRAFT.md)
gives the mathematical arguments and identifies the following boundaries.

* `past_three` proves the eventual strict exclusion uniformly in the oracle
  for each fixed natural $D$ in Track 116's pruned model. It uses the
  mixed bill, suffix and contraction estimates, and menu reconstruction.
  Translating raw DAGs to this ledger and implementing the diagonal
  under an oracle machine clock are paper arguments.
* `containment_separates` gives dense failure, exclusion from P and
  inequality of classes under all-clocks containment, the indicated
  compiler interface and SAT membership in NP. Missing-word search,
  slice restriction, finite instances, spacing and advice elimination
  have separate proofs. The clocked compiler and machine representation
  of bounded-input SAT remain to be instantiated. The result is conditional.
* `dfs_encode` gives the depth-first transcript and its replay.
  `unrestricted_kill` derives the gap for every binary gate bank and
  bare subclass at both prices. Physical wiring of the simultaneous
  library and uniform enumeration costs are on paper. Lean checks
  quotient spanning, accounting, affine and annihilator counts, and
  the weight descent for each fixed family satisfying `Transform`.
* The kernel checks the layer multiplicity calculation, bank histories,
  parity obstruction, histogram recursion, finite drift, collision,
  bootstrap and rate inequalities. Applying them to the actual random
  processes still uses the paper couplings, event probabilities, moment
  hypotheses and asymptotic parameter choices. The zero conclusion in
  `rare_parent` uses the stated walk and retained-support hypotheses.
* `counting_family` constructs a common family with short shift lists
  and proves the finite approximation guarantee for correct answers.
  The kernel checks Toeplitz uniformity, the initial cover, the field
  and Fourier shift calculation, the bit budget and solver polarities.
  Implementing field arithmetic and compiling the three solver calls
  within the stated runtime remain paper obligations.
  Theorem 8 assumes the indicated ordinary solver. For $X=16(b+1)$
  the step bound uses $\lceil\log_2(X^3)\rceil$. At $N=1000$ and
  $s=5000$, this gives $b=150013$ and permits $q=64$.

## Referee corrections

**P2-1.** The exact finite support equivalence and the fallback histogram
require $2^a\ge s+d+2$. At $N=6,s=8,a=4,d=8,D_0=16,H=7$,
`finite_counterexample` proves eight-input parity has $g(p)=7$ and
cannot be produced with that address space. Both upper and lower gate
bounds and invisibility of a parity coordinate are kernel checked.

**P2-2.** Of 1,198 realizations, **571 exhibited affine reuse**. Across
these realizations there were **1,697 crossing affine gate IDs** and
zero nonlinear crossings. The verifier observes the fixed probe's
realizations separately to distinguish the two statistics.

**P3-1.** At scale $2^{96}$ the independent replay starts with
$\lceil 2^{86}\sqrt{h/S}\rceil$. It computes the integer square root
after floor division and adds one exactly when the square times $S$
is strictly below $2^{172}h$. It checks both inequalities and rounds
each subsequent update upward. The explicitly chosen grid in the
draft matches the referee's **25,897 transitions**. The frozen probe
runs separately, unchanged. Its 17 anchored records have stdout SHA-256
`8223830a5aa0a591df5ae0faa8e07e977ef807eeda20855d7dbdef811715d4c8`.

## Acceptance contract

The source inventory pins all other files, both frozen inputs and a
normalized verifier digest with the single `SELF` value zeroed. The
committed bytes are the trust anchor. Paths must agree with strict
resolution including every ancestor. The verifier checks the reserved
prefix, sibling masters, the exact import header and the identities
and multiplicities of executed cases. It compares the actual argument
vectors of all three audit invocations against an independent sequence.

* For each oracle, the verifier checks all four description and output
  pairs, the exact image of three-bit integers and the least missing
  word. The search result must also complement the low oracle bit.
* For each graph and mask, a second contraction consumes the mask by
  division, relabels the endpoints and checks the surviving edges in
  order, including loops and repetitions. The verifier pins the SHA-256
  of all 40,192 input and quotient records.
* For all 413 fallback cases, permutation counts check both products.
  The forward difference of the rising product gives an independent
  weighted sum. The sums must total **12,826,081,329,488**.

The replay controls replace the oracle image with the description keys,
reverse the edges during mask filtering and substitute the current
product for the successor in the weighted sum. Each mutation must pass
the refreshed source seal and fail its corresponding result check.

The audit begins with a command guard. Acceptance also requires the
external SHA-256 `2ab68d3846d71fff4ef8ccf835980d4ba17baa8eced7576b2150d02e73e016f3`,
the source token check, exit zero, empty stderr and byte-exact output.
This also covers an early exit before any in-file guard can execute.
The audit checks local declaration kinds and namespaces including
private names, declaration counts, ordered types and bodies, direct
proof references, and both dependency closures. Each closure uses
exactly `propext`, `Classical.choice` and `Quot.sound`.

## Reproduction

Run from `rhofloor`. All child processes inherit the enclosing scope.

~~~bash
run_track118() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0 env LEAN_NUM_THREADS=1 "$@"
}
d=sketches/frontier_tracks/track118_seam26c_past_3n_mixed_oracle_pneqnp_and_folded_tails
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
run_track118 lake build RhoFloor.Frontier.Track118
for file in RhoFloor/Frontier/Track118*.lean
do
  run_track118 lake env lean "${strict[@]}" "$file"
done
run_track118 lake env lean "${strict[@]}" "$d/Audit.lean"
run_track118 lake env lean --run "$d/Audit.lean"
run_track118 lake env lean "${strict[@]}" --run "$d/Audit.lean"
run_track118 python3 -W error -B "$d/verify_track118.py"
run_track118 python3 -W error -B "$d/verify_track118.py"
run_track118 python3 -W error -B "$d/verify_track118.py" --audit-controls
~~~

The targeted build and all strict elaborations passed without warnings.
The three audit invocations produced identical output. Both consecutive
standard runs exited zero with empty stderr and the following identical
stdout, SHA-256 `d6fc626842fb96a82f20221ea3520cd771a289a792292c3024aa8654bbceaa29`.

~~~text
Inventory | 25 sealed additions, canonical header, 2 frozen inputs, CPU 0, 8 GiB, no swap
Independent | 923 graphs, 40192 masks, 16 slices, 3600 Toeplitz seeds, 25897 generating transitions
Independent | 1008 frontier moments, 413 rising products, 32 output names, 256 parity rows
Frozen probe | exact stdout SHA-256 and 17 anchored records
Affine reuse | 571 of 1198 realizations, 1697 affine gate IDs, zero nonlinear crossings
Lean | targeted build, 20 strict modules, three sealed audit modes
PASS 20 modules, 618 declarations (234 private)
PASS 166 ordered signatures, kernel types, body hashes and direct proofs
Closure 33059 constants, assumptions #[propext, Classical.choice, Quot.sound]
Closure 32952 constants, assumptions #[propext, Classical.choice, Quot.sound]
PASS Track 118 verification
~~~

The controls exited zero with empty stderr and the following stdout,
SHA-256 `ed0f9c60234fda6636950656c8f63b837369f60b6a43dd3ec12ad394cb535dca`.

~~~text
Inventory | 25 sealed additions, canonical header, 2 frozen inputs, CPU 0, 8 GiB, no swap
Independent | 923 graphs, 40192 masks, 16 slices, 3600 Toeplitz seeds, 25897 generating transitions
Independent | 1008 frontier moments, 413 rising products, 32 output names, 256 parity rows
Disk controls | 12 links, 4 reserved names, 11 siblings, orphan rejected
Replay controls | 33 distinct resealed mutations, duplicate modes rejected twice
Audit controls | 3 positives, 29 hostile sources, 18 bad process transcripts rejected
PASS Track 118 controls
~~~
