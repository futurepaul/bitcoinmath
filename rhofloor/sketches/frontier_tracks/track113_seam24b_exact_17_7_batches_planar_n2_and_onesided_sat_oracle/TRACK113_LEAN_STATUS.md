# Track 113 Lean status

**Partial formalization.** The [master theorem](../../../RhoFloor/Frontier/Track113.lean)
combines 230 public theorems in 22 library submodules. Including the master,
23 modules contain 871 kernel declarations, 311 private. The [brief](TRACK113_BRIEF.md)
contains every checked signature. The [proof draft](TRACK113_PROOF_DRAFT.md)
explains the interface assumptions. The audit counts the whole library and
then the closure of the master separately. Audit infrastructure is outside
the library count.

## Provenance and referee corrections

The parent of these additions is `9305aadafa865d320fd01a88999916a522df88ad`
on `explore/seam-24b-unrestricted-nonneg-volume-amplification-and-sat`.
Its parent is `b83ebaee33c72235da140740cfe4d1316bff9f96`.
The earlier Seam 23B paper is fixed at commit
`1cfca174e0e6071c7e617c7b6567f07ed177ae3c`. From the repository root use

```sh
git show 1cfca174e0e6071c7e617c7b6567f07ed177ae3c:rhofloor/sketches/blueprints/seam_23b_nonneg_volume_n_closure_and_lower_bounds/SEAM_REPORT.md
```

The two frozen inputs are checked byte for byte.

| Input | SHA-256 |
|---|---|
| [Report](../../blueprints/seam_24b_unrestricted_nonneg_volume_amplification_and_sat/SEAM_REPORT.md) | `831f1cd84058770543db212804b0b6c9c80a8f1fd1fb8841131d01f490f49158` |
| [Probe](../../blueprints/seam_24b_unrestricted_nonneg_volume_amplification_and_sat/probe_seam24b.py) | `23787b582fe455431ecf70c7e912a393d341344cd7ee222957ddb4dff91a2dc5` |
| Full probe stdout | `6b48d07eeb814b2648124a6f382ca3ac55d95ee130f284d1ee3e6023aad94855` |

**P2-1.** One binary wire handles the singleton identity.
`return_counterexample` contracts the equality nodes $[x=i=j]$ and
$[i=j=z]$ to $[x=z]$. `no_return` invokes simplicity for lengths zero
and one, respectively a loop and parallel edges. At length two the
same-copy triple or the fully defined distinct-copy identity product
requires more than two rectangles. This corrects the reasoning at
lines 132–133 without changing the frozen report.

**P3-1.** [Fortnow §6.1](https://lance.fortnow.com/papers/files/open-oracle-survey.pdf#page=4)
asks about NP equal to UP with infinite PH. The stronger original-witness
condition discussed there requires a unique accepting path encoding an
original solution. [HNOS single-valued refinement](https://doi.org/10.1137/S0097539794268315)
allows several accepting paths to print the same original solution.
Even this version has [PH-collapse consequences](https://eccc.weizmann.ac.il/report/1996/027/).
The unique address in this construction supplies only a decision witness.
The oracle argument does not settle the infinite-PH problem.

### Stage 3 corrections to the formalization

The revision starts from `29a5112d1693d4c5db3193bc4c981621dd8676fe`.
The capstone still uses all 230 theorems directly. Removing one definition
accounts for the change from 872 to 871 declarations.

- **P2-1.** The replays count completed checks and assert their totals before
  printing. In isolated copies with refreshed self hashes, shortening the
  return, zig-zag, tree, pivot, ladder or moment loop failed its count check.
- **P2-2.** The 23 listed modules exhaust the `Track113` prefix. A permanent
  control rejects `Track1130.lean` as a sibling. A disk test rejected that
  file and accepted `Track109.lean` with `Track109Helper.lean`.
- **P2-3.** `exact_chain` takes an independent deterministic class and a
  realization hypothesis. A strict Lean example with all counters and only
  the constantly false deterministic language proved strict inclusion.
- **P3-1.** `recover_column` works over a commutative ring. Strict Lean
  examples checked the determinant $-2$ minor with rational half coefficients
  and the complex specialization.
- **P3-2.** For $1\le k\le12$ the ladder replay checks the degree and every
  coefficient of $X^{2^k}-2$ against Eisenstein's criterion at two. It also
  checks both pin layouts and the reduced denominator for each $k$.
  The verifier records $k$ only after all these checks pass and requires
  the exact sequence $1,\ldots,12$. The return, zig-zag, tree, pivot and
  moment replays also verify their completed inputs in order. With the
  self hash refreshed, shifted, duplicated and shortened exponent ranges
  all failed the sequence check.

## Scope by pillar

| Area | Kernel-checked results | Remaining paper or interface obligations |
|---|---|---|
| Exact batches | Signed and positive finite contractions and products, ranks, all four tests, relay identities, arm permutations, center accounting, quotient minimization and tiled witnesses. `diagram_minima` gives the three least prices for all $t>0$ in the component and diagram models. | Extract component counts, cut evidence, chain closures and the incidence model from arbitrary joint tensor graphs. The least-price statements are for the explicit interfaces. |
| Total width | Trace, gate and wire arithmetic, rank given bag factorization, Boolean-minor Cramer bounds, bilinear update, width cost, swap, quadratic drawing cost and conditional circuit barrier. | Construct terminal decompositions, rank bases, arithmetic gate networks and drawings. Supply the signed NP translation for the barrier. |
| Adaptive and planar | KL processing, entropy deficit, exact and robust charges, conditional linear information bound, spectral and cost recurrences, genus and planar inequalities, uniform five-cycle joint-law contradiction, real-exponent fidelity inequality. | Construct the common adaptive experiment and its estimates, RVW rotations and spectral step, selector embedding, recursive graph separator, code family and row estimates. The full family separation remains conditional on these data. |
| Scalars | Path identities, full seven-box layout and irrationality, link equations, degree and denominator bounds, Gram projection, determinant, pivot and character lemmas, independence at Boolean corners. | Translate fixed supports to raw trivalent graphs, prove real closed field transfer, extract the bases and complete all three efficient network compilers. The class chain is parameterized by closure and realization hypotheses. |
| SAT and oracle | Moment bound, common seed, sum and rounding for the indexed census, conditional class equalities, finite differences, smart census, Track 104 isolation calculus, advice quantifier lemma. Recursive oracle, inactive fiber, proof budget and simulation, finite exposure bounds, suppression, summability and conditional separation. | Construct the log-grid sampler and resource-bounded machines, finish the uniform hierarchy transcript argument and instantiate the oracle product measure. The encoding of machines, exposure covers, conditional distributions and selected-path loss estimates are inputs to `oracle_separation`. |

A kernel dependency check measures foundational assumptions. It does not
discharge the mathematical premises in theorem types. The Python replay
is an independent check of finite data and never provides a Lean proof.

## Verification

Use Lean v4.36.0 with the project's locked Mathlib. Run these commands from
the `rhofloor` directory on the Linux build host. The Python driver checks
the cgroup, affinity and Lean thread setting. Its subprocesses inherit the
same scope. The two standard runs include the targeted build, strict
elaboration of every module and [Audit.lean](Audit.lean), and the finite
replays. The control run exercises elaboration and standalone execution.

```sh
track=sketches/frontier_tracks/track113_seam24b_exact_17_7_batches_planar_n2_and_onesided_sat_oracle
run_track113() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 "$@"
}
run_track113 python3 -W error -B "$track/verify_track113.py"
run_track113 python3 -W error -B "$track/verify_track113.py"
run_track113 python3 -W error -B "$track/verify_track113.py" --audit-controls
```

The only build target is `lake build RhoFloor.Frontier.Track113`.
All 24 Lean files are checked with `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`.
Strict elaboration, plain `--run` and strict `--run` of the audit produced
the same four lines with empty stderr. Both standard verifier runs and the
control run exited zero with empty stderr. The wrapper's unit announcement
is outside the captured process streams.

The [verifier](verify_track113.py) enumerates the entire local track,
validates POSIX paths, checks file types and seals the 28 additions.
For its own hash it replaces the 64 hex digits in the self field by zeros.
It constructs the canonical import header from the ordered module list and
compares bytes. Seven anchored numerical records accompany the full probe
stdout digest. The independent replays never import the probe.

The audit checks module ownership, private names, allowed declaration
kinds, ordered signatures, proof bodies, the direct conjunction and both
dependency closures. Two clean runs of the audit must emit exactly the
four consecutive PASS and Closure lines below. The acceptance condition
also requires sealed source bytes, a zero exit status and empty stderr.
A premature stop before the first guard can prevent any Lean check from
running, so a zero exit status alone is insufficient.

The 20 live mutations cover two pre-guard exits, exits before main and
before the final guard, two interpositions, three tails, two namespace
violations, a missing signature, edited signature, type and body, master
and module hashes, the preamble seal, and refreshed seals with local
postulates and opaque declarations. Each runs in both modes. Five
transcript edits in each mode supply ten additional negative controls.

### Standard stdout, identical on runs one and two

SHA-256 `c6dde114f299d2a914d62d04558608205251c772fc870b240e9271360135d26d`

```text
Inventory | 28 sealed additions, canonical header, 2 frozen inputs, CPU 1, 8 GiB, no swap
Frozen probe | exact stdout SHA-256 and 7 anchored records
Gadgets | 32 signed and 32 positive entries, ranks 4/4/3, 24 triples, 1152 promised slices
Cycles | 8776 halves, 24 targets including both fillings, 2896 rejected preimages
Centers | 4 I2 return entries, 256 relay pairs, 2772 active tests, 224 split matrices, 12/24 feasible arms, 48 arm entries, 3125 colorings
Joint CI | 537824 maps, 2624 covering, 0 surviving the forced flip
Planar | 16 swap entries, 511 zig-zag steps, 100 tree budgets, 10000 pivot squares
Scalars | 7 rank-one boxes, 64 cells, 22 private-or-shared ones, 8 overlaps
Ladders | 24 disjoint layouts, 12 Eisenstein polynomials, 12 denominator checks
Census | 2122 postprocessors and answer sets, 4244 drifts, 2048 finite differences
Oracle | 288 paths, 20 fibers, 88 aborts, 636 suppression samples, 64 moments
Lean | targeted build, 23 strict modules and strict audit
PASS 23 modules, 871 declarations (311 private)
PASS 230 ordered signatures, kernel types, body hashes and direct proofs
Closure 39916 constants, assumptions #[propext, Classical.choice, Quot.sound]
Closure 39805 constants, assumptions #[propext, Classical.choice, Quot.sound]
PASS Track 113
```

### Control stdout

SHA-256 `8eaeec2c7d953b0db0b71c3a6d89e49bbb4d751eeaebcd59ac10b0f37e7d2d29`

```text
Inventory | 28 sealed additions, canonical header, 2 frozen inputs, CPU 1, 8 GiB, no swap
Controls | 20 mutation families, 2 clean audits, 40 live rejects, 10 transcript rejects
```
