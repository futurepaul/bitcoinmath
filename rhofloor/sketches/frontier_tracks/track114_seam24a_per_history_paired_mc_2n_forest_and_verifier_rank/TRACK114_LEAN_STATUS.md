# Track 114 · Lean and verification status

## Source boundary

The immediate parent of the original Track 114 commit is the frozen
Stage 1 commit `9b762e673b71f418b9977796ffbfc0600c6e9356`.
The pre-Stage-1 base is `b83ebaee33c72235da140740cfe4d1316bff9f96`.
There are 44 additions, comprising 39 library modules and five files in
this directory. Neither the package configuration nor the top-level library
imports change. Use the targeted master module for this standalone track.

| Frozen input | SHA-256 |
| --- | --- |
| [SEAM_REPORT.md](../../blueprints/seam_24a_paired_mc_past_1p5n_and_low_corr_pcp/SEAM_REPORT.md) | `a0e6ca27ce4c67a74fc0b502748d1492454ec29635251e9b7254e4ad6bfb838f` |
| [probe_seam24a.py](../../blueprints/seam_24a_paired_mc_past_1p5n_and_low_corr_pcp/probe_seam24a.py) | `80cc534b4b553e42b3d0c73f9dcb6654b1302573ab97e40b3955af7dcacd41ce` |

Seam 23A is pinned at `94e1aeb17ceae27ab34c35e030a48248b15fd878`.
The frozen report's line 20 relative link resolves on `main` at the
integrated Track 110 revision `27a5a1a1554af9abe94df553a0796defffb8734f`.
The branch used here lacks that directory. Common finite lemmas were
adapted into the new namespace from that revision. The audit and inventory
design follow Tracks 110 and 111.

## What the kernel checks

The [brief](TRACK114_BRIEF.md) contains the ordered, rendered signatures.
The [proof draft](TRACK114_PROOF_DRAFT.md) gives the surrounding argument.
The master is a conjunction of all 231 public source theorems, each used
directly once. The library has 685 distinct kernel declarations, of which
185 are private. The closure check traverses types and bodies, constructors
and recursor rules. It checks the whole inventory and the master separately.
The assumption allowlist applies to the union of dependencies. Individual
declarations may use fewer assumptions.

| Area | Kernel statement and boundary |
| --- | --- |
| Fourier and branching | Finite transform identities, polar restriction, rank bounds, actual powered inequalities, counting recursions, minimax and both retuning obstructions. The budget theorems count branches under the stated rank losses. |
| Reverse scan | Uniqueness and phase cancellation, formal free-bit injection, potential on a disjoint tree with halving forks and persistent forced fibers, Hölder on an information-coordinate chart, small-zero enumeration and ceiling dispatch. The realization of each algorithmic tree and chart by elimination is a paper step. |
| History | Rank and uniform-slice lemmas, fixed-difference cell equivalence, representations in fresh and inactive rows, pinned trace sum, character folding, and an induction on the four exposure transitions. The program-to-tree construction and orientation of all operand lists are described in the draft and tested independently. |
| Sharpness | Both real brackets and the unique root, translated checkpoint witnesses, polynomial-loss lower bound and matching tree upper exponent. This addresses the specified minimum budgets. A specialized counter could exploit the checkpoint syntax. |
| Transfer | Conditional simulation theorem over an abstract description family with an evaluation map. Inputs include the unary hierarchy, the near-linear simulation with this scorer, the AC0 PCP gap, and membership of the canonical word in the chosen class. There is no formal Turing-machine runtime or proof of the cited complexity theorems. |
| Quadratic prefix | Two-point and derivative pins, binary plane criterion, pivot injections, conditional counting and union bound, cut asymptotics, projection and injectivity. The random tape theorem takes per-step shrink and chart/exception coverage as explicit hypotheses. The reduction from random affine forms to those counts and the ordered suffix wiring are paper arguments. |
| Tags | Width, greedy disjoint triples, lifting via projections and preservation of disagreement counts on the guarded zero section. The concrete AND chain is replayed independently. |
| Forest | The input is an ordered ancestor cone and a forest of product occurrences with arbitrary affine leaves and readout. The slot graph is decomposed into this representation on paper. The kernel proves retirement with bypass, the codimension bound, the constant-subflat theorem including degrees zero and one, logarithmic growth and the uniform deficit. The explicit polynomial-time disperser is a supplied family. |
| Verification | Rank loss and averaging for arbitrary linear maps, conditional hierarchy obstruction, reference inequality, intersection dimension, product factorization, adaptive state induction, Hamming packing, entropy and squarefree dimension. The sparse-address machine simulation is an input. Splicing uses arbitrary witnesses and counts over disjoint regions. |

The main complexity comparisons use the statements attributed in the frozen
report to Williams, Ben-Sasson–Viola, and Braulov et al. / Li–Zhong. The
unrestricted structural lower bound in P is stronger than the conditional
counting transfer. The coefficient two requires the fan-out restriction or
a sublinear ancestor closure. No unrestricted improvement past 3/2, lower
bound on the time of all counters or exclusion of description-aware verifiers
is asserted.

## Referee corrections

* The kernel and independent Python checks both prove
  `2^8561 * 47628^8000 > 100000^8000`. The theorem `small_zero_log`
  then uses the separate power of 147628 to give the binary logarithm bound.
* The two 23A revisions above pin the comparison even on the older base.
* Probe lines 1227–1237 test formal exposure frequencies with `n = 1`
  and repeated `(2, 2)`. Lines 1250–1256 test realizability via distinct
  second inputs with the common first operand fixed to zero and flipped.
  The independent test explicitly toggles a shared first input for both
  starting values, and separately enumerates formal transcript fibers.

## Reproduction

From the Lean package directory, using Lean and Mathlib v4.36.0, run

```bash
track=sketches/frontier_tracks/track114_seam24a_per_history_paired_mc_2n_forest_and_verifier_rank
run_track114() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 2 env LEAN_NUM_THREADS=1 "$@"
}
run_track114 lake build RhoFloor.Frontier.Track114
for file in RhoFloor/Frontier/Track114*.lean "$track/Audit.lean"; do
  run_track114 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true "$file" || exit 1
done
run_track114 python3 -W error -B "$track/verify_track114.py"
run_track114 python3 -W error -B "$track/verify_track114.py"
run_track114 python3 -W error -B "$track/verify_track114.py" --audit-controls
```

Strict elaboration passed for all 39 library modules and the audit, with
zero warnings. The exact four-line audit transcript follows.

```text
PASS 39 modules, 685 declarations (185 private)
PASS 231 ordered signatures, kernel types, body hashes and direct proofs
Closure 30207 constants, assumptions #[propext, Classical.choice, Quot.sound]
Closure 30087 constants, assumptions #[propext, Classical.choice, Quot.sound]
```

The verifier pins all additions and both frozen inputs by relative path.
Its own digest uses 64 zeros in place of its self-digest. The probe runs
as a subprocess in the same scope with a 1 GiB address-space limit and
niceness 10. The first ten lines are byte-pinned. The last line must match
the full resource grammar with a finite, positive CPU time and positive
peak KiB. Substituting only the CPU and RSS fields with
fixed placeholders gives full-output SHA-256
`9b9096e5b4c5eaa05333913fd0ebcea7b1e279769db27a7114e98f0b67b7205a`.
Independent tests do not import the frozen implementation. The verifier
checks the lexical paths of the script and all inventory directories
before scanning. It reserves the entire `Track114` prefix.

The verifier records each case only after its checks pass. It compares
the completed sequence with the expected identities, including order and
multiplicity. This covers all 3,072 reverse systems, checkpoint sizes
1–6, forest trials 0–179, guarded sizes 1–9, ten trials for each of the
four constant-flat parameter triples and geometry trials 0–479. The
geometry check also pins the ordered inputs generated with seed 154.

### Consecutive default runs

Both stdout captures matched byte for byte, including the final LF.

```text
Inventory | 44 additions, 39 modules, 2 frozen inputs, canonical imports
Powers | dual, cyclic, entropy, both zero bounds and both root endpoints
Local | 64 weight identities, graph transform, 16 clause assignments, reference bits
Reverse | 3072 formal fiber systems including repeated common tests
History | 288 descriptions, 640 exact high/low/actual leaf comparisons
Checkpoints | 6 sizes, formal frequencies and independent translated sources, q=1..6
Structure | cubic kernels, 6 bases, 180 forests, 40 constant flats, 9 guarded circuits
Geometry | 480 shared-rank factorizations and influence embeddings including rank zero
Consistency | adaptive count splices, Hamming packing and Reed-Muller dimensions
Frozen replay | 22581 descriptions audited per history, 3275060 scan leaves, 2446 dual-stream calls
PASS Track 114
```

### Live controls

The inventory controls test a clean copy, symlinks at the library root,
frozen directory and verifier, and stray `Track1140` master and payload
files separately and together. Every replay also tests a 500-digit CPU
field that overflows to infinity.

The clean audit source and the exact transcript are both required, with exit
status zero and empty stderr. Tests run under elaboration and execution.
They cover missing and changed signatures, type and proof hashes, an
imported outsider, a namespace intrusion, a local assumption with a
refreshed seal, an opaque declaration, all four early exit placements,
interposed declarations and commands, trailing input and the integrity
stamp. A pre-guard exit can prevent the in-file guard from running. The
external byte and transcript checks each reject it independently.

```text
Inventory | 44 additions, 39 modules, 2 frozen inputs, canonical imports
Powers | dual, cyclic, entropy, both zero bounds and both root endpoints
Local | 64 weight identities, graph transform, 16 clause assignments, reference bits
Reverse | 3072 formal fiber systems including repeated common tests
History | 288 descriptions, 640 exact high/low/actual leaf comparisons
Checkpoints | 6 sizes, formal frequencies and independent translated sources, q=1..6
Structure | cubic kernels, 6 bases, 180 forests, 40 constant flats, 9 guarded circuits
Geometry | 480 shared-rank factorizations and influence embeddings including rank zero
Consistency | adaptive count splices, Hamming packing and Reed-Muller dimensions
Audit controls | 2 positives, 17 families, 34 rejections
Frozen replay | 22581 descriptions audited per history, 3275060 scan leaves, 2446 dual-stream calls
PASS Track 114
```
