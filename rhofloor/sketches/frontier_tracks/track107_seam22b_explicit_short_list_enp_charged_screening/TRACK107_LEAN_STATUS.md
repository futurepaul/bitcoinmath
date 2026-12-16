# Track 107 · Stage 2 verification record

## Reproduction

The branch is `explore/seam-22b-explicit-short-list-enp-charged-screening`.
The base is `91b79b9a7fc393378fa187d0b7212c5652b6fe2f`. Stage 2 adds 23
library sources, an audit, three documents and one verifier. The Lake
configuration and project root imports are unchanged. From `rhofloor`
use Lean 4.36.0 and CPython 3.14.

```bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 bash -lc '
  set -e
  dir=sketches/frontier_tracks/track107_seam22b_explicit_short_list_enp_charged_screening
  lake build RhoFloor.Frontier.Track107
  python3 -W error -B "$dir/verify_track107.py"
'
```

The verifier checks processor affinity, thread count and the cgroup v2
memory and swap limits. Its targeted build, individual elaborations,
foundation query and both audit modes inherit the same scope. The systemd
unit announcement is outside the captured Python output. Two consecutive
runs of the verifier produced the final block below byte for byte with
empty standard error.

## Inputs and checks

```text
629395a5a04ad2c90471b3411224298e50c9c8923796951d6e7559baa33f9a26  SEAM_REPORT.md
ffbf8e5396dad059cc5d010fc063f557dc3f57128346530af87adba999d75f8e  probe_seam22b.py
```

The [frozen directory](../../blueprints/seam_22b_explicit_short_list_enp_charged_screening/)
is checked before any replay. The probe is loaded in a fresh namespace
under a non-main name. Its command-line guard specifies CPU 5 and is
never entered. The verifier calls the finite routines in their original
order on CPU 1. It independently evaluates the one-gate truth tables row
by row, including invalid pointers, and checks the two corrected examples.

The SHA-256 manifest covers every other Track 107 file and records its
line count. The verifier's own digest is computed after replacing the
first occurrence of the digest by 64 zeros. All additions are subject
to the 1,500-line exclusive ceiling and local URL check. The forbidden
case-insensitive substrings are checked on raw Lean sources, including
comments and literals.

### Scanner contract

* The Lean source analysis is adapted from Track 105. It recognizes the
  declaration forms used in this track, strips attributes and comments,
  handles escaped identifiers, characters, explicit indexing proofs and
  qualified names, and tracks nested binder scope and field receivers.
  Top-level diagnostic commands end the preceding declaration body.
  It follows declarations in module import order. The counted source
  definitions include audit helpers and abbreviations. The roots are
  theorem declarations and the audit entry point. The master import list
  and both sides of the conjunction must be in source order.
* The Python analysis walks the AST from module execution, tracks
  lexical binding and reassignment, class attributes, arguments,
  comprehensions, short circuiting and control flow. It propagates known
  Boolean constants through identity and equality comparisons, distinguishes
  them from values of known truthiness, and unrolls recognized finite
  iterables of up to 256 items.
  Unknown data and unrecognized runtime effects are approximated. Its
  function reachability check applies to the verifier. The frozen probe
  is separately hash pinned. These are regression checks for the source
  conventions here, with no general program-equivalence claim.
* Controls include dead declarations, shadowed names, captures, unreachable
  Python calls, altered proof trees, missing audit guards, file and input
  mutations, and corresponding live examples. Both Lean modes separately
  reject altered kernel and explicit-printer pins, a change in either
  direction between natural and real signature types, an opaque declaration,
  an extra command before the inventory, an interposed command after the
  entry point, and a trailing command.

### Kernel checks

[Audit.lean](Audit.lean) traverses the explicit `And.intro` proof, checks
each proof is a direct constant of the stated type, compares the exact
type and `isDefEq`, and checks every signature in [BRIEF.md](BRIEF.md).
The full constructor representation and the explicit pretty-printer output
are independently pinned. The audit re-parses the entry point and final
command, checks adjacency and EOF, and checks its own text with the numeric
stamp elided. All library modules are imported at private visibility.
The traversal follows both types and bodies through the whole kernel
inventory. Separate reachability checks begin at the capstone and at
`main`. The ordinary foundation query is also run separately.

The displayed claims concern the finite semantics and the exact assumptions
in the signatures. [PROOF_DRAFT.md](PROOF_DRAFT.md) distinguishes the
paper arguments for circuit numbering, uniform running times, generating
the specialized graph and scheduling infinitely many oracle stages.
The two ordinary unrestricted short-table lower bounds remain open.

## Audit stdout with the run flag

```text
PASS 162 kernel signatures match BRIEF.md and explicit type hashes
PASS direct proof constants and isDefEq 162/162
PASS 36 kernel definitions reachable from main
PASS 162 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track107 1 0 1 1 0 1 0
RhoFloor.Frontier.Track107Additive 8 0 8 4 0 4 0
RhoFloor.Frontier.Track107Boundaries 10 3 13 8 0 8 3
RhoFloor.Frontier.Track107Candidates 18 2 20 12 0 14 2
RhoFloor.Frontier.Track107Catalog 16 7 23 6 0 9 7
RhoFloor.Frontier.Track107Cycles 8 24 32 2 0 4 24
RhoFloor.Frontier.Track107Density 8 17 25 8 0 8 17
RhoFloor.Frontier.Track107Extension 12 3 15 7 0 9 3
RhoFloor.Frontier.Track107Forest 9 5 14 4 0 6 5
RhoFloor.Frontier.Track107Fractional 10 9 19 7 0 8 9
RhoFloor.Frontier.Track107Hash 9 8 17 6 0 8 8
RhoFloor.Frontier.Track107Inversion 8 0 8 4 0 5 0
RhoFloor.Frontier.Track107Lookup 16 13 29 9 0 11 13
RhoFloor.Frontier.Track107Mux 12 11 23 7 0 9 11
RhoFloor.Frontier.Track107Oracle 15 7 22 8 0 11 7
RhoFloor.Frontier.Track107Paths 6 6 12 4 0 5 6
RhoFloor.Frontier.Track107Queries 19 12 31 12 0 12 12
RhoFloor.Frontier.Track107Regimes 10 10 20 9 0 9 10
RhoFloor.Frontier.Track107Reuse 18 9 27 12 0 13 9
RhoFloor.Frontier.Track107Scale 20 11 31 11 0 12 11
RhoFloor.Frontier.Track107Sparse 13 12 25 9 0 11 12
RhoFloor.Frontier.Track107Stages 5 1 6 4 0 4 1
RhoFloor.Frontier.Track107Trails 9 3 12 9 0 9 3
PASS 23 modules 433 entries 260 public 173 private, 433 distinct kernel names
PASS 162 source components + 1 capstone, 0 private source theorems, 27 public helpers
PASS direct proof constants and isDefEq 162/162
PASS 70 kernel definitions reachable from RhoFloor.Track107.track107_master_capstone
Closure 26700 constants, assumptions #[propext, Classical.choice, Quot.sound]
PASS 162 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track107 1 0 1 1 0 1 0
RhoFloor.Frontier.Track107Additive 8 0 8 4 0 4 0
RhoFloor.Frontier.Track107Boundaries 10 3 13 8 0 8 3
RhoFloor.Frontier.Track107Candidates 18 2 20 12 0 14 2
RhoFloor.Frontier.Track107Catalog 16 7 23 6 0 9 7
RhoFloor.Frontier.Track107Cycles 8 24 32 2 0 4 24
RhoFloor.Frontier.Track107Density 8 17 25 8 0 8 17
RhoFloor.Frontier.Track107Extension 12 3 15 7 0 9 3
RhoFloor.Frontier.Track107Forest 9 5 14 4 0 6 5
RhoFloor.Frontier.Track107Fractional 10 9 19 7 0 8 9
RhoFloor.Frontier.Track107Hash 9 8 17 6 0 8 8
RhoFloor.Frontier.Track107Inversion 8 0 8 4 0 5 0
RhoFloor.Frontier.Track107Lookup 16 13 29 9 0 11 13
RhoFloor.Frontier.Track107Mux 12 11 23 7 0 9 11
RhoFloor.Frontier.Track107Oracle 15 7 22 8 0 11 7
RhoFloor.Frontier.Track107Paths 6 6 12 4 0 5 6
RhoFloor.Frontier.Track107Queries 19 12 31 12 0 12 12
RhoFloor.Frontier.Track107Regimes 10 10 20 9 0 9 10
RhoFloor.Frontier.Track107Reuse 18 9 27 12 0 13 9
RhoFloor.Frontier.Track107Scale 20 11 31 11 0 12 11
RhoFloor.Frontier.Track107Sparse 13 12 25 9 0 11 12
RhoFloor.Frontier.Track107Stages 5 1 6 4 0 4 1
RhoFloor.Frontier.Track107Trails 9 3 12 9 0 9 3
PASS 23 modules 433 entries 260 public 173 private, 433 distinct kernel names
PASS 162 source components + 1 capstone, 0 private source theorems, 27 public helpers
PASS direct proof constants and isDefEq 162/162
PASS 70 kernel definitions reachable from RhoFloor.Track107.track107_master_capstone
Closure 26700 constants, assumptions #[propext, Classical.choice, Quot.sound]
```

## Verifier stdout

```text
PASS CPU 1, 2 frozen inputs, 28 pinned files including normalized self
PASS 162 direct components, 80 non-entry definitions and Python function reachability
PASS 664 negative controls and live counterparts
U(6,1) 112 images, 60200 zero descriptions
low RM terms 216 trials, 106 distinct, all easy
XOR triple 20 trials, 20 distinct, all easy
two-bit masks 240 trials, 164 distinct, all easy
two replicated blocks 25 trials, 21 distinct, all easy
screen 8191 answer vectors, U(8,2) 2444 images
U(8,2) rank-two spans on first six positions 651 of 651
sparse private ratio at log N=1024, per mille 100
sparse private ratio at log N=1024, per mille 90
ladder 40, sparse reconstructions 65536
small bias toy 150 words, maximum bias 7/32
small bias full ledger (16777216, 83886080, 34, 17179869184, 164220)
full linear finite block certificate (16, 80, 64, 1, 3818, 4096)
full power finite block certificate (64, 98, 128, 1, 4062, 4096)
DP shared states 380 paths 1662073246880 hole 0xb6
rectangle toy 256 of 4096 paths, 256 boundary maps
hash pair mean 3 minimum 0
cone replays 4080 ordinary, 16 raw, 39 within (2)
incidence ranks {1: 4, 2: 84, 3: 168}
finite single and double lookup ledgers 4
oracle forcing 5329 DNFs, 135 spoiled keys, stored [0, 1, 0, 1, 0, 1, 0, 1]
hidden NP recovery 0x1
algebraic toggles 1129
unit-cost oracle selector 8 pins available, 65536 tables
unit-price finite (115792089237316195423570985008687907853269984665640564039457584007913129639936, 578960446186580977117854925043439539266349923328202820197287920039565648199680, 269, 115792089237316195423570985008687907983938413563280934009393433261712122839037)
unit-price finite (115792089237316195423570985008687907853269984665640564039457584007913129639936, 5889070846381881282896209812691620271062231431770121052549317657703986719343176612745, 292, 971334446112864535459730953411759453321203550194498658266276174805301396401597448189)
PASS independent row evaluation, one-block obstruction and corrected prefix
PASS 23 strict library elaborations
'RhoFloor.Track107.track107_master_capstone' depends on axioms: [propext, Classical.choice, Quot.sound]
PASS module audit and 8 kernel/printer/command controls
PASS --run audit and 8 kernel/printer/command controls
```
