# Track 76 · Build and verification record

Local branch `explore/alien-hunter-9b-linear-undirected-coding-and-afkl`, base `22b7d7544cddc66c3b19e8a575f8da9e01a655b9`. The standalone target uses Lean 4.36.0. The prior umbrella and prior tracks are unchanged.

## Scope

The [brief](BRIEF.md) and [proof map](PROOF_DRAFT.md) record all conditions. In particular, the unrestricted mixer improves on unit rate for k ≥ 3. For 120 Tutte–Coxeter pairs the fifth round needs the packet separation hypothesis. The Matúš implication assumes copy extensions. The spectral and finite incidence certificates, the geometric coding hypotheses, and the local and global routing certificates are distinguished in the proof map.

## Reproduction

Run from the worktree's `rhofloor` directory with the prebuilt dependencies. The memory and CPU limits below were applied separately to every Lake process.

```bash
set -euo pipefail
D=sketches/frontier_tracks/track76_alien9b9a10a_highgirth_subwraparound_matus_vgrn
function track76_lake() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 2 env LEAN_NUM_THREADS=1 lake "$@"
}
track76_lake build RhoFloor.Frontier.Track76
for f in RhoFloor/Frontier/Track76*.lean; do
  track76_lake env lean -DwarningAsError=true "$f"
done
track76_lake env lean -DwarningAsError=true --run "$D/Audit.lean"
track76_lake env lean --run scripts/Axioms.lean RhoFloor/Frontier/Track76*.lean
(cd "$D" && taskset -c 2 python3 -W error -B verify_track76.py)
sha256sum sketches/blueprints/alien_hunter_9b/*
git diff --check
git diff --cached --check
```

## Inventory

The public and private columns partition all kernel declarations by Lean's private-name predicate. They include generated helpers. The theorem column counts kernel theorem constants, including generated ones. Source-level theorem commands total 164, comprising 157 exported components, six explicit private helpers and one capstone. The standalone audit script sits outside the target module set.

| Module in RhoFloor.Frontier | LOC | Public | Private | Theorem constants |
|---|---:|---:|---:|---:|
| Track76 | 350 | 1 | 0 | 1 |
| Track76AFKL | 81 | 35 | 0 | 12 |
| Track76Attainment | 94 | 16 | 2 | 9 |
| Track76Boundary | 131 | 69 | 3 | 22 |
| Track76Cages | 122 | 27 | 10 | 21 |
| Track76Circulation | 173 | 11 | 5 | 11 |
| Track76Cuts | 106 | 6 | 2 | 7 |
| Track76Fano | 86 | 16 | 5 | 12 |
| Track76Finite | 113 | 33 | 8 | 18 |
| Track76Fourier | 118 | 48 | 1 | 29 |
| Track76Frontier | 143 | 7 | 25 | 32 |
| Track76Gluing | 178 | 77 | 2 | 25 |
| Track76Latency | 142 | 31 | 12 | 25 |
| Track76LinearCut | 44 | 3 | 0 | 2 |
| Track76Matus | 162 | 52 | 0 | 23 |
| Track76Mixer | 86 | 15 | 1 | 10 |
| Track76Network | 156 | 64 | 16 | 43 |
| Track76Optima | 76 | 12 | 12 | 21 |
| Track76Rank | 88 | 14 | 34 | 38 |
| Track76Rates | 76 | 28 | 8 | 18 |
| Track76Reversal | 153 | 168 | 18 | 99 |
| Track76Routing | 65 | 31 | 2 | 11 |
| Track76Shannon | 91 | 16 | 3 | 9 |
| Track76Spectral | 79 | 11 | 0 | 9 |
| Track76Subdivision | 60 | 7 | 8 | 13 |
| Track76Transfer | 98 | 6 | 1 | 6 |
| Track76Vamos | 102 | 34 | 0 | 26 |
| **Total** | **3173** | **838** | **178** | **552** |

## Results

The build and all 27 individual strict invocations exited 0. Individual compilers emitted no diagnostics. The standalone script imported every discovered module at private visibility, traversed the union of their full dependency graphs, inspected the actual conjunction proof, and compared the component types with Lean's `isDefEq`. The second pass used the repository collector. Exact summary lines follow.

```text
Build completed successfully (5135 jobs).
modules=27, all=1016, public=838, private=178, theorem constants=552
closure=26048, assumptions=[propext, Classical.choice, Quot.sound]
isDefEq=157/157, direct proof references=157
TOTAL: 27 modules, 1016 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
PASS finite flows=5 cages=2 PG=99 Fano rows=14 PdE potentials=4096
PASS mixer instances=21 cascades=32 Walsh orders=6 DFT orders=2 subdivisions=20
PASS entropy identities=4 Vamos vectors=200 closed masks=87 transcript ranks=1024
PASS rejected mutations=10 top-level functions=24 unused=0
```

The independent Python checks use exact integers and fractions. The finite PG count covers q = 2…100. The two Vamós witnesses run through s = 1…100. The rank table is the sole certificate data read from Lean source by Python. Its 1,024 entries are checked against elemental Shannon, source, capacity, cut and Markov conditions. Negative controls perturb an edge price, a route, a PdE split, a Fano offset, mixer demand, a master coefficient, a directional coefficient, an entropy entry and both proposed Vamós optima. The verifier also checks its own syntax tree for unused top-level functions.

Case-insensitive substring scanning of every new Lean file including comments and the standalone script found zero forbidden strings. The absolute file-URL prefix scan found zero occurrences across all new files. Both Git whitespace checks passed.

## Stage 1 provenance

The 9B source files retain all three supplied SHA-256 values. The 9A and 10A files were read in the sibling worktrees. No source blueprint is included in the change set.

```text
b018eb0f4cf1c1afa367ce92b23577f8faa47cc4433ebe5ce1ee12ae7bc11dec  ALIEN_HUNT_9B.md
d5e178c11fb8a54ab14cb77e76c9190b80ab75dcb674f7394f8aa6cba3fd34e2  LINEAR_CODING_PROOFS_9B.md
5065171471d2cef6a7c681b27a98587472f67e8b587253282ddde98c262e47ff  probe_alien9b.py
f64fd999e3856c5d47d649441da1c833bc23acbdd71491b522ad864f460e38f7  ALIEN_HUNT_9A.md
3f3967c10e6418a2abb109762f6a407d0d7326d4c4150a606d5fd4e2437da841  NONSHANNON_PROOFS_9A.md
6fbfd44ee6c5c702fa57d5e3841b8b958a3a6c419b0c1bb06afecde527fe29b0  probe_alien9a.py
56c9ae78312e31bacc1efdfbfe769cfc06c164306c290c5266034a29a62346f0  ALIEN_HUNT_10A.md
30b2a0f1974c2d861fa7fc79d37f8e3beac8ffdf972b770219a73afd2a7e612a  WRAPAROUND_SUBLOG_PROOFS_10A.md
9817495c21cc431060bfa126f1701d36cb82efb4a87ec26ebb9411db9ed170cf  probe_alien10a.py
```
