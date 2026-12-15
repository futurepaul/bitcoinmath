# Track 71 · Lean status

Lean 4.36.0 checked 18 modules. The umbrella includes every component
theorem using its actual type and proof. The theorem count includes the
capstone. The declaration count comes from the repository's full audit,
including generated declarations and private bodies.

| Module | Lines | Theorems | Audited declarations |
| --- | ---: | ---: | ---: |
| [Track71](../../../RhoFloor/Frontier/Track71.lean) | 348 | 1 | 1 |
| [Track71AFKL](../../../RhoFloor/Frontier/Track71AFKL.lean) | 109 | 4 | 48 |
| [Track71Bipartite](../../../RhoFloor/Frontier/Track71Bipartite.lean) | 213 | 13 | 160 |
| [Track71Butterfly](../../../RhoFloor/Frontier/Track71Butterfly.lean) | 170 | 6 | 114 |
| [Track71Cancellation](../../../RhoFloor/Frontier/Track71Cancellation.lean) | 131 | 12 | 26 |
| [Track71Circuit](../../../RhoFloor/Frontier/Track71Circuit.lean) | 220 | 9 | 66 |
| [Track71Clow](../../../RhoFloor/Frontier/Track71Clow.lean) | 155 | 13 | 25 |
| [Track71Collision](../../../RhoFloor/Frontier/Track71Collision.lean) | 169 | 14 | 50 |
| [Track71Exchange](../../../RhoFloor/Frontier/Track71Exchange.lean) | 155 | 15 | 29 |
| [Track71Farkas](../../../RhoFloor/Frontier/Track71Farkas.lean) | 96 | 11 | 29 |
| [Track71Fiedler](../../../RhoFloor/Frontier/Track71Fiedler.lean) | 128 | 6 | 41 |
| [Track71Flow](../../../RhoFloor/Frontier/Track71Flow.lean) | 126 | 9 | 50 |
| [Track71Forwarding](../../../RhoFloor/Frontier/Track71Forwarding.lean) | 140 | 4 | 31 |
| [Track71Graph](../../../RhoFloor/Frontier/Track71Graph.lean) | 167 | 13 | 59 |
| [Track71Involution](../../../RhoFloor/Frontier/Track71Involution.lean) | 145 | 11 | 35 |
| [Track71Shannon](../../../RhoFloor/Frontier/Track71Shannon.lean) | 119 | 4 | 72 |
| [Track71TFNP](../../../RhoFloor/Frontier/Track71TFNP.lean) | 111 | 12 | 37 |
| [Track71Vamos](../../../RhoFloor/Frontier/Track71Vamos.lean) | 118 | 9 | 30 |
| **Total** | **2820** | **166** | **903** |

## Build, strict checks and audit

Run from `rhofloor` in the dedicated worktree. The shell function applies
the same systemd limits and core affinity to each command. The local
`axioms` executable was absent, so the audit used the repository script
via Lean's interpreter. All 18 single-file checks exited 0 with empty Lean
output. Build, audit, and the separate capstone check exited 0. No warnings
appeared. The build summary was `Build completed successfully (2685 jobs).`

```sh
set -eu
pin() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 7 env LEAN_NUM_THREADS=1 "$@"
}
pin lake build RhoFloor.Frontier.Track71
for path in RhoFloor/Frontier/Track71*.lean; do
  pin lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false "$path"
  echo "PASS $path"
done
pin lake env lean --run scripts/Axioms.lean RhoFloor/Frontier/Track71*.lean
cat > .lake/Audit71.lean <<'LEAN'
module
import all RhoFloor.Frontier.Track71
#print axioms RhoFloor.Track71.track71_master_capstone
LEAN
pin lake env lean .lake/Audit71.lean
```

The audit and the capstone check printed the following results.

```text
RhoFloor.Frontier.Track71: 1 decls checked, bad=0
RhoFloor.Frontier.Track71AFKL: 48 decls checked, bad=0
RhoFloor.Frontier.Track71Bipartite: 160 decls checked, bad=0
RhoFloor.Frontier.Track71Butterfly: 114 decls checked, bad=0
RhoFloor.Frontier.Track71Cancellation: 26 decls checked, bad=0
RhoFloor.Frontier.Track71Circuit: 66 decls checked, bad=0
RhoFloor.Frontier.Track71Clow: 25 decls checked, bad=0
RhoFloor.Frontier.Track71Collision: 50 decls checked, bad=0
RhoFloor.Frontier.Track71Exchange: 29 decls checked, bad=0
RhoFloor.Frontier.Track71Farkas: 29 decls checked, bad=0
RhoFloor.Frontier.Track71Fiedler: 41 decls checked, bad=0
RhoFloor.Frontier.Track71Flow: 50 decls checked, bad=0
RhoFloor.Frontier.Track71Forwarding: 31 decls checked, bad=0
RhoFloor.Frontier.Track71Graph: 59 decls checked, bad=0
RhoFloor.Frontier.Track71Involution: 35 decls checked, bad=0
RhoFloor.Frontier.Track71Shannon: 72 decls checked, bad=0
RhoFloor.Frontier.Track71TFNP: 37 decls checked, bad=0
RhoFloor.Frontier.Track71Vamos: 30 decls checked, bad=0
TOTAL: 18 modules, 903 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
'RhoFloor.Track71.track71_master_capstone' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Track 71 imports only sibling Track 71 modules and Mathlib. Each module
uses `module`, `public import` and `@[expose] public section`. The
project settings and individual checks disable both implicit-variable
options. A separate case-insensitive source scan including comments
found zero prohibited strings.

## Independent computation

Use the same `pin` function. This command exited 0 with no warnings.
The program uses exact fractions, integer signs and deterministic
enumeration. No Lean result or reference probe is loaded.

```sh
D=sketches/frontier_tracks/track71_alien8b_afkl_nonshannon_tfnp
pin python3 -W error -B "$D/verify_track71.py"
```

```text
Butterfly k=2,4,8 XOR recovery, undirected B2 flow=cut=1
Shift n=4 gates=24 edges=96 d=0 max clipped sum=4
Shift n=16 gates=192 edges=768 d=1 max clipped sum=32
Shift n=64 gates=1152 edges=4608 d=2 max clipped sum=192
Bipartite edges=6 pairs=4 routing=Shannon=3/4
Bipartite edges=8 pairs=6 routing=Shannon=2/3
Bipartite edges=9 pairs=6 routing=Shannon=3/4
K3,3 all pairs mean=7/5 min cut=1/2 flow upper=3/7
Vamos Shannon R=1 min ZY=-1 min Ingleton=-1
Vamos ZY R=33/34 min ZY=0 min Ingleton=-9/17
Vamos Ingleton R=15/16 min ZY=9/8 min Ingleton=0
TFNP 256 encoder/decoder pairs, every padded collision and all 112 valid preimage oracles
AGL and clauses 16 inputs, 22 zero moments, both PTF margins and norms
Clows n=0 total=1 covers=1 seeded noncovers=0 det=1 perm=1
Clows n=1 total=1 covers=1 seeded noncovers=0 det=1 perm=1
Clows n=2 total=2 covers=2 seeded noncovers=0 det=0 perm=2
Clows n=3 total=12 covers=6 seeded noncovers=2 det=1 perm=3
Clows n=4 total=108 covers=24 seeded noncovers=38 det=-1 perm=11
Clows n=5 total=1280 covers=120 seeded noncovers=494 det=0 perm=48
Clows n=6 total=18750 covers=720 seeded noncovers=3960 det=0 perm=132
PASS
```

The barrel checks propagate all basis vectors through the actual binary
gate and copy network. The four-bit checks read truth masks directly.
The clow check tests the involution on every legal sequence through
dimension six. The seeded columns use the blueprint's Boolean matrices
with local random generators seeded by `3030+n`. The signed and unsigned
cover sums are checked against permutation enumeration.

## Negative checks

The following loop exits 0 only when each mutated program fails with an
assertion. All seven mutations operate in memory.

```sh
for fault in comb mass zy agl dual ptf rotate; do
  r=0
  pin python3 -W error -B "$D/verify_track71.py" --mutate "$fault" > ".lake/mutation71-$fault.log" 2>&1 || r=$?
  echo "$fault $r $(tail -1 ".lake/mutation71-$fault.log")"
  test "$r" -eq 1
  grep -q '^AssertionError: ' ".lake/mutation71-$fault.log"
done
```

```text
comb 1 AssertionError: comb degree
mass 1 AssertionError: demand mass
zy 1 AssertionError: ZY optimum
agl 1 AssertionError: affine collapse
dual 1 AssertionError: dual moments
ptf 1 AssertionError: PTF margin
rotate 1 AssertionError: clow involution
```

These faults respectively bypass the copy chain, overfill a demand,
raise the Zhang–Yeung rate, flip an affine coordinate, drop a support
point, change a coefficient sign and omit the meeting-point rotation.

## Staging and provenance

`git diff --cached --check` exited 0 with no output. The staged set has
18 Lean files and four companion files. A literal local-URL scan of the
staged contents returned no matches.

The base is `4180973060b2baf3700b15b6440b881b0031292e` on
`explore/alien-hunter-8b-tfnp-proof-complexity-network-coding`.
The three source files remain unchanged.

| Source | SHA-256 |
| --- | --- |
| [ALIEN_HUNT_8B.md](../../blueprints/alien_hunter_8b/ALIEN_HUNT_8B.md) | `053456ce8a9bacb395f733203afe561eb225b2f83627aad612d13bb0d6003668` |
| [NETWORK_TFNP_PROOFS_8B.md](../../blueprints/alien_hunter_8b/NETWORK_TFNP_PROOFS_8B.md) | `6ac881a5a5dbf7144b87aa4556d24d74ad2a66fc0decbd5740daebd7f78e916b` |
| [probe_alien8b.py](../../blueprints/alien_hunter_8b/probe_alien8b.py) | `ee5454e2881d13be4124c1cfa16a53e88059f5a8572c8a88b51a98631ab39235` |
