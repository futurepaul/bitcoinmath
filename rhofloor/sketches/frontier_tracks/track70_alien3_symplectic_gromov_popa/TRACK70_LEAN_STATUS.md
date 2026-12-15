# Track 70 · Lean status

All 17 modules passed Lean 4.36.0 with compiler warnings treated as
errors. The umbrella theorem `RhoFloor.Track70.track70_master_capstone`
includes the statements and proofs of all 211 component theorems.
The count below includes that additional theorem. The declaration count
comes from the repository audit, which loads private bodies and also
checks generated declarations.

| Module | Lines | Theorems | Audited declarations |
| --- | ---: | ---: | ---: |
| [Track70Fourier](../../../RhoFloor/Frontier/Track70Fourier.lean) | 209 | 37 | 64 |
| [Track70Reduction](../../../RhoFloor/Frontier/Track70Reduction.lean) | 221 | 18 | 43 |
| [Track70Capacity](../../../RhoFloor/Frontier/Track70Capacity.lean) | 220 | 21 | 41 |
| [Track70Product](../../../RhoFloor/Frontier/Track70Product.lean) | 82 | 7 | 13 |
| [Track70Geometry](../../../RhoFloor/Frontier/Track70Geometry.lean) | 198 | 14 | 34 |
| [Track70Ceiling](../../../RhoFloor/Frontier/Track70Ceiling.lean) | 162 | 8 | 15 |
| [Track70Small](../../../RhoFloor/Frontier/Track70Small.lean) | 189 | 12 | 21 |
| [Track70Witness](../../../RhoFloor/Frontier/Track70Witness.lean) | 210 | 16 | 20 |
| [Track70Wall](../../../RhoFloor/Frontier/Track70Wall.lean) | 155 | 7 | 14 |
| [Track70Circuit](../../../RhoFloor/Frontier/Track70Circuit.lean) | 171 | 17 | 20 |
| [Track70Sharp](../../../RhoFloor/Frontier/Track70Sharp.lean) | 69 | 3 | 17 |
| [Track70Popa](../../../RhoFloor/Frontier/Track70Popa.lean) | 138 | 9 | 25 |
| [Track70Nerve](../../../RhoFloor/Frontier/Track70Nerve.lean) | 156 | 10 | 30 |
| [Track70Khovanov](../../../RhoFloor/Frontier/Track70Khovanov.lean) | 182 | 15 | 51 |
| [Track70Floquet](../../../RhoFloor/Frontier/Track70Floquet.lean) | 152 | 12 | 25 |
| [Track70Rigidity](../../../RhoFloor/Frontier/Track70Rigidity.lean) | 95 | 5 | 9 |
| [Track70](../../../RhoFloor/Frontier/Track70.lean) | 440 | 1 | 1 |
| **Total** | **3049** | **212** | **443** |

## Kernel and build checks

Run these commands from the `rhofloor` directory. The Lake target built
successfully with 18,287 jobs in the dependency graph. Both the target
build and individual module checks emitted zero compiler warnings.
The audit executable reported the usual informational replay messages
about optional VCVio backends. Track 70 uses none of those backends.

```sh
set -eu
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 4 env LEAN_NUM_THREADS=1 lake build RhoFloor.Frontier.Track70
for path in RhoFloor/Frontier/Track70*.lean; do
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 4 env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false "$path"
done
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 4 env LEAN_NUM_THREADS=1 lake exe axioms RhoFloor/Frontier/Track70*.lean
```

The capstone was also inspected in a temporary module with
`import all RhoFloor.Frontier.Track70` and
`#print axioms RhoFloor.Track70.track70_master_capstone`.

```text
TOTAL: 17 modules, 443 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
'RhoFloor.Track70.track70_master_capstone' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Raw case-insensitive scanning of every Track 70 Lean source, including
comments, found none of the prohibited strings. The new files have no
local file URLs. The only older project import is the Track 58
unrestricted circuit module, which imports Track 58 bias and Mathlib.

## Independent standard-library verification

From this directory run `taskset -c 4 python3 -B -W error verify_track70.py`.
The following block is verbatim standard output.

```text
Popa: all 24 cuts of CCZ and AND4, two Gram matrices / shifts / Paulis OK
Products: CCZ 1/2, AND4 3/8, minimum, moment, quadratic factor and dummy OK
4 bits: 65536 tables, 30720 cubic, minimum peak Walsh square 1/4
4 bits: 32 quadratic cosets, quotient / self-duality / triangle / wall OK
Inversion LSB: n=6 39/64, n=7 103/128, invariance OK
Fan-out: 288 DAGs on 5/6/7 inputs, MC <= 3, maximum 1/2
Four ANDs on 6 inputs: truth mask 0x911cd599466e874c, capacity 35/64
Topology: 307 affine flats, AGL + quadratics OK, 256 contractions OK
Floquet: 448 bent quadratics modulo constants, 64 involutive cases OK
Path x0*x1 + x1*x2 + x2*x3: largest off-diagonal |U^3| = 1/4
AST: 26 top-level functions, 0 unreachable
PASS
```

The verifier works from truth tables with integer Walsh sums and
rational normalization. It compares the sorted supported-pair search
against the full three-term maximum over quotient representatives on
the small nontrivial cases. The cubic-bias pass classifies all 65,536
four-bit tables by the high-degree coefficients. The separate capacity
pass covers the 32 cosets modulo degree at most two. The inversion
checks use the low bit in the polynomial bases defined by
$x^6+x+1$ and $x^7+x+1$.

The fixed four-AND witness uses masks
`(56,87), (209,3), (29,26), (701,861)`, then output mask `1447`.
The low bit selects the constant one, followed by the six inputs in
increasing order and each previously computed AND in circuit order.
The witness and the sampled DAGs are Python calculations. Lean proves
the unrestricted upper bound and the two-gate equality example.

## Negative checks

Append each argument below to the same pinned Python command. Each run
exited 1 with the indicated assertion. These switches modify computations
in memory and leave all sources intact.

| Argument | Injected error | Last line |
| --- | --- | --- |
| `--mutate popa` | Omit the bath dimension multiplier | `AssertionError: Popa normalization` |
| `--mutate raw` | Use the unreduced plane maximum on padded CCZ | `AssertionError: dummy wire` |
| `--mutate product` | Extend the minimum rule to a quadratic factor | `AssertionError: quadratic factor` |
| `--mutate bent` | Demand the identity cube for every bent quadratic | `AssertionError: involutive polar hypothesis` |

## Provenance

The base is `601d28760db18c68e21c9ce319b33928af94bba1` on
`track70/alien3-symplectic-gromov-popa`. The original files retain the
following SHA-256 digests.

| Source | SHA-256 |
| --- | --- |
| [STEAL_FIRE_3.md](../../blueprints/alien_hunter_3/STEAL_FIRE_3.md) | `312bcf652c358df82f2de3ae092d9a28e56d5b9eaa203944f2a9e1d0baa12c6d` |
| [FOREIGN_AUTOPSIES_3.md](../../blueprints/alien_hunter_3/FOREIGN_AUTOPSIES_3.md) | `f66756d6beccc0c521636285d32242dbe7d67e14200665eecfea81ed93d34f03` |
| [probe_alien3.py](../../blueprints/alien_hunter_3/probe_alien3.py) | `d880e4e399d86c80b3723b76f0cade0c783018b583c8c3df4ab00c1fcf98e56c` |
