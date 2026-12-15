# Track 74 · Lean status

Lean 4.36.0 built `RhoFloor.Frontier.Track74` successfully (5,075 Lake jobs). All 23 Track 74 files passed strict compilation with zero warnings and errors. The capstone exports 189 public component theorem types in 22 groups. Three private helper theorems and the capstone itself bring the source theorem count to 193.

The standalone [repository audit](../../../scripts/Axioms.lean) loaded the private environment and checked all 690 declarations, including generated ones. Zero violations and zero forbidden-token hits. Dependencies are contained in `[propext, Classical.choice, Quot.sound]`. A separate generated Lean program used `isDefEq` on all 189 component types, including components whose own statements are conjunctions. It passed 189/189. The verifier also checks the proof tuple order and the stricter raw case-insensitive token policy.

| Lean file | Lines | Source theorems | Declarations checked |
|---|---:|---:|---:|
| [Track74.lean](../../../RhoFloor/Frontier/Track74.lean) | 395 | 1 | 1 |
| [Track74Affine.lean](../../../RhoFloor/Frontier/Track74Affine.lean) | 112 | 11 | 22 |
| [Track74Avoid.lean](../../../RhoFloor/Frontier/Track74Avoid.lean) | 93 | 5 | 50 |
| [Track74Bounds.lean](../../../RhoFloor/Frontier/Track74Bounds.lean) | 111 | 9 | 42 |
| [Track74Consequences.lean](../../../RhoFloor/Frontier/Track74Consequences.lean) | 93 | 8 | 35 |
| [Track74Degree.lean](../../../RhoFloor/Frontier/Track74Degree.lean) | 149 | 19 | 49 |
| [Track74Dense.lean](../../../RhoFloor/Frontier/Track74Dense.lean) | 125 | 9 | 23 |
| [Track74Dickson.lean](../../../RhoFloor/Frontier/Track74Dickson.lean) | 126 | 9 | 37 |
| [Track74Discount.lean](../../../RhoFloor/Frontier/Track74Discount.lean) | 80 | 8 | 13 |
| [Track74Generator.lean](../../../RhoFloor/Frontier/Track74Generator.lean) | 127 | 9 | 39 |
| [Track74Helper.lean](../../../RhoFloor/Frontier/Track74Helper.lean) | 114 | 5 | 35 |
| [Track74Opening.lean](../../../RhoFloor/Frontier/Track74Opening.lean) | 81 | 7 | 25 |
| [Track74Oracle.lean](../../../RhoFloor/Frontier/Track74Oracle.lean) | 78 | 7 | 24 |
| [Track74Parameters.lean](../../../RhoFloor/Frontier/Track74Parameters.lean) | 132 | 9 | 39 |
| [Track74Polar.lean](../../../RhoFloor/Frontier/Track74Polar.lean) | 150 | 12 | 23 |
| [Track74Powering.lean](../../../RhoFloor/Frontier/Track74Powering.lean) | 104 | 5 | 11 |
| [Track74Radical.lean](../../../RhoFloor/Frontier/Track74Radical.lean) | 137 | 7 | 15 |
| [Track74Seeds.lean](../../../RhoFloor/Frontier/Track74Seeds.lean) | 74 | 7 | 14 |
| [Track74Smoothing.lean](../../../RhoFloor/Frontier/Track74Smoothing.lean) | 123 | 9 | 18 |
| [Track74Tax.lean](../../../RhoFloor/Frontier/Track74Tax.lean) | 108 | 8 | 51 |
| [Track74Viola.lean](../../../RhoFloor/Frontier/Track74Viola.lean) | 119 | 7 | 19 |
| [Track74Walsh.lean](../../../RhoFloor/Frontier/Track74Walsh.lean) | 112 | 13 | 32 |
| [Track74Williams.lean](../../../RhoFloor/Frontier/Track74Williams.lean) | 136 | 9 | 73 |
| **Total** | 2879 | 193 | 690 |

## Replay

Start in `rhofloor` on branch `explore/alien-hunter-6b-williams-avoid-forcing`. The starting revision was `9610e507a149267d774cc201fedf118307878817`. All Lean commands use the same systemd limits, CPU affinity and thread count. The generated comparison runs separately from the library.

```bash
set -eu
track74_run() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 2 env LEAN_NUM_THREADS=1 "$@"
}
docs=sketches/frontier_tracks/track74_alien6b_williams_mc_capp_avoid_forcing
track74_run lake build RhoFloor.Frontier.Track74
LEAN_PATH=$(track74_run lake env printenv LEAN_PATH)
export LEAN_PATH
for path in RhoFloor/Frontier/Track74*.lean; do
  track74_run lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false "$path"
done
track74_run lean --run scripts/Axioms.lean RhoFloor/Frontier/Track74*.lean
taskset -c 2 python3 -W error -B "$docs/verify_track74.py" --emit-audit > .lake/Compare74.lean
track74_run lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false .lake/Compare74.lean
cd "$docs"
taskset -c 2 python3 -W error -B verify_track74.py
for test in pivot helper tax walsh viola bits degree span wire permutation discount capstone; do
  if taskset -c 2 python3 -W error -B verify_track74.py --mutate "$test"; then
    echo "unexpected pass $test"
    exit 1
  fi
done
```

## Independent checks

[verify_track74.py](verify_track74.py) uses only the standard library and verifies the hashes of the three original Stage 1 files. Its AST check found 17 used top-level functions and zero unused functions. The ordinary run exited 0. Each of the 12 mutations exited nonzero with the intended assertion failure.

| Check | Result |
|---|---|
| Dickson reduction | 2,048 four-bit quadratics, signed sums and polar indices |
| Helpers and MQ | 35 circuits, 1,012 input fibers |
| Costs | Three MQ rates, 64 checkpoint depths, 256 lengths, four polynomial witness scales and two larger scales |
| Walsh | 24 arbitrary top tables, 16 characters per table |
| Powering and Viola | 256 seeds, observed bias 5/16, 32 tests through degree four |
| Generators | 127 lengths, seven polar dimensions, six exact parameter-degree witnesses, zero hits among 8,192 codes |
| Inversion | 46/46 images, 14 active traces, four wire replies, exact minimum cover 11 by Python enumeration |
| Permutation | 40/64 optimal translation coverage and 24/64 errors |

The [proof guide](PROOF_DRAFT.md) distinguishes machine-time hypotheses from kernel-checked counting, algebra, and finite game results. In particular the unrestricted existence of an omitted table does not supply a uniform efficient avoidance algorithm.
