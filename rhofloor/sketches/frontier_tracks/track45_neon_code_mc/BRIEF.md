# Track 45 · Boolean AND complexity from directional codes

The Boolean result depends on the circuit model. For the function
`Tr(xyz)` on three blocks of `k` bits, bilinear-linear depth two requires
**at least 3k ANDs for every k ≥ 3**. At k = 3 the minimum is exactly nine.
For arbitrary depth we prove **at least 2k ANDs**. The separation above
`3k − 1` remains open at unrestricted depth.

## What the kernel checks

Write `m₁,m₂` for the numbers of ANDs at multiplicative depths one and two.
The circuit size includes unused gates. Linear operations, complements and constants are free in MC.

| Model | Target and conclusion |
| --- | --- |
| Depth ≤ 2, one primary-affine operand at each AND | For every positive k, a function with slice rank ≥ 2k in every nonzero direction requires `20k ≤ 6m + 3⌊log₂(4k)⌋ + 6`. For k ≥ 3, also `m ≥ 3k`. |
| Depth ≤ 2, every wire of degree ≤ 3 | Quadratic times quadratic gates collapse modulo quadratics. For `Tr(xyz)`, `45k ≤ 21m₁ + 7⌊log₂(8k)⌋ + 21`. |
| Depth ≤ 2, arbitrary wire degree | For `Tr(xyz)`, `3k − 1 ≤ 2m₁`. The minimum at k = 2 is exactly five ANDs. |
| Depth ≤ 2, pure-variable first layer, k outputs | Field multiplication yields a binary code of length m₂, dimension k and distance ≥ ⌈k/2⌉. Both the exact Griesmer cost and `m₂ ≥ 2k − ⌈log₂ k⌉ − 1` follow. |
| Unrestricted MC and full B₂ | Track 38’s gated field product costs ≥ `D + 2r − 3` for D,r ≥ 2. The scalar trace product costs ≥ `2k` for k ≥ 1. B₂ counts nonlinear gates among all sixteen binary operations. |

The first inequality gives `m ≥ (10/9)n − (1/2)⌊log₂(4k)⌋ − 1` for n = 3k.
The separate finite bound uses exact shortening and the extra binary code at m₂ = k.
The global eight-symbol estimate is a first-layer estimate. It does not give the same total-size result as the bilinear-linear theorem.

[The capstone](../../../RhoFloor/Frontier/Track45.lean) records all 23 statements.
The [verification ledger](../../../RhoFloor/Frontier/TRACK45_LEAN_STATUS.md) indexes every declaration and contains the kernel transcript.
[The proof draft](PROOF_DRAFT.md) gives the proof dependencies, including the small cases.

## Why the depth restriction matters

The three-gate chain has one AND in each of its three layers. The derivative has polar rank four despite m₁ = 1.
A different circuit returns a rank-four pure quadratic on a single final wire.
The same quadratic requires at least two ANDs by its bias. Thus raw output weight cannot bound the complexity of that output when gates feed later gates.
The mixed-gate Gram formula survives as an identity. In self-dual coordinates the identity product mask can have zero Gram form for every diagonal choice. There is no positive uniform lower bound from that identity alone.

## What transferred

The starting point is **PALOMAR-2026-12-11-000067**, the Quesnelle / NousResearch phase-polynomial work described in the [Stage 1 ledger](SKETCH.md).
The reference implementations cited there are [Quesnelle’s Lean repository](https://github.com/jquesnelle/pdc-dual-parametric-gf2k-lean) and [the NousResearch companion](https://github.com/NousResearch/math-and-science/tree/main/primal_dual_clifford_t).
We use the nonzero-slice argument and the idea of extracting a code. A phase-polynomial column and a Boolean AND have different costs and dependencies. The phase-polynomial self-orthogonality and the `7k` bound stay in that model.

For unrestricted depth, the Walsh divisibility principle follows the line of work credited to Ido Rosenbaum in the repository’s [Walsh chapter](../../../RhoFloor/WalshDivisibilityMCFloor.lean). Track 45 proves it locally by a last-AND identity. The prefix construction generalizes [Track 38](../../../RhoFloor/Frontier/Track38/BeyondDegreeCore.lean). The resulting improvement over the Boyar–Find degree bound `D + r − 2` is r − 1, and over Track 38’s `D + r − 1` it is r − 2. The latter is zero at r = 2.

The original [sketch](SKETCH.md), [wish proofs](WISH_PROOFS.md) and [probe](probe_track45.py) are unchanged. Their real-valued coding estimates, determinant examples, searches and proposed unrestricted extensions remain exploratory. The new Lean statements use integer arithmetic and finite-dimensional algebra.
