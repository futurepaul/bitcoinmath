# Track 72 · Strassen–Uhlig collapse

A single table lookup circuit can answer a full batch of independent queries at polynomial cost per answer, even when one copy requires exponentially many ANDs. Track 72 proves this in the cumulative AND model and transfers it to the physical clean Toffoli model of Track 67. The entry point is [track72_master_capstone](../../../RhoFloor/Frontier/Track72.lean).

## What the bounds say

For Boolean functions on n bits, write `M_k` for the minimum AND count for k independent outputs on disjoint inputs. For permutations on n bits, write `T_k` for the minimum Toffoli count for the parallel permutation with clean scratch. Both sequences are subadditive. The tilde denotes the limit of cost per copy, equal to its infimum over positive batch sizes.

- Every Boolean function satisfies
  `max(deg − 1, 1[deg ≥ 2]) ≤ M̃ ≤ min(M₁, (2n³ + 7n² + 23n + 12)/4)`.
  Equality with single-copy cost holds throughout the degree-tight class, including AND.
- Every permutation satisfies `0 ≤ T̃ ≤ min(T₁, 3n³ + 13n² + 28n)`. The lower bound improves to `n` if the input and output affine spaces intersect only in constants.
- Any additive real-valued bound dominated by the relevant cost on each direct sum obeys the same polynomial ceiling. This excludes superpolynomial lower bounds obtained in that way. It leaves single-copy methods without that additivity assumption open.

Strict savings occur for some function at **every** width from 27 onward and some permutation at **every** width from 28 onward. The [finite witnesses](../../../RhoFloor/Frontier/Track72Witness.lean) below are existential. The inequalities compare a universal amortized upper bound with a certified lower bound on the maximum single-copy cost.

| Model | Bits | Amortized ceiling | Single-copy lower bound |
|---|---:|---:|---:|
| AND | 27 | 11,275.5 | 11,560 |
| AND | 40 | 35,033 | 1,048,538 |
| Clean Toffoli | 28 | 76,832 | 84,398 |
| Clean Toffoli | 40 | 213,920 | 6,511,034 |

## Two qualifications to the proposed statements

The identity permutation has zero clean cost for every batch. A universal positive width lower bound would contradict [identity_amort](../../../RhoFloor/Frontier/Track72Collapse.lean). The qualified theorem has a concrete three-bit witness, the permutation with cycles (3 4) and (5 6 7).

The Stage 1 probe subtracts the binary logarithm of the gate factorial from the length of an already ordered circuit description. A chain can have just one legal topological order. The proposed division requires a multiplicity argument that the probe does not supply. The arithmetic comparison 11,275.5 < 11,564 is true, but existence of a 27-bit function costing at least 11,564 ANDs remains unproved here. The same issue affects 1,048,545 at 40 bits. The proof instead certifies 16 descriptions per gate transition. For the reversible witnesses a second count, using bounded live registers, reaches both requested numerical lower bounds.

## Other spectral tests

[Multiplicativity](../../../RhoFloor/Frontier/Track72Spectrum.lean) forces any functional polynomially bounded in a linearly growing power cost to be at most one. The composition recurrence gives a limsup at most the positive input arity. The exponentiated AND count violates subadditivity already on three two-bit ANDs.

The permanent and determinant tensors have the same support, the same rank on every bipartition and the same normalized one-mode densities. Their marginal entropy bounds attain the dimension ceiling. Their order-three ranks differ. The [rank theorem](../../../RhoFloor/Frontier/Track72Koszul.lean) gives four over the rationals for the permanent and five over both the integers and rationals for the determinant. These statements concern the indicated invariants. They do not classify all tensor spectral points or resolve VP versus VNP.

See the [proof draft](PROOF_DRAFT.md) for constructions and the [verification record](TRACK72_LEAN_STATUS.md) for commands.
