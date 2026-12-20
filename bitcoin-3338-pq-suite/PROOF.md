# Bitcoin suite proof guide

## Curve parameters and quantum search

`p521_p_prime` uses Lucas–Lehmer. `p521_n_nsmul_G` checks the specified scalar relation by verifying a Jacobian multiplication procedure and evaluating it at the published parameters. The twist and embedding-degree statements have their own primality and order hypotheses. The BBBV argument bounds marked-oracle distinguishability in a finite-dimensional query model. The SHRINCS statements apply the specified hash assumptions or reductions, and the Shor statements establish period and character identities in the formal model.

## Compressed oracles and lattices

The compressed database model proves decompression equivalence, a one-query growth estimate, and an extraction estimate for measured collisions. The resulting query theorem gives a cubic bound in the query count. The k-collision statements and the unsalted and address-salted multi-target statements each use the corresponding oracle and success predicate.

SIS results concern short kernel vectors over the stated matrices and coefficient boxes. Module-SIS uses the negacyclic ring and its flattened linear map. Primality, transform order, and pigeonhole thresholds are exact. Cost comparisons that take model constants as inputs certify the arithmetic of those inputs.

## Hybrid signatures, migration, and Schnorr algebra

The hybrid reduction uses an adaptive signing game and projects an AND forgery to its components. The commit–reveal theorem assumes the defined commitment, maturity, origin, and signature predicates, with an instant oracle included in the model. The Schnorr and threshold results prove algebraic identities under the stated group, interpolation, and nonce hypotheses. Shamir secrecy is expressed in the finite counting model. Migration times follow from the assumed transaction sizes, block capacity, and block cadence.

### SHRINCS weight and capacity

The [opening post of Delving Bitcoin #3338](https://delvingbitcoin.org/t/3338/1) links to
[SHRINCS f6ec72bc](https://github.com/SHRINCS/shrincs-bip/blob/f6ec72bce4835a4b881a759c464c34c1aeb6d7a8/SHRINCS.md#L82-L86).
It specifies a 48-byte key, 548–4,619 stateful signature bytes and 5,777 stateless signature bytes.
[BIP 363 draft 0.2.0 at 72c56c18](https://github.com/SHRINCS/shrincs-bip/blob/72c56c18557e030ac49fe7ade8ba054685540d03/SHRINCS.md#L83-L89)
lowers the stateful maximum to 4,615 bytes. The [index width](https://github.com/SHRINCS/shrincs-bip/blob/72c56c18557e030ac49fe7ade8ba054685540d03/SHRINCS.md#L3278-L3280)
is capped at 32 bits, down from [64 bits](https://github.com/SHRINCS/shrincs-bip/blob/f6ec72bce4835a4b881a759c464c34c1aeb6d7a8/SHRINCS.md#L3119-L3121).
At leaf depth `d` from 1 through 255, the raw signature has
`1 + 16 + ceil(min(d, cap) / 8) + 2 + 512 + 16d` bytes, including the indicator.

Section 4 counts `4 × base bytes + key bytes + raw signature bytes` in weight units (WU).
The suite's hypothetical BIP-340 hybrid adds 32 key bytes and 64 signature bytes.
Capacity is `floor(4,000,000 / WU)` identical spends per budget.
Days are `ceil(spends / (144 × capacity))` for positive capacity and full use of each budget.
`Shrincs.estimates` returns `none` for each base size where a single spend exceeds the budget.
The model omits witness framing, scripts, block overhead and competing traffic.
These estimates cannot establish serialized transaction weights or actual block capacity.

| 94-byte base, one input and one output | WU | Spends per budget | Days for 100M | Days for 180M |
|---|---:|---:|---:|---:|
| Depth 1, both drafts | 972 | 4,115 | 169 | 304 |
| Depth 1 with BIP-340 | 1,068 | 3,745 | 186 | 334 |
| Depth 255, #3338 | 5,043 | 793 | 876 | 1,577 |
| Depth 255 with BIP-340, #3338 | 5,139 | 778 | 893 | 1,607 |
| Depth 255, BIP 363 draft 0.2.0 | 5,039 | 793 | 876 | 1,577 |
| Depth 255 with BIP-340, draft 0.2.0 | 5,135 | 778 | 893 | 1,607 |
| Stateless, both drafts | 6,201 | 645 | 1,077 | 1,938 |
| Stateless with BIP-340 | 6,297 | 635 | 1,094 | 1,969 |

`Shrincs.stateful_monotonicity` bounds the intermediate cases for a fixed base and extra payload,
positive demand and at least one larger spend per budget. Greater depth cannot increase capacity
or reduce whole days. Both stateful rows exceed the Falcon-512 and ML-DSA-44 capacities at depth 1
and fall below them at depth 255. The four-byte change leaves the 94- and 137-byte base capacities
unchanged at depth 255. At the 41-byte marginal base, which excludes shared transaction costs,
capacity rises from 827 to 828 inputs, or from 811 to 812 with BIP-340.
`Shrincs.common_estimates` and `Shrincs.deep_estimates` cover all three bases.

The historical [Sketch 73 experiment 3](../rhofloor/sketches/colab-bitcoin-hybrid-frost/exp3_block_weight_migration_and_merge.py#L24-L34)
tables use 32 + 324 bytes for the stateful case
and 32 + 7,856 for the stateless case. Neither pair matches either draft.
The [7,856-byte signature belongs to SLH-DSA-SHA2-128s](https://github.com/SHRINCS/shrincs-bip/blob/72c56c18557e030ac49fe7ade8ba054685540d03/SHRINCS.md#L195).
The original challenge keeps that proxy. Without the witness discount, its 100M estimate at
94 base bytes is 5,556 days. Both SHRINCS drafts give 4,134 days under the same assumptions.

## Inverse-map and Walsh results

The inverse-map argument combines explicit polynomial and exceptional-set estimates with a good-pair bound supplied as a hypothesis where it appears in the theorem. The Walsh inequalities apply with the stated flatness and concentration assumptions. The CM section proves concrete secp256k1 relations and constructs the GLV additive homomorphism. The anomalous model records a separate low-degree comparison.

**This package establishes zero zero-day breaks of deployed cryptography.** Use the actual Lean signatures to distinguish unconditional parameter calculations from conclusions that take a query, algebraic, or protocol hypothesis.
