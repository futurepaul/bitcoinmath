# Bitcoin suite proof guide

## Curve parameters and quantum search

`p521_p_prime` uses Lucas–Lehmer. `p521_n_nsmul_G` checks the specified scalar relation by verifying a Jacobian multiplication procedure and evaluating it at the published parameters. The twist and embedding-degree statements have their own primality and order hypotheses. The BBBV argument bounds marked-oracle distinguishability in a finite-dimensional query model. The SHRINCS statements apply the specified hash assumptions or reductions, and the Shor statements establish period and character identities in the formal model.

## Compressed oracles and lattices

The compressed database model proves decompression equivalence, a one-query growth estimate, and an extraction estimate for measured collisions. The resulting query theorem gives a cubic bound in the query count. The k-collision statements and the unsalted and address-salted multi-target statements each use the corresponding oracle and success predicate.

SIS results concern short kernel vectors over the stated matrices and coefficient boxes. Module-SIS uses the negacyclic ring and its flattened linear map. Primality, transform order, and pigeonhole thresholds are exact. Cost comparisons that take model constants as inputs certify the arithmetic of those inputs.

## Hybrid signatures, migration, and Schnorr algebra

The hybrid reduction uses an adaptive signing game and projects an AND forgery to its components. The commit–reveal theorem assumes the defined commitment, maturity, origin, and signature predicates, with an instant oracle included in the model. The Schnorr and threshold results prove algebraic identities under the stated group, interpolation, and nonce hypotheses. Shamir secrecy is expressed in the finite counting model. Migration times follow from the assumed transaction sizes, block capacity, and block cadence.

## Inverse-map and Walsh results

The inverse-map argument combines explicit polynomial and exceptional-set estimates with a good-pair bound supplied as a hypothesis where it appears in the theorem. The Walsh inequalities apply with the stated flatness and concentration assumptions. The CM section proves concrete secp256k1 relations and constructs the GLV additive homomorphism. The anomalous model records a separate low-degree comparison.

**This package establishes zero zero-day breaks of deployed cryptography.** Use the actual Lean signatures to distinguish unconditional parameter calculations from conclusions that take a query, algebraic, or protocol hypothesis.
