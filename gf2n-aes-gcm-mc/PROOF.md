# Binary-field multiplication proof guide

`FiniteFieldMulMCFloor` defines multiplication both in an arbitrary field basis and modulo a binary polynomial. The polynomial-modulus lower bounds carry the stated irreducibility and degree hypotheses. The circuit cost counts AND gates, with XOR and constants available as specified by the circuit model. The full-`B₂` bridge counts nonlinear gates.

- The polar form for a nonzero linear output projection has full rank `2n`. The min-rank argument yields the unrestricted `2n - 1` bound. The slack-one argument strengthens it to `2n` in the specified small dimensions.
- Explicit bilinear circuits certify upper bounds and give exact unrestricted costs of 3 for `GF(2²)` and 6 for `GF(2³)`. The AES polynomial has its own irreducibility certificate and a verified 24-AND circuit.
- For programs of degree at most two, the proofs extract a binary linear code of dimension `n` and minimum distance at least `n`. Griesmer, Elias–Bassalygo, MRRW1, and certified radial Delsarte witnesses then yield the degree-restricted bounds, including the concrete cryptographic field sizes.
- The depth-two layer result constrains the distribution of AND gates under its depth and total-size hypotheses.

The included `MulMCSuperLogStarFloor` and `MulMCBoundedDepthLinearFloor` modules supply circuit definitions and supporting results.

**This package establishes zero zero-day breaks of deployed cryptography.** Its cryptographic field sizes are instances of an arithmetic circuit problem.
