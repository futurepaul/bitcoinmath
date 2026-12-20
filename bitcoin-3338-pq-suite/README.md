# Bitcoin classical and post-quantum proof suite

This package collects the four Lean modules labeled Bitcoin `#3338` in the source project.

- `BitcoinPQShrincsVsP521Floor` covers P-521 field primality and generator arithmetic, twist and embedding-degree certificates, BBBV search bounds, SHRINCS hash-based reductions, and the two-dimensional Shor calculation.
- `ZhandryCollisionAndLatticePQFloor` covers the compressed-oracle collision bound, multi-target and salted preimage models, SIS and Module-SIS reductions, and integer and transform parameters for ML-DSA and Falcon.
- `BitcoinHybridAndThresholdSchnorrFloor` covers the adaptive hybrid signature game, a commit–reveal migration model, Schnorr, MuSig2 and FROST identities, Shamir secrecy, and block-weight accounting.
- `InverseU3ClosureAndQac0Floor` covers inverse-map bounds with stated hypotheses, Walsh correlation inequalities, the secp256k1 GLV endomorphism, and the anomalous-curve comparison.

For SHRINCS, see the [draft-specific weight and capacity estimates](PROOF.md#shrincs-weight-and-capacity). The original challenge retains the fixed inputs from Sketch 73.

Build with `LEAN_NUM_THREADS=2 taskset -c 0-3 lake build Challenge Solution Audit` from this directory. See [PROOF.md](PROOF.md) for model details.

**This package establishes zero zero-day breaks of deployed cryptography.**
