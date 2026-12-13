# Full B₂ circuit bounds and affine dispersers

The complete `FullB2Beyond3nFloor` and `Explicit4nAffineDisperserFloor` modules prove gate-count bounds over the basis of all 16 binary Boolean operations, including `4n - 8d` for a `d`-dimensional affine disperser. They construct explicit field-based dispersers, provide a bit-vector evaluator, and formalize the limit of the stated local gate-elimination potentials.

The full curve section is included. It instantiates the same multipoint bound on secp256k1, P-521, and the anomalous curve `E/F₁₁`.

Build with `LEAN_NUM_THREADS=2 taskset -c 0-3 lake build Challenge Solution Audit` from this directory. See [PROOF.md](PROOF.md) for the scope of the bounds.

**This package establishes zero zero-day breaks of deployed cryptography.**
