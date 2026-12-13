# Full B₂ proof guide

`FullB2Beyond3nFloor` proves the `3n - 4d`, `4n - 10d`, and `4n - 8d` bounds in the circuit model where each of the 16 binary Boolean operations costs one gate. Its gate-elimination argument tracks residual circuits and affine restrictions. The counting argument supplies an existential family, and the Walsh and inner-product results give additional bounds.

`Explicit4nAffineDisperserFloor` constructs explicit dispersers using prime-degree binary field extensions, linear Cauchy–Davenport, Moore determinants, and a dynamic program for the symmetric polynomial. The asymptotic theorem quantifies over the target coefficient, with a sufficiently large input length and an irreducible modulus in its conclusion. The local-potential results prove limits for the specific inequalities encoded in the Farkas certificates.

The final curve section of `FullB2Beyond3nFloor` uses two affine point encodings per curve, with opposite low bits of the x-coordinate, to pull back a Boolean disperser computed on blocks. It supplies concrete witnesses for secp256k1, P-521, and the anomalous curve `y² = x³ + x + 5` over `F₁₁`, whose group order is checked by enumeration. All three inherit the same conditional circuit bound `4m ≤ size + 8d` when the circuit computes the specified disperser on the two-point product domain.

**This package establishes zero zero-day breaks of deployed cryptography.** The anomalous curve meets the same pullback bound as secp256k1 and P-521, so this bound is compatible with an easy discrete-logarithm problem.
