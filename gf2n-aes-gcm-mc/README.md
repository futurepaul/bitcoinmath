# Multiplicative complexity of binary finite fields

This package formalizes lower and upper bounds for computing multiplication in `GF(2^n)`. It includes basis-independent and polynomial-modulus formulations, unrestricted AND-gate bounds, explicit small circuits, degree-restricted coding bounds, and a depth-two layer bottleneck.

The unrestricted lower bound is `2n - 1`, with `2n` for `3 ≤ n ≤ 9`. The AES field result gives 16 to 24 AND gates in the unrestricted model. The stronger lower bounds of 20 for AES, 425 for the GCM-sized field, 790 for B-233, and 964 for B-283 use the degree-at-most-two program hypothesis.

Build with `LEAN_NUM_THREADS=2 taskset -c 0-3 lake build Challenge Solution Audit` from this directory. See [PROOF.md](PROOF.md) for the proof structure and hypotheses.

**This package establishes zero zero-day breaks of deployed cryptography.**
