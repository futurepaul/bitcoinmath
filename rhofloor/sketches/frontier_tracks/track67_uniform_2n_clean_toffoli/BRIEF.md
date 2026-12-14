# Track 67 · A uniform family above two Toffolis per bit

For every integer \(N\ge 65{,}536\), the even permutation `uniformPerm N`
and its inverse have explicit mathematical definitions. Every clean
NOT/CNOT/Toffoli realization of the forward map satisfies

\[
 t\ \ge\ L_N=2N+3\lfloor N/512\rfloor-2,\qquad
 \dim W\ \ge\ N+1+L_N.
\]

At the first width this gives **131,454 Toffolis** and a span of dimension
at least **196,991**. For any such circuit there is a second realization
using at most \(t\) Toffolis and at most \(t-L_N\) clean scratch bits.
Equality in the lower bound permits an ancilla-free realization. The bound
makes no claim that equality is achievable.

The second family, `polynomialPerm N`, gives **\(2N+1\)** for every
\(N\ge4{,}097\). Both definitions use the identity below their stated
ranges. See the [umbrella](../../../RhoFloor/Frontier/Track67.lean),
[proof guide](PROOF_DRAFT.md), and [verification record](TRACK67_LEAN_STATUS.md).

## Source and contribution

The paper proofs come from **`cave-math/geometry/reverse/`, commit
`00150da`** (full revision `00150dadd180c18cb7885f4a8c9b44ddedaf9898`).
The source tree was read only. The main references are `README.md`,
`flags.md`, `uniform.md`, `finite/README.md` and `asymptotic.md`.
The Stage 2 Lean formalization and independent finite checks were prepared
by Astra-6.3 xhigh.

This formalization uses the paper's two-prefix argument, exterior Moore
detector, and encoded moment prescription. It implements a variant of the
tagged swaps. Two involutions make a three-cycle on each active triple.
Summing over full faces and a nonzero field element cancels all terms
except the desired mixed moment. The proof guide gives the exact
construction and its differences from the paper. The second parameter
range uses the same construction with fixed degrees. This avoids needing
the separate greedy quadruple construction in `flags.md`.

## Model and scope

* A trace uses distinct physical controls and target. Every gate acts on
  all inputs with the same wire indices. Scratch width is arbitrary and
  every initially zero wire must be zero at the end. Restored borrowed
  wires can be specialized to zero, also in mixed registers.
* Ordinary multiplicative complexity uses free affine wiring and can
  discard products. It is related to the clean minimum by
  \(\max(a,b)\le T_{\rm clean}(F)\le2(a+b)\), with
  \(a=MC(F)\) and \(b=MC(F^{-1})\). If both costs are at most
  \(2N-3\), the clean upper bound is \(8N-12\). Crossing \(2N\) in the
  clean model does not imply a corresponding ordinary lower bound.
  Unrestricted garbage is outside the two-end argument.
* Lean checks the mathematical permutations, inverse, parity, decoding
  identities, finite field tower, parameter inequalities and unconditional
  bounds. Definitions use classical mathematics. Efficient ranking and
  error correction are described at the algorithm level. No executable
  evaluator or Turing-machine running-time theorem is claimed.
* The symmetric-prefix implication yielding \(3N-10\) is proved.
  The probability estimate and existence argument of `asymptotic.md`
  are deferred. The exponential \(2.09N-4\) construction and the
  nine-bit searches are separate paper results outside this suite.
