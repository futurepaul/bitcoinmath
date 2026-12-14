# Track 64 · Stage 2

Import `RhoFloor.Frontier.Track64` and open `RhoFloor.Track64`. The umbrella theorem
`track64_master_capstone` conjoins the complete statements of the public component
theorems. The proofs use Track 58's Grassmannian bound for `borderDC`, the Track 61
permanent and Hessian-algebra results, and the existing legal XOR–AND circuit model.

## What Lean proves

| Result | Parameters | Conclusion |
| --- | --- | --- |
| T64.A1 and 64A-1 | Any field, any permanent zero, n ≥ 2 | A pointed vanishing space of dimension ≥ 2n − 2. Over the reals the smooth minimum is 2n − 2 and each tangent Hessian inertia index is ≤ (n − 1)². |
| T64.A3a | Even k ≥ 4 | The sum of k disjoint cubic monomials has complex border dc ≥ 3k/2 + 1. |
| T64.A3b | Six coordinates of a symmetric 3 × 3 matrix | The trace of its cube has complex border dc ≥ 4. |
| T64.A2a | d ≥ 3, N ≥ 2d − 1 | Complex border dc ≥ ⌈3N/5⌉ − (d − 2) for every weight-d power-sum expression with nonzero one-part coefficient, including the elementary, complete homogeneous and hook Schur forms. |
| T64.A2b | Even d ≥ 4, N ≥ 2d − 1, every complex c | The form p_d + c p₂^(d/2) has complex border dc ≥ ⌈(d − 1)N/(d + 1)⌉ − 1. |
| T64.B1 | Exact degree d, at most d − 1 ANDs | k annihilator differences cost 2k degrees. If a first difference drops three degrees, each further annihilator difference still costs two. The weighted ANF bound is d and every annihilator coset has degree ≤ ⌊d/2⌋. For d ≥ 3 and ⌈d/2⌉ ≤ r < d the sum of disjoint products of lengths d and r needs ≥ d ANDs. |
| T64.B2 and 64B-1 | Permutations F on N bits | Span cost ≤ MC(F) + MC(F⁻¹). A successful (r,k) moment test with 1 ≤ r ≤ N − 2 forces MC(F⁻¹) ≥ N + k. For N ≥ 3 a four-point indicator costs ≤ N − 2, yielding a universal common signal and k ≤ N − 3 at r = 1. |
| T64.B4 | Clean computation with t Toffolis and total augmented span dimension ≥ N + 1 + L | A clean implementation uses ≤ t Toffolis and ≤ t − L scratch bits. |
| N64.B1 | Binary field extension of dimension N ≥ 3 | On every two-plane the corrected inversion moment form has rank exactly two. |

The complex bounds use natural-number subtraction. Their asymptotic slopes exceed
one half for fixed d. The formulas include an additive loss, so a strict improvement
over half does not follow for every small N. The two-end ceiling limits the proof
method. It places no upper bound of 3N − 6 on the actual cost of every permutation.

## Computational evidence and open questions

[The independent verifier](verify_track64.py) checks the two local DFT chart ranks
(T64.A4), rational apolar Hilbert functions (64A-2), and the finite reverse-product
criteria for two applications of the AES S-box and the seven-bit permutation
(T64.B3). The thresholds 15 and 12 use the Stage 1 criteria. These finite
computations are separate from the Lean capstone.

* **WL64-A1 remains open.** Establish global emptiness for the relevant complex
  orthogonal Grassmannian sections for the 4 × 4 permanent, or obtain a nonlinear
  border-apolar separation of the padded 3 × 3 permanent from the 5 × 5 determinant.
* **WL64-B1 remains open.** Settle the spare-gate weighted bound, exhibit the
  proposed single-output lower bound ≥ n beyond degree n − 1, or find an explicit
  family with span cost > 4N − 6.

[Proof guide](PROOF_DRAFT.md) explains the models and alternative arguments.
[Validation record](TRACK64_LEAN_STATUS.md) gives exact checks, counts and limits.
The three Stage 1 files are preserved at commit `8f599550a46553294f30c11530cf1e028a4500bb`.
