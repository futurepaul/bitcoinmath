# Track 63 · Finite rigidity and avoidance certificates

Stage 2 proves a rigidity transfer for binary matrices, rational tests for avoiding local generators, and a construction that works simultaneously over an entire kernel coset. The [proof guide](PROOF_DRAFT.md) gives the input conditions. The [verification record](TRACK63_LEAN_STATUS.md) indexes every source declaration and includes the reproducible audit.

## What Lean establishes

| Result | Scope |
| --- | --- |
| [epsBiased2m_rigidity_lb](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L250) | With-replacement column probes, exact pairing and signal estimates, and a strict lower bound for the existing matrix rigidity definition. The numerical tail and signal inequalities are explicit hypotheses. |
| [bchExpander_rigidity_band](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L604) | At length N = 2^(bh), the endpoint 2^((b−g)h) exceeds √N for 4 ≤ g < b/2. Under the check-distance, operator, walk and decay hypotheses, every integer r above √N through this endpoint has r R(r) > N² (log₂ N)² / (64 a b²), where b ≤ 4a and h ≥ 4. |
| [macWilliams_krawtchouk_code_duality](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L404) and [gamma_chi2_cp_master_ceiling](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L428) | Arbitrary finite uniform row samplers give the dual collision identity. Normalized nonnegative spectral weights and bounded real biases give the two-branch scalar ceiling for any positive collision parameter. |
| [sparse_ballIndicator_ttStar](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L651) | An actual sparse error places each low-rank output in its translated syndrome ball. Their weighted intersections satisfy the finite rank inequality without any noise distribution. |
| [andXor_polyTime_mPow1PlusInvQ_avoid](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L765) | A supplied 2q-wise sign sampler yields a seed, surviving core, three exact trace checks and an avoided output. The finite size conditions give the exponent 1 + 1/q. |
| [all256_local3_avoid](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L1151) | Arbitrary mixed three-input truth tables, with negations and repeated indices allowed. A repeated-table core carries either a parity check or three rational tests controlling seven Walsh terms. This proof uses a larger constant than the specialized AND+XOR theorem. |
| [goldreich4_pairCore_avoid](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L859) | A complete extraction on the high-degree paired case. The general Goldreich4 argument has separate Fourier, asymmetric trace, coloring and bucket bounds. The full low-codegree expectation and dyadic analysis remain outside Lean. |
| [mixedRigidityGen_superlog_d_quotient_avoid](../../../RhoFloor/Frontier/Track63SuperlogCosetQuotientAvoid.lean#L248) | One matrix works for every kernel shift, with a concrete excluded affine output. The height is (d+1)(r+1). A second proof reaches height d+r+2, and unaligned blocks cover all d < N² at rank zero. |
| [cosetAvoidRankLe_iff_not_mem_bilinearRange](../../../RhoFloor/Frontier/Track63SuperlogCosetQuotientAvoid.lean#L305) | Rim Wall 63-2 is an exact equivalence for an arbitrary binary linear map, with no surjectivity assumption. |

## Reading the claims

The code matrices and sign samplers are inputs to the efficient versions. The development supplies a full-cube sign sampler unconditionally. It does not construct an asymptotic BCH or expander family, verify a Turing-machine runtime, or implement Gaussian elimination in Lean. Explicit here means the matrix formula, parameters and witness conditions are given. The coset proofs are existence results using finite-dimensional linear algebra.

The [Stage 1 notes](WISH_PROOFS.md) remain unchanged. Their random-matrix calculation in §1.2 bounds the contribution for full-rank differences of probes. The omitted rank-deficient pairs need a separate estimate before that argument can yield the stated exponential collision bound. The finite ball theorem is independent of that step. The identity example concerns the rank attainable after N edits. Its rigidity at target rank zero is N.

**WL63.1 remains open.** An explicit collision estimate for the translated balls, or another route to products beyond N² log² N, is still needed.

**WL63.2 remains open.** The remaining goals include true linear stretch for AND+XOR, stronger Goldreich5 avoidance and deterministic avoidance of dense bilinear images at large kernel dimension.

From this directory run `taskset -c 6 python3 -W error -B verify_track63.py`. The optional `--replay` additionally rebuilds, checks each module with warnings fatal and repeats both Lean audits.
