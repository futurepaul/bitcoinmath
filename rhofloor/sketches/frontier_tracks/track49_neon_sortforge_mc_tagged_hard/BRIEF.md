# Track 49 · Formalization brief

The [track49_master_capstone](../../../RhoFloor/Frontier/Track49.lean#L18) combines 35 component theorems without premises. The [proof draft](PROOF_DRAFT.md) follows the Lean arguments. The [status report](../../../RhoFloor/Frontier/TRACK49_LEAN_STATUS.md) records every declaration, the full dependency transcript and the verifier output. The three exploration files retain their original Git blobs from `ea3e804`.

## Results

| Problem | Certified result |
| --- | --- |
| Filling prices | A uniform per-triangle bound gives \(H_2\le\kappa_2\sum_\tau w_\tau\). For cones, raw and binary prices both have coefficient at most \(3\kappa_1\). |
| Cone over the Möbius ladder | On 16 base terminals, the maximum raw usage is 1536 and the maximum reduced usage is 936. Edge zero attains both, giving 6 and 117/32 after division by 256. |
| Element distinctness | Over the binary field, the degree is at most \(\lfloor M/2\rfloor w\) for all natural parameters. For \(2\le M\le2^w\), any unrestricted MC circuit or full-basis B₂ circuit needs at least \((M-1)(w-1)+s_2(M-1)-1\) multiplications or nonlinear gates, respectively. |
| Sharp examples | MC is 1, 2, 2 and 4 at \((M,w)=(2,2),(2,3),(3,2),(4,2)\). The lower bound gives 698 on 768 bits at \((64,12)\). |
| Symmetric functions | The coordinate derivative classes of \(e_{n-2}\) span dimension \(n\) modulo degree \(n-4\) for \(n\ge4\). The MC and B₂ floors are \(n-2\). MC attains this bound for \(n\ge6\) congruent to 2 or 3 modulo 4. This gives a gap of exactly two. |
| Quartic classes | Every class in \(\Lambda^4(\mathbb F_2^6)\) is represented by one product of two quadratics using four ANDs. |
| Signed measures | The optimal single-copy ratio is exactly the normalized Walsh \(L_1\) norm. Its base-two logarithm is at most \(n/2\). With \(k\) matched gates on a \((2n-k)\)-dimensional affine parametrization, the paired lower certificate is at most \((n+k/2)/2\). |

Here \(s_2\) denotes binary digit sum. Both circuit models and the degree filtration come from Track 38. Every MC witness is a straight-line program with affine readouts. The B₂ statements count nonlinear gates through Track 38's full-basis compiler.

## Repairs to the exploration arguments

1. **Maximum congestion needs a per-face estimate.** C2(4) infers a maximum from a total. The [concentrated_usage](../../../RhoFloor/Frontier/Track49SimplicialCeiling.lean#L104) family places one triangle in every filling, so one triangle receives \(N^3\) uses even with \(N+1\) available. A total of \(O(N^3\log N)\) gives an average across faces. A bound on the number of faces from above alone cannot even supply a lower bound on the averaging denominator. The weighted ceiling uses the stated maximum hypothesis, and the cone theorem proves that hypothesis directly. With bounded weights and per-filling area \(O(\log N)\), a direct star sum already bounds the price by \(O(N\log N)\). The argument supplies no general passage from cochain expansion to short, uniformly distributed chain fillings.
2. **Cone terminals and repeated edges matter.** The apex is the seventeenth vertex and is absent from the routing domain. Raw usage counts every traversal, including repetitions within one path. Only the binary version reduces modulo two. The kernel verifies closure on actual walks. On six vertices Lean proves a cut representation for complete-skeleton cocycles and a separating cocycle for the projective plane. The normalized expansion values 3/2 and 0 are finite Python checks. The ten missing projective-plane triangles give ten unfillable boundaries, all in the same nonzero homology class.
3. **Width one has zero Walsh bias.** The step in C1b requiring \(w\ge2\) misses \((M,w)=(2,1)\). Its truth weight is 2, its DC sum is 0 and the desired floor is 0. Subtracting the DC sum from \(2^{Mw}\) gives divisibility of twice the truth weight uniformly. The [distinctness_unrestricted_mc_floor](../../../RhoFloor/Frontier/Track49DistinctnessMC.lean#L237) retains the full requested range. In natural arithmetic the subtraction by one comes last. The matching and degree results also cover zero dimensions and an oversubscribed alphabet.
4. **The two-copy inequality has a specific direction.** In A1(2b) the lower certificate is \((\log_2 L_1+k)/2\). The [two_copy_l1_mc_ceiling](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L1059) bounds that number separately by actual MC cost and by \((n+k/2)/2\). A constant function at \(k=0\) disproves a universal MC floor of \(n/2\). Agreement of arbitrary internal wires need not define an affine subspace or have codimension equal to the number of gates. Lean requires affine input maps, the dimension equation and at least \(k\) actual agreements. The familiar \(2n/3\) is the fixed point of \(m\le n/2+m/4\) when one tries to certify the entire cost with \(k\le m\). It is not a uniform bound on the numerical certificate for arbitrary large \(k\).
5. **The four-AND statement concerns the top class.** Under Boolean substitution, repeated variables lower degree. The [lambda4_f2_6_mc_le_4](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L719) circuit matches modulo degree three. It makes no claim that every given square-free homogeneous representative, with its lower coefficients prescribed, costs four gates. The syzygy and the coordinate quotient rank are proved independently of the empirical jet tables.

The unproved search directions in [WISH_PROOFS.md](WISH_PROOFS.md), the general compilation estimates and the empirical saturation claims are outside this capstone. In particular, these results do not resolve a superlinear unrestricted MC bound.

## Reproduction

Run the build and verifier commands in the [status report](../../../RhoFloor/Frontier/TRACK49_LEAN_STATUS.md) from the Lean project root. The default verifier is a standard-library Python program. Its optional `--lean` mode also reads the built environment, checks every conjunct by definitional equality and compares fresh dependency output byte for byte.
