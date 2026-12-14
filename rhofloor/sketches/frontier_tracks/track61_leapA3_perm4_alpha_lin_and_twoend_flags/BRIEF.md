# Track 61 · Stage 2 results

[The capstone](../../../RhoFloor/Frontier/Track61.lean#L14) exports 149 theorems. The [proof guide](PROOF_DRAFT.md) explains the arguments and the [status record](TRACK61_LEAN_STATUS.md) gives reproduction commands. The statements use Track 58's coefficient closure of affine determinant pencils, its pointed linear spaces and its legal XOR–AND circuits.

## Border determinantal complexity

* **T61.A1.** For every \(n\ge2\), \(A_n=J_n-nE_{nn}\) is a smooth real zero of the literal matrix permanent. The pointed dimension is exactly \(2n-2\), giving \(\overline{\mathrm{dc}}_{\mathbb R}(\mathrm{Perm}_n)\ge(n-1)^2+1\). The tangent witness has dimension \((n-1)^2\). Four sums of squares certify strict negativity. The first five bounds are 2, 5, 10, 17 and 26.
* **T61.A2.** For all \(d,N\ge3\), the complex sum of \(N\) degree-\(d\) powers has border complexity at least \(\min(N-1,\lceil dN/(d+2)\rceil)\). This is a lower bound. No equality of border complexity is asserted. For a pointed subspace of dimension \(m\ge2\) at the binary-weight zero, the proof gives \((d+2)m\le2N\). The proof keeps repeated evaluations and uses a right inverse to bound the off-diagonal rank.
* **N61.A1.** A complex evaluation code of length 17 and dimension 8 has distance at least 5 and cubic dimension exactly 14. The suggested distance-only lower bound of 16 fails.
* **T61.A3a.** For a nondegenerate symmetric complex matrix \(H\), a half-dimensional isotropic space \(Z\), and \(HM=M^TH\) with \(MZ\subseteq Z\), the characteristic polynomial of \(M\) is the square of that of its restriction. The formalization also proves the criterion for a raised linear functional to belong to \(Z\).
* **T61.A4a.** For a continuously differentiable homogeneous function over an RCLike field at a smooth zero \(p\), the dual-kernel argument yields \(\overline{\mathrm{dc}}\ge\lceil(N+1-\alpha_{\mathrm{Gauss}})/2\rceil\). Here the pointed space must lie on the zero set and its differentials must be collinear with the differential at \(p\), allowing zero differentials.

## Unrestricted multiplicative complexity

Let \(C\) be a legal circuit over a finite vector space over \(\mathbb F_2\). Let \(O\) be a subspace of its wire span of dimension \(r\ge1\).

* **T61.B1.** For \(d\ge2,\ A\ge1\), assume \(O\subseteq\mathrm{RM}(d)\) and degree-\(d\) tensor bias at most \(2^{-A}\) for each nonzero element. The proof gives
  \[
  C.\mathrm{mcSize}\ \ge\ r+p-1+\lceil A/d\rceil
  \qquad (0\le p\le d-2).
  \]
  Taking \(p=\lfloor\log_2(d-1)\rfloor\) gives the requested bound. Taking \(p=d-2\) strengthens it to \(r+d-3+\lceil A/d\rceil\). No internal degree cap is used. Computing all scalar coordinates of multiplication in a finite field of binary dimension \(n\) costs at least \(2n-1\) ANDs.
* **T61.B2.** For \(d\ge2\), the dimension of the wire span modulo its degree-\((d-1)\) part after \(t\) ANDs is at most \(\max(0,t+2-d)\). Thus \(O\cap\mathrm{RM}(d-1)=0\) implies \(C.\mathrm{mcSize}\ge r+d-2\). For \(n\ge4,\ s\le n-1\), the Track 58 state and all masks for distinct zero pairs cannot occur together by \(s-k\) gates if \(k\ge2\), or if \(k=1\) and the target has even weight.
* **N61.B1.** For every \(t\ge1\), a legal circuit uses \(2t+2\) ANDs on \(4t+2\) bits. Its rank-one quadratic output has exact bias \(2^{-(4t+2)}\). The wild count is \(2t+1\) and the wild excess rank is \(2t\). At \(h-\rho=r=1\) the proposed extension of Track 58's bonus overshoots by \(t-1\), with equality at \(t=1\) and failure for all \(t\ge2\).

## Scope

**WL61-A1 remains open.** Global emptiness of the complex \(\mathrm{Perm}_4\) incidence locus in \(\mathrm{OG}(7,14)\) and the proposed padded separation are unresolved. The abstract operator theorem does not decide that incidence problem. The finite-field ideal and Jacobian experiments, padded Jacobian comparisons and two-point degeneration in Stage 1 are outside the Lean package.

**WL61-B1 remains open.** No infinite family of explicit single-output Boolean functions with \(\mathrm{MC}(f_n)\ge n\) is obtained here. The general saturation claim for fixed input length and arbitrary gate count is not asserted. A finite function space has finite dimension. The verifier gives small exact attainment examples and a reachable odd-weight control. The asymptotic bias examples and field-inversion degree computations remain outside the Lean claims.
