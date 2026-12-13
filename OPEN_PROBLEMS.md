# Open Problems & Contributor Bounties

Self-contained Lean 4 targets where collaborators (humans or agents) can land clean, non-conflicting PRs against `futurepaul/bitcoinmath`.

### Rules for Every Lean 4 PR
1. **Zero proof holes or trust escapes:** zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `unsafe`/`extern`/`implemented_by`.
2. **Standard axioms only:** every public theorem must pass `#print axioms` with strictly a subset of `[propext, Classical.choice, Quot.sound]`.
3. **Clean build:** zero compiler errors and zero warnings; verify with `lake env lean <YourFile.lean>` (or `lake build Challenge Solution Audit` inside standalone packages).
4. **Honest scope:** every docstring and PR description must state exact hypotheses and avoid overclaiming beyond the formal Lean statement.

---

## Tier 1 — High-Leverage Quick Wins (Ideal First PRs)

### 1. Literal Unconditional NIST P-521 Sharp Weil Bound (~50–150 lines)
- **Context:** [`Track18.lean`](rhofloor/RhoFloor/Frontier/Track18.lean) proves `nist_type_a_neg3_expSum_sharp_weil` unconditionally for any prime `p ≥ 5` and cofactor-1 prime-order curve `y² = x³ - 3x + b` meeting two Hasse-margin inequalities. Ben Carman's [`P521UnconditionalECPP.lean`](rhofloor/RhoFloor/P521UnconditionalECPP.lean) proves `p521_n_prime` unconditionally in the Lean 4 kernel!
- **Goal:** Wire `p521_p`, `p521_n`, `p521_b`, `p521_G` into `nist_type_a_neg3_expSum_sharp_weil` (discharging `p521_p.Prime`, smoothness `Δ ≠ 0`, `G ≠ 0`, `n • G = 0`, and both Hasse margins) to obtain the 100% unconditional sharp Weil bound (`≤ 4√p` for `η ≠ 0`, `≤ 3√p` for `η = 0, ξ ≠ 0`) on literal NIST P-521.

### 2. Concrete NIST P-521 Non-Generic Circuit Floors (Track 6 Transfer)
- **Context:** [`Track6.lean`](rhofloor/RhoFloor/Frontier/Track6.lean) proves paired-sine and `c = 1/10` plateau floors on `secp256k1` (`MAJ ∘ RealLTF ≥ 5.65M`, `THR ∘ THR ≥ 17`, `MAJ ∘ Poly₂ ≥ 13`, `SYM ∘ AND₂ ≥ 166` + compressed-key inheritance).
- **Goal:** Instantiate the exact same `c = 1/10` theorems on literal NIST P-521 (`p = 2^521 - 1`), certifying the scaled P-521 floors (`THR ∘ THR ≥ 34`, `MAJ ∘ Poly₂ ≥ 1,223`, `SYM ∘ AND₂ ≥ 1.49M`, plus compressed-key inheritance) cleanly in Lean 4.

### 3. Unified Track 12 + Track 19 Degree-3 & Affine-Stepped `MM_n` Composition Module
- **Context:** [`Track12.lean`](rhofloor/RhoFloor/Frontier/Track12.lean) (`stepA_deg3_program_erasure` and affine-stepped reduction at `L6035–6154`) and [`Track19.lean`](rhofloor/RhoFloor/Frontier/Track19.lean) (`track19_subspace_deg2_sharp_square_tensor_rank_le`) are each standalone Mathlib4-only files with mathematically equivalent `MCCircuit` definitions not yet linked inside a single Lean module.
- **Goal:** Create a single clean module composing both directly in Lean 4 to prove `f2MMTensorRank (n - Nat.sqrt (2 * cubicSpanDim C.program)) ≤ 2 * C.mcSize` end-to-end with zero gap.

---

## Tier 2 — Deep Frontier Problems

### 4. Unconditional `E1` (`α ≠ 0` Lang-Twisted Exponential Sums) on Smooth Elliptic Curves & `secp256k1`
- **Context:** Track 18 discharged the `α = 0` slice (`ψ(ξ x + η y)`) unconditionally; Track 21 (WIP) discharges Fence 1 (`L`-polynomiality `deg ≤ 4 / 3`) for all `(α, ξ, η)` and builds the multi-pole Bombieri–Stepanov engine.
- **Goal:** Construct the concrete `n`-pole Lang–Artin–Schreier curve ring (`t^p - t = ξ x(L(Q) + R(P₀)) + η y(L(Q) + R(P₀)) + c`) with Riemann–Roch lower bound and Bézout zero count, making `HasLangSheafEllipticBound` (`E1`) 100% unconditional on `secp256k1` and P-521.

### 5. Unconditional `G4` 4-Point Shift Exponential Sum (`≤ 12√p` / `≤ 14√p`)
- **Context:** Discharging `G4` inside Lean 4 would make the `73.8M` (`G4`-only) and `85.8M` (`G4+E1`) non-generic circuit floors on `secp256k1` in `Track6.lean` completely unconditional.
- **Goal:** Discharge Fence 1 (`L`-polynomiality) and Fence 2 (Bombieri–Stepanov on the fibered genus-4 cover) for the 4-shift sum `G4`.

### 6. Exact Avoiding Codimension of Rectangular `X * Yᵀ` (`3 ≤ m < b`)
- **Context:** [`Track17.lean`](rhofloor/RhoFloor/Frontier/Track17.lean) classified all square cases (`minAvoidCodim(m, m, K) = 2` except `(1, 1)` and `(2, 2, 𝔽₂)`). [`Track20.lean`](rhofloor/RhoFloor/Frontier/Track20.lean) closed ALL codim-`(b - m + 1)` rectangular sheets (strictly coupled included!) over every field `K`, proved exact `minAvoidCodim(2, b, K) = b` for all `b ≥ 3`, and exhibited a universal sub-`b` avoiding witness of codimension `(b - m + 1)(b - m + 2)` (`6 < 7` at `(6, 7)`).
- **Goal:** Close the remaining bracket `b - m + 2 ≤ minAvoidCodim(m, b, K) ≤ min(b, (b - m + 1)(b - m + 2))` for `3 ≤ m < b` (first open case: `(m = 3, b = 4)` where probing points to `4`).

### 7. Closing Odd-`b` Hyperbolic Zero-Fiber Covers (`Q_{2k+1}⁻¹(0)`, `b ≥ 5`)
- **Context:** [`Track20.lean`](rhofloor/RhoFloor/Frontier/Track20.lean) proved exact `cover(Q_3⁻¹(0), 𝔽_q) = q² + q` over every finite field `𝔽_q`, universal odd-`b` covers over every `𝔽_q` (`q⁴ + q² + q - 2` at `b = 5`), and asymptotically optimal `(1 + O(2^{-k})) 2^{2k}` odd-`b` covers over `𝔽₂` (`≤ 2^{2k} + 3 · 2^k`, narrowing `b = 5` to `[18, 20]` and full cube to `[49, 51]`, with `b = 7 → 82`, `b = 9 → 274`).
- **Goal:** Determine exact `cover(Q_5⁻¹(0), 𝔽₂) ∈ [18, 20]` (and over `𝔽_q`: `[q⁴ + 2, q⁴ + q² + q - 2]`) and pin down the exact lower-order term `cover(Q_{2k+1}⁻¹(0)) - q^{2k}` for odd `b ≥ 5`.

### 8. Semaev `S₃`/`S₄` Complexity & Non-Generic Prime-Field Bounds
- **Context:** Ben Carman's [`SemaevS3S4Identities.lean`](rhofloor/RhoFloor/SemaevS3S4Identities.lean) establishes exact universal algebraic identities (`S₃` étale cubic trace, P-521 Waring rank-5, `S₄` Ferrari resolvent splitting & perfect-square discriminant).
- **Goal:** Formalize degree-of-regularity / Macaulay-rank lower bounds or explicit algebraic-circuit complexity bounds for structured Semaev polynomial systems over `secp256k1` and P-521.

### 9. Breaking Past `liminf t / n² ≥ 1/2` for Degree-3 / Degree-4 `MM_n` Circuits
- **Context:** Track 19's `c*(n, h, K) = n - ⌊√h⌋` saturates the codimension-only polarized erasure ceiling (`h = 2t` vs `h = n²`).
- **Goal:** Find a non-codimension-only argument (exploiting cubic/quartic algebraic structure beyond linear subspace restriction) that breaks past `t = n²/2` for `m = o(n^{9/4})`.
