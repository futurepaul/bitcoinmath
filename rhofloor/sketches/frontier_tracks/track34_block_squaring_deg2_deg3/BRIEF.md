# Track 34 Brief: Block-Squaring Degree-2, Degree-3, & Constant-Degree-`d` Non-Correlation on Literal Bitcoin `secp256k1` & `NIST P-521`, Helper ANDs (`h ≥ 7 / 15`), & `NIST P-521` Shift-Resultant Nonvanishing (via Irreducibility of Its Two Cubic Factors)

## Objective

Formalize Blueprint A Tier A-III (`A3.1`–`A3.3`) together with a self-contained finite-sum Riesz–Lyapunov & zero-aliasing trapezoidal kernel engine (`A1.1`–`A1.2`) as a pure finite-sum Lean 4 proof (zero explicit `MeasureTheory` usage; imports only 6 lightweight `RhoFloor` modules and zero heavy Era-2 shards), with zero warnings under `--wfail` and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.

## Core Deliverables

1. **Lean 4 formalization:** [`../../../RhoFloor/Frontier/Track34.lean`](../../../RhoFloor/Frontier/Track34.lean) (4,970 lines, compiles in 21s with 1.1 GB peak RAM on Core 3).
2. **Formal status & audit report:** [`../../../RhoFloor/Frontier/TRACK34_LEAN_STATUS.md`](../../../RhoFloor/Frontier/TRACK34_LEAN_STATUS.md).
3. **Proof draft & verification script:** [`PROOF_DRAFT.md`](PROOF_DRAFT.md) and [`verify_track34.py`](verify_track34.py) (5 independent numerical/algebraic/hygiene test suites, exits `0` under `python3 -W error -B`).

## Key Results Proved Unconditionally

1. **Zero-Aliasing Sub-Prime Trapezoidal Kernel + 1- and 2-Term Lyapunov Transfer (`A1.1`–`A1.2`):**
   - For any dyadic block length `k` with `2^{k+s-1} ≤ p` (`s ≥ 1`), choosing `A = 2^{k+s-1} ≤ p`, `B = 2^{k-1}`, `M = 2^{k+s}` eliminates all mod-`p` wrap-around aliasing and yields the exact kernel constant `K = (2^s + 1)/(2^s - 1) → 1`.
   - Both the 1-term Lyapunov certificate (`w₁(θ) = 1 + (2/7) sin(πθ)`, `λ₁ = 53/40`, `Cw₁ = 9/7`) and the 2-term Lyapunov certificate (`w₂(θ) = 1 + (7/20) sin(πθ) - (7/200) sin²(πθ)`, `λ₂ = 1323/1000`, `Cw₂ = 263/200`) are proved via pure rational/integer-scaled algebraic certificates.
2. **`NIST P-521` Shift-Resultant Nonvanishing (via Irreducibility of Its Two Cubic Factors) & Arbitrary-Cardinality Smoothness (`A3.2` Algebra):**
   - Certified inside the Lean kernel via `16 × 32 + 8 + 1 = 521`-squaring Frobenius witnesses that the sextic shift-resultant factor `(c³ - 9c)² - 27(4 - b₅₂₁²)` has no roots in `𝔽_{2⁵²¹-1}` (via irreducibility of its two cubic factors `c³ - 9c ± s₀`) and `x³ - 3x + b₅₂₁` has no roots in `𝔽_{2⁵²¹-1}`, giving `p521_2shift_globally_smooth` and `p521_cubic_ne_zero` alongside self-contained `secp256k1` cubic non-residuosity witnesses (`-1323`, `-7`).
   - Proved universally (`shifted_cubic_finset_prod_not_isSquare`) via `AdjoinRoot` + formal derivatives that on any globally shift-smooth curve, `∏_{s ∈ S} H(X + s)` is monic of degree `3|S|` and never a square in `𝔽_p[X]` for any nonempty `S : Finset (ZMod p)`.
3. **Iterated Dyadic Block-Squaring for Degree 2, Degree 3, & General Constant Degree `d` (`A3.1`–`A3.2`):**
   - Splitting `x = 2^r v + u` and applying Cauchy–Schwarz over `v` cancels the pure-`v` highest-degree block of `q(v, u) ⊕ q(v, u')`, dropping degree by `1` while doubling the shifted cubic product with strictly disjoint dyadic shift sets in `[0, p)` (zero shift collisions at every depth).
4. **Helper-AND Structural Collapse & Concrete `secp256k1` / `NIST P-521` Circuit Floors (`A3.3`):**
   - Defined `mcCircuitHelperCount` on `Track25.MCCircuit m 1` (counting non-terminal AND gates whose output wire is read by at least one later AND gate, while allowing arbitrarily many free terminal AND gates).
   - Proved `mcCircuit_helper_collapse_deg2` & `helperGateCount_nat_ge_of_deg2_corr`: fixing at most `h` affine equations collapses every helper AND to affine and every terminal AND to `deg ≤ 2`, giving `1 < 2^h · ε₂`.
   - **Threshold conventions (`Track34.lean:L3319-L3330`):** `THR_W ∘ Poly_d` and `MAJ_s ∘ Poly_d` require strictly positive signed margin (`0 < target x * ∑ w_i (-1)^{q_i(x)}`, ties excluded), and any constant bias represented by a degree-`0` polynomial counts toward `W = ∑ |w_i|` (or fan-in `s`), matching Blueprint A.
   - Concrete zero-hypothesis floors (2-term Lyapunov, including strict canonical `x < p` check on full width):
     - **Bitcoin `secp256k1`:** `THR_W/MAJ ∘ Poly₂ ≥ 69` (`m = 255`) / **`≥ 79`** (`m = 256` strict) (`≥ 62` with 1-term); **`h ≥ 7`** helper ANDs (`≥ 6` with 1-term); **`THR_W/MAJ ∘ Poly₃ ≥ 5`**.
     - **`NIST P-521`:** `THR_W/MAJ ∘ Poly₂ ≥ 17,330` (`m = 520`) / **`≥ 19,929`** (`m = 521` strict) (`≥ 13,643` with 1-term); **`h ≥ 15`** helper ANDs (`≥ 14` with 1-term); `THR_W/MAJ ∘ Poly₃ ≥ 45` (`m = 520`) / **`≥ 48`** (`m = 521` strict) (`≥ 41` with 1-term).

## Honest Boundaries & Attribution

- Track 34 establishes unconditional correlation bounds against **all** degree-`≤ d` `GF(2)` polynomials (especially `d = 2, 3`, and general constant `d` via `deg_d_block_squaring_corr_le`); it does **not** bound full-space or restricted-subgroup Gowers `U^{d+1}` uniformity norms, and does not threaten PRFs in `TC⁰` or `P/poly`.
- Built on Fouvry & Mauduit's 1996 Walsh–Riesz transfer work (*Math. Ann.* 305, pp. 571–599; *Acta Arith.* 77, pp. 339–351), the unconditional Stepanov–Weil engine (`RhoFloor.WeilCharSumEngine`), `BitcoinPQShrincsVsP521Floor`'s Lucas–Lehmer `P-521` field primality proof (predating Ben Carman's subsequent ECPP and group-order contributions), and `Track25.MCCircuit`.
