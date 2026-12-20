import RhoFloor.Frontier.Round67L.Lane66FPrecolorTwoThirds
import RhoFloor.Frontier.Round67L.Lane66SJointSumResMod6
import RhoFloor.Frontier.Round67L.Lane66NFracRowOrderSP
import RhoFloor.Frontier.Round67L.Lane66WDigitDecAndNuclearDeg
import RhoFloor.Frontier.Round67L.Lane64X66XTwoGenAndAdaptKernel

/-!
# Round 67L — Frontier Lean 4.36.0 Double-Summit Cementing Umbrella

Aggregates the five Round 67L Lean 4.36.0 modules formalizing the Round 64–66
summit theorems and diagnostic walls across all five active lanes:

1. `RhoFloor.Frontier.Round67L.Lane66FPrecolorTwoThirds` — **Lane F Summit (`66F`):**
   Pre-coloring sample-energy independence, exact continuum certification for
   `m + 2k/3 - O(√k)` universal composition, tight dual converse & second coupled
   dual (`gain_iff`), and `B_2` wire-relation inequality `(18)`.
2. `RhoFloor.Frontier.Round67L.Lane66SJointSumResMod6` — **Lane S Summit (`66S`):**
   Joint binary/ternary subset-sum attainment (including unconditional kernel proofs
   of `YuKeevashPermHyp` for `d ≤ 2`), VC-controlled linear edge-loss budget,
   Raz–Tzameret syntactic `Res(MOD_6)` soundness & `Ω(n^2 log^{4/21} n)` / `1/6`
   scaling, and exact pebbling ceiling (`price_method_ceiling` at `n^2 log n / log log n`).
3. `RhoFloor.Frontier.Round67L.Lane66NFracRowOrderSP` — **Lane N (`66N`):**
   Fractional row-order Stored-SP debt rule (`exact_debt_rule_iff`), polynomial
   compilation of the unchanged `65N` `h^{Θ(h)}` family, `theta_sandwich`
   (`induced-matching ≤ θ ≤ rect-cover`), and 3-layer (plus `a ≥ 43` 4-layer)
   transversality for shared-score width-2 `R(CP)`.
4. `RhoFloor.Frontier.Round67L.Lane66WDigitDecAndNuclearDeg` — **Lane W (`66W`):**
   Digit-decoding prescribed-weight pair-CAPP, actual spectral nuclear norm
   `∑ √λ_i(MM^T)`, sharp `AND_k` degree induction, algebraic Pell witness
   (`4·181² - 3·209² = 1`), and Walsh-free `2^{O(log^3(nW))}` rank ceiling
   (`B × k²` factorization & `ACC[2]` MOD_2 leaf zeroing).
5. `RhoFloor.Frontier.Round67L.Lane64X66XTwoGenAndAdaptKernel` — **Lane X (`64X`–`66X`):**
   Self-contained linear `Θ(t)` two-generator binary codes (`AltAlg`, rate `11/12`,
   Schur inclusion, adaptive full-witness privacy), guard-charged deletion expansion,
   dense-group envelope variance, `q`-binomial subspace Möbius inversion & adaptive
   full-kernel telescope, and `cert_or_sep` nonlinear virtual-residue separation.
-/
