# `p521-unconditional-sweep`: 100% Unconditional Literal `NIST P-521` Circuit & Router Sweep (Generator-Averaged `lsb(k)`, Single-Key Truncated Pólya–Vinogradov + Mersenne `(396, 125)` `isValidP521X`, & `x`-Only Algebraic Routers)

> **Lean Toolchain:** `leanprover/lean4:v4.36.0` · **Mathlib4:** `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
> **Verification Standard:** Self-contained, 100% pure-Mathlib4 Lean 4 (`module`) package (`Challenge.lean`, `Solution.lean`, `Audit.lean`, `comparator.json`, `formalization.yaml`, plus independent arithmetic & hygiene verifier `verify_track26.py`). Every `.lean` file (all 16 files) is strictly under `6,000` lines, and every new Track 26 module (`P521Sweep/Defs.lean`, `P521Sweep/GenAvgFloors.lean`, `P521Sweep/SingleKeyPolyaWeil.lean`, `P521Sweep/RouterFloors.lean`, `Solution.lean`, `Audit.lean`) runs with **default `maxRecDepth`**, **default `maxHeartbeats`**, **zero `linter.*` overrides**, and **zero** forbidden tokens.
> **Scoped Axiom & `sorry` Guarantee:** Across `Solution.lean`, `P521Sweep.lean`, and all 12 modules in `P521Sweep/`: **zero** `sorry`, **zero** `admit`, **zero** custom `axiom`, **zero** `native_decide`, **zero** `unsafe`, **zero** `implemented_by`, **zero** `extern`, and **zero** `maxHeartbeats`. `Challenge.lean` carries ONLY the 20 intentional headline theorem `sorry` stubs audited against `Solution.lean` by `Audit.lean`, with **zero** `sorry` in all 89 `definition_names` and all 13 curve/field model setup theorems/instances (`p521_p_prime`, base-point nonsingularity, etc.) and **zero** internal proof-witness leaks (`boxEraseCorner`, `p521ValidBox396_125`, `partialSignMatrix`, `swValidLsbMatrix`, `HasOpNormLe`, `SeparableLTF`, `ThrOfLTF`, `MajOfLTF`, `RealThrOfLTF`, `chiMat`, `oddParitySign`, and ECPP/Weil certificates are excluded from `Challenge.lean`). All 20 headline theorems in `Solution.lean` depend strictly on `[propext, Classical.choice, Quot.sound]`.
> **Attribution:** Authored by Paul Miller with AI assistance and mechanically verified in the Lean 4.36.0 kernel (`Audit.lean`). Builds on Bombieri (1973, *Sém. Bourbaki* 430), Stepanov (1972, *Izv. Akad. Nauk SSSR*), Forster (2002, *JCSS* 65(4)), Paturi & Simon (1986, *JCSS* 33(1)), Muroga (1971) / Muroga–Toda–Takasu (1961), Goldmann–Håstad–Razborov (1992), and Goldwasser–Kilian (1986) / Atkin–Morain (1993). Uses Mathlib's Lucas–Lehmer `p521_p_prime` field-primality proof (`P521Sweep/P521Base.lean`), embeds **Ben Carman's** Lean 4 Goldwasser–Kilian ECPP verifier, 27-step `NIST P-521` subgroup-primality certificate, and exact group-order / cofactor-1 proofs (`P521Sweep/ECPP.lean`, `P521Sweep/P521.lean`, `P521Sweep/P521Order.lean`, PRs #2 & #4), and embeds the pure-Mathlib4 Stepanov–Weil character-sum engine (`P521Sweep/WeilCharSumEngine.lean`), Forster–Muroga engine (`P521Sweep/ForsterMurogaEngine.lean`), and short-Weierstrass `x`-only router engine (`P521Sweep/RouterEngine.lean`). Prior to external peer review, new results are stated as *proved and verified here* rather than claimed as peer-reviewed priority results.

---

## Abstract

This standalone pure-Mathlib4 package exports **20 unconditional, zero-hypothesis headline theorems** in [`Solution.lean`](./Solution.lean) against [`Challenge.lean`](./Challenge.lean) on **literal `NIST P-521`** (`secp521r1`, $y^2 = x^3 - 3x + b_{521}$ over $\mathbb{F}_{2^{521} - 1}$), discharging ALL primality, base-point order, and cofactor-1 hypotheses directly inside Lean's kernel (`p521_p_prime` via Lucas–Lehmer, `p521_n_prime` via 27-step Goldwasser–Kilian ECPP, `p521_addOrderOf_G`, and `p521_fintype_card_eq_n` via Stepanov–Weil's Hasse bound):

1. **Upgrade A2 — Zero-Hypothesis Generator-Averaged `NIST P-521` `lsb(k)` Floors (3 Theorems):**
   - Exact no-2-torsion (`p521_cubic_ne_zero`: $\forall x \in \mathbb{F}_{p_{521}},\; x^3 - 3x + b_{521} \neq 0$, deduced from odd prime order $|E(\mathbb{F}_p)| = p_{521,n}$).
   - Self-contained short-Weierstrass cubic Bézout shift-collision ($\le 4$) + Schatten-4 generator-averaging engine wired unconditionally onto literal `p521_G` (`p521_generator_avg_maj_thr_and_signRank_unconditional`, `p521_generator_avg_tc0_depth2_ge_30_unconditional`), establishing **two separate** `≥ (p521_n - 1) / 2` ($\ge 50\%$) generator-population bounds over $G_\alpha = \alpha^{-1} \cdot p_{521,G}$:
     - **Population 1 (`≥ 50%` of generators):** simultaneously forces **`280,000,000,000,000 < s`** and **`2 ^ 48 < s`** ($> 2.81 \times 10^{14}$ neurons, **zero Weil**!) for every unbounded-weight `Depth2MajCircuit 521 s` on `swValidSet 262 259`, **`29 ≤ s`** for every completely unrestricted `Depth2ThrCircuit 521 s`, and **`30 ≤ C.size`** for every `TC0Circuit 521 2`.
     - **Population 2 (`≥ 50%` of generators, separate cardinality bound):** forces **`2 ^ 34 ≤ signRank (boolSignMatrix F)`** ($> 1.71 \times 10^{10}$) for every total Boolean extension $F : \mathrm{Fin}(2^{343}) \to \mathrm{Fin}(2^{177}) \to \mathrm{Bool}$ agreeing on `swValidSet 343 177`.
2. **Upgrade B9a — Truncated Pólya–Vinogradov + Stepanov–Weil & Mersenne `(396, 125)` Single-Key `isValidP521X` Floors (7 Theorems):**
   - Sharp truncated Pólya–Vinogradov `L¹` bound (`sum_norm_indicatorFourierSum_fin_truncated_le`) and shifted-interval quadratic-character sum bound (`abs_sum_fin_shift_quadraticChar_eval_truncated_le`) via the frequency cutoff $\min(H, \sin(\pi m / p)^{-1})$ at $K = 2^{123}$, cutting the incomplete character-sum constant by $> 2\times$ (`(2/π) ln(2^397)` instead of `ln(2^521)`).
   - Exploiting the Mersenne prime identity $p_{521} = 2^{521} - 1$ on both the strict sub-box `(396, 124)` ($< 2^{520} < p_{521}$) and the full 521-bit Mersenne split `(396, 125)` (missing only the single corner $(2^{396}-1, 2^{125}-1)$ where $x = p_{521}$, leaving $|V| = 2^{521} - 1 = p_{521}$ and agreement strictly on `∀ x < p521_p`):
     - `(396, 124)` (`p521_unconditional_singleKey_exp_floors_396_124`): **`3.94 × 10^{18} < signRank`** (**`2 ^ 61 < signRank`**) and **`62 ≤ P.depth`** (`UPP`).
     - `(396, 125)` (`p521_unconditional_singleKey_exp_floors_396_125`, `p521_isValidP521X_unbounded_majOfLTF_gt_2pow56`): **`4.95 × 10^{18} < signRank`** (**`2 ^ 62 < signRank`**), **`63 ≤ P.depth`** (`UPP`), **`86,600,000,000,000,000 < ∑ |wTop_j|`** (**`> 2 ^ 56 > 2 ^ 55`**) for `THR_W ∘ RealLTF`, and **`86,600,000,000,000,000 < s`** (**`> 2 ^ 56`**) for `Depth2MajCircuit 521 s`, `TH_t^s ∘ RealLTF`, and `MAJ_s ∘ RealLTF`.
     - Completely unrestricted depth-2 `THR_s ∘ THR` (`murogaWeightBound_32_le_86600T`, `p521_isValidP521X_unconditional_unrestricted_thrOfThr_ge_33`): **`33 ≤ s`** Layer-1 gates for `Depth2ThrCircuit 521 s` and **`34 ≤ C.size`** total gates for `TC0Circuit 521 2` on `∀ x < p521_p` (exact sharp Muroga limit since `murogaWeightBound 32 = 84,658,413,408,151,360 < 86.6 × 10^{15} < murogaWeightBound 33 = 416,548,593,784,318,743`).
3. **Upgrade B9b — Unconditional Literal `NIST P-521` `x`-Only Rational-Bank & Shared-Polynomial-Wire Möbius Routers + Master Capstone (10 Theorems):**
   - Universal `B`-bucket floors (`p521_xonly_non_antisym_rat_bank_floor`, `p521_xonly_non_antisym_poly_bank_floor`, `p521_xonly_shared_poly_wire_mobius_floor`, `p521_xonly_shared_poly_wire_affine_floor`): `p521_n - 1 ≤ 6 * B * D` (non-`n`-antisymmetric used rational branches), `p521_n - 1 ≤ 3 * B * D` (polynomial branches), `p521_n - 1 ≤ 6 * B * C.wire.totalDegree` (shared polynomial wire with `deg A ≥ 1`, **zero trace-exclusion**), and `p521_n - 1 ≤ 2 * B * deg A` / `≤ 3 * B * C.wire.totalDegree` (affine combiners).
   - Concrete `B = 2^320` floors (`p521_n_sub_one_gt_router_cutoffs`, `p521_xonly_mobius_floor_2pow320`, `p521_xonly_poly_floor_2pow320`, `p521_shared_poly_wire_floors_2pow320`): Möbius/rational **`2 ^ 198 < D`** (`∀ depth, D ≤ 2 ^ depth → 199 ≤ depth`), affine/polynomial **`2 ^ 199 < D`** (`∀ depth, D ≤ 2 ^ depth → 200 ≤ depth`), and shared polynomial wire **`2 ^ 198 < C.wire.totalDegree`** (Möbius, `C.wire.totalDegree ≤ 2 ^ depth → 199 ≤ depth`) / **`2 ^ 199 < C.wire.totalDegree`** (affine, `C.wire.totalDegree ≤ 2 ^ depth → 200 ≤ depth`).
   - Concrete `B = 2^256` floors (`p521_xonly_router_floors_2pow256`): Möbius/rational **`2 ^ 262 < D`** (`∀ depth, D ≤ 2 ^ depth → 263 ≤ depth`), shared-wire Möbius **`2 ^ 262 < C.wire.totalDegree`** (`C.wire.totalDegree ≤ 2 ^ depth → 263 ≤ depth`), shared-wire affine **`2 ^ 263 < C.wire.totalDegree`** (`C.wire.totalDegree ≤ 2 ^ depth → 264 ≤ depth`).
   - Unified master capstone (`track26_p521_unconditional_sweep_master`): bundles the core A2, B9a, and `B = 2^320` B9b floors (explicitly requiring used-branch non-`n`-antisymmetry `tracePoly ... ≠ 0` on rational banks, nonconstant even part `deg A ≥ 1` on shared polynomial wires, and `D ≤ 2 ^ depth` / `C.wire.totalDegree ≤ 2 ^ depth` for all depth conclusions).

---

## Certified Zero-Hypothesis Summary Table (Literal `NIST P-521`)

| Upgrade | Target & Domain | Computational Model | Certified Unconditional Lower Bound | `Solution.lean` Theorem(s) |
| :--- | :--- | :--- | :--- | :--- |
| **Core** | Cubic $x^3 - 3x + b_{521}$ on $\mathbb{F}_{p_{521}}$ | No 2-torsion | $\forall x \in \mathbb{F}_{p_{521}},\; x^3 - 3x + b_{521} \neq 0$ | `p521_cubic_ne_zero` |
| **A2 (Pop. 1)** | `swLsbAtGen` on `swValidSet 262 259` ($\ge 50\%$ of generators) | `Depth2MajCircuit 521 s` (`MAJ ∘ RealLTF`) | `280,000,000,000,000 < s ∧ 2^48 < s` (zero Weil) | `p521_generator_avg_maj_thr_and_signRank_unconditional` |
| **A2 (Pop. 1)** | `swLsbAtGen` on `swValidSet 262 259` ($\ge 50\%$ of generators) | `Depth2ThrCircuit 521 s` / `TC0Circuit 521 2` | `29 ≤ s` / `30 ≤ C.size` | `p521_generator_avg_maj_thr_and_signRank_unconditional`, `p521_generator_avg_tc0_depth2_ge_30_unconditional` |
| **A2 (Pop. 2)** | `swLsbAtGen` on `swValidSet 343 177` (separate $\ge 50\%$ bound) | Total Boolean extension `signRank` | `2^34 ≤ signRank (boolSignMatrix F)` ($> 1.71 \times 10^{10}$) | `p521_generator_avg_maj_thr_and_signRank_unconditional` |
| **B9a** | Single-key `isValidP521XBool`, `(396, 124)` ($< 2^{520} < p$) | `signRank` / `UPPProtocol.depth` | `3.94 × 10^{18} < signRank` (`> 2^61`), `62 ≤ P.depth` | `p521_unconditional_singleKey_exp_floors_396_124` |
| **B9a** | Single-key `isValidP521XBool`, `(396, 125)` / `x < p521_p` | `signRank` / `UPPProtocol.depth` | `4.95 × 10^{18} < signRank` (`> 2^62`), `63 ≤ P.depth` | `p521_unconditional_singleKey_exp_floors_396_125` |
| **B9a** | Single-key `isValidP521XBool` (`∀ x < p521_p`) | `THR_W ∘ RealLTF`, `Depth2MajCircuit`, `TH_t^s`, `MAJ_s` | `> 8.66 × 10^{16}` (`> 2^56 > 2^55`) | `p521_unconditional_singleKey_exp_floors_396_125`, `p521_isValidP521X_unbounded_majOfLTF_gt_2pow56` |
| **B9a** | Single-key `isValidP521XBool` (`∀ x < p521_p`) | Unrestricted `Depth2ThrCircuit 521 s` / `TC0Circuit 521 2` | `33 ≤ s` / `34 ≤ C.size` (sharp Muroga limit) | `murogaWeightBound_32_le_86600T`, `p521_isValidP521X_unconditional_unrestricted_thrOfThr_ge_33` |
| **B9b** | Exact algebraic ECDLP on literal `p521_G` (`B = 2^320`) | Non-antisym `RoutedRatBank` / `SharedPolyWireCircuit` (`deg A ≥ 1`) | Möbius `2^198 < D` (`D ≤ 2^depth → 199 ≤ depth`); Affine `2^199 < D` (`D ≤ 2^depth → 200 ≤ depth`) | `p521_xonly_mobius_floor_2pow320`, `p521_xonly_poly_floor_2pow320`, `p521_shared_poly_wire_floors_2pow320` |
| **B9b** | Exact algebraic ECDLP on literal `p521_G` (`B = 2^256`) | Non-antisym `RoutedRatBank` / `SharedPolyWireCircuit` (`deg A ≥ 1`) | Möbius `2^262 < D` (`D ≤ 2^depth → 263 ≤ depth`); Affine `2^263 < D` (`D ≤ 2^depth → 264 ≤ depth`) | `p521_xonly_router_floors_2pow256` |

---

## Honest Scope Qualifications & Exact Per-File `set_option` Disclosure

1. **Two Separate Generator Populations in Upgrade A2:** `p521_generator_avg_maj_thr_and_signRank_unconditional` proves **two separate** `≥ (p521_n - 1) / 2` ($\ge 50\%$) cardinality bounds over `(ZMod p521_n) \ {0}` — one for Population 1 (`Depth2MajCircuit` / `Depth2ThrCircuit` / `TC0Circuit` on `swValidSet 262 259`) and one for Population 2 (total-extension `signRank ≥ 2^34` on `swValidSet 343 177`). It does **not** bound the cardinality of their common intersection, and it does **not** isolate a single fixed generator such as literal `p521_G` alone.
2. **Three Distinct Computational Problems & Scaling Regimes:**
   - **Upgrade A2** bounds **generator-averaged discrete-log LSB** (`swLsbAtGen`).
   - **Upgrade B9a** bounds **single-key curve membership** (`isValidP521XBool`: quadratic residuosity of $x^3 - 3x + b_{521} \bmod p_{521}$ on `x < p521_p`), **not** discrete-log inversion.
   - **Upgrade B9b** bounds **exact `x`-only routed algebraic ECDLP solvers** on literal `p521_G`. Rational-bank floors (`p521_xonly_non_antisym_rat_bank_floor`, `p521_xonly_non_antisym_poly_bank_floor`, `p521_xonly_mobius_floor_2pow320`, `p521_xonly_poly_floor_2pow320`, the first conjunct of `p521_xonly_router_floors_2pow256`, and the rational-bank conjunct of `track26_p521_unconditional_sweep_master`) explicitly require **used-branch non-`n`-antisymmetry** (`tracePoly (-3) p521_b p521_n (bank.num j) (bank.den j) ≠ 0` on every used bucket); single-shared-polynomial-wire floors require nonconstant even part `1 ≤ (swReduceA (-3) p521_b C.wire).natDegree` (where trace non-vanishing is automatic). Every router depth conclusion explicitly requires the degree-to-depth premise `D ≤ 2 ^ depth` (or `C.wire.totalDegree ≤ 2 ^ depth`).
   - **Scaling Regimes:** Exponential scaling applies to `signRank`, `THR_W ∘ RealLTF`, and `MAJ_s ∘ RealLTF` / `Depth2MajCircuit`; completely unrestricted depth-2 `THR_s ∘ THR` (`Depth2ThrCircuit` and `TC0Circuit 521 2`) lies in the sublinear $\Omega(n / \log n)$ Hadamard–Muroga rounding regime (`33 ≤ s` / `34 ≤ C.size` single-key; `29 ≤ s` / `30 ≤ C.size` generator-averaged).
3. **Pure Finite-Sum Track 26 Proofs vs. Transitive `MeasureTheory` Import:** All new Track 26 analytical proofs (`P521Sweep/GenAvgFloors.lean`, `P521Sweep/SingleKeyPolyaWeil.lean`, `P521Sweep/RouterFloors.lean`) use strictly finite sums and elementary real inequalities (zero `MeasureTheory` lemmas invoked). Embedded `P521Sweep/WeilCharSumEngine.lean` and `P521Sweep/ForsterMurogaEngine.lean` import standard Mathlib complex-analysis / full `Mathlib` modules which transitively pull `Mathlib.MeasureTheory.*`.
4. **Complete Per-File `set_option` Inventory (All 16 `.lean` Files in the Package):**
   - `P521Sweep.lean` (`14` L): **no `set_option` directives** (umbrella re-export module).
   - `Audit.lean` (`222` L), `P521Sweep/ECPP.lean` (`998` L): `autoImplicit false`, `relaxedAutoImplicit false`.
   - All new Track 26 modules, `P521Order`, `RouterEngine`, and `Solution.lean` — `P521Sweep/Defs.lean` (`370` L), `P521Sweep/P521Order.lean` (`191` L), `P521Sweep/RouterEngine.lean` (`1,062` L), `P521Sweep/GenAvgFloors.lean` (`2,433` L), `P521Sweep/SingleKeyPolyaWeil.lean` (`1,122` L), `P521Sweep/RouterFloors.lean` (`338` L), `Solution.lean` (`320` L): `autoImplicit false`, `relaxedAutoImplicit false`, `exponentiation.threshold 1024` (**zero `maxRecDepth`**, **zero `maxHeartbeats`**, **zero `linter.*`**).
   - `P521Sweep/P521Base.lean` (`180` L), `Challenge.lean` (`810` L): `autoImplicit false`, `relaxedAutoImplicit false`, `maxRecDepth 16384`, `exponentiation.threshold 2048`.
   - `P521Sweep/WeilCharSumEngine.lean` (`5,100` L): `autoImplicit false`, `relaxedAutoImplicit false`, `maxRecDepth 65536`.
   - `P521Sweep/P521.lean` (`695` L), `P521Sweep/ForsterMurogaEngine.lean` (`5,466` L), `P521Sweep/WeierstrassWeilHelpers.lean` (`1,315` L): `autoImplicit false`, `relaxedAutoImplicit false`, `maxRecDepth 65536`, `exponentiation.threshold 2048`.
   - **Zero `maxHeartbeats` and zero `linter.*` overrides anywhere across all 16 `.lean` files.**

For full mathematical proofs, verified citations, and the 20-theorem concordance table, see [`PROOF.md`](./PROOF.md).

---

## Package Layout (All 16 `.lean` Files `< 5,500` Lines)

| File | Lines | Role |
|---|---:|---|
| [`Challenge.lean`](./Challenge.lean) | `810` | Standalone pure-Mathlib4 statement interface (0 `sorry` in all 89 `definition_names` & 13 model setup certificates; `sorry` stubs only on the 20 headline theorems; 0 witness leaks) |
| [`Solution.lean`](./Solution.lean) | `320` | Comparator solution root exporting complete proofs of all 20 headline theorems (0 `sorry`, default `maxRecDepth` / `maxHeartbeats`, exact kernel match to `Challenge.lean`) |
| [`Audit.lean`](./Audit.lean) | `222` | `#print axioms` + programmatic `Challenge` vs. `Solution` kernel equality, inductive-constructor, structure-projection, model-theorem, and foundation audit matching `comparator.json` 1-to-1 |
| [`P521Sweep.lean`](./P521Sweep.lean) | `14` | Library umbrella re-exporting all 12 pure-Mathlib4 submodules (0 `set_option`) |
| [`P521Sweep/P521Base.lean`](./P521Sweep/P521Base.lean) | `180` | Short Weierstrass curve base, exact `NIST P-521` parameters, Lucas–Lehmer `p521_p_prime`, base point `p521_G`, and `isValidP521XNat` |
| [`P521Sweep/Defs.lean`](./P521Sweep/Defs.lean) | `370` | Shared public mathematical interface (`Cube`, `signRank`, `UPPProtocol`, `RealLTF`, `Depth2ThrCircuit`, `Depth2MajCircuit`, `TC0DAG`/`TC0Circuit`, `murogaWeightBound`, `indicatorFourierSum`, `swValidSet`, `swLsbAtGen`, `RoutedRatBank`, `SharedPolyWireCircuit`; 0 `maxRecDepth`) |
| [`P521Sweep/ECPP.lean`](./P521Sweep/ECPP.lean) | `998` | Embedded pure-kernel Pocklington & Goldwasser–Kilian ECPP verifier (Ben Carman attribution) |
| [`P521Sweep/WeilCharSumEngine.lean`](./P521Sweep/WeilCharSumEngine.lean) | `5,100` | Embedded elementary Stepanov–Weil character-sum & Pólya–Vinogradov engine |
| [`P521Sweep/P521.lean`](./P521Sweep/P521.lean) | `695` | Embedded Jacobian `p521_n • p521_G = 0` & 27-step ECPP `p521_n_prime` (Ben Carman PR #2) |
| [`P521Sweep/P521Order.lean`](./P521Sweep/P521Order.lean) | `191` | Unconditional `p521_addOrderOf_G` and cofactor-1 Hasse cardinality `p521_fintype_card_eq_n` (0 `maxRecDepth`) |
| [`P521Sweep/ForsterMurogaEngine.lean`](./P521Sweep/ForsterMurogaEngine.lean) | `5,466` | Embedded Forster (2002) sign-rank, Paturi–Simon (1986) `UPP`, nuclear-norm staircase, & Hadamard–Muroga rounding engine |
| [`P521Sweep/WeierstrassWeilHelpers.lean`](./P521Sweep/WeierstrassWeilHelpers.lean) | `1,315` | Minimal shifted-cubic non-squareness, `chiMat` spectral norm, `oddParitySign` DFT `L¹`, & sharp dyadic `stairConst` helpers |
| [`P521Sweep/RouterEngine.lean`](./P521Sweep/RouterEngine.lean) | `1,062` | Pure-Mathlib4 short-Weierstrass bivariate reduction & `x`-only rational-bank / shared-wire Möbius router engine (0 `maxRecDepth`) |
| [`P521Sweep/GenAvgFloors.lean`](./P521Sweep/GenAvgFloors.lean) | `2,433` | Circuit wrappers, `p521_cubic_ne_zero`, & Upgrade A2 generator-averaged `lsb(k)` floors (0 `maxRecDepth`) |
| [`P521Sweep/SingleKeyPolyaWeil.lean`](./P521Sweep/SingleKeyPolyaWeil.lean) | `1,122` | Upgrade B9a truncated Pólya–Vinogradov + Stepanov–Weil & Mersenne `(396, 125)` single-key `isValidP521X` floors (0 `maxRecDepth`) |
| [`P521Sweep/RouterFloors.lean`](./P521Sweep/RouterFloors.lean) | `338` | Upgrade B9b literal `NIST P-521` `x`-only router floors (`B = 2^320`, `B = 2^256`) & unified master capstone (0 `maxRecDepth`) |
| [`verify_track26.py`](./verify_track26.py) | `304` | Standalone Python arithmetic, parameter, and package hygiene verifier (`python3 -W error -B`) |
| [`comparator.json`](./comparator.json) & [`formalization.yaml`](./formalization.yaml) | — | Comparator config (`enable_nanoda: true`, 1-to-1 with `Audit.lean`) and Palomar v0.4 metadata |

---

## Reproducible Verification

```bash
# 1. Build standalone Challenge interface (ONLY the 20 expected sorry warnings on headline theorems; 0 in definitions)
lake build Challenge

# 2. Build library, Solution, and Audit with warnings-as-errors (ZERO warnings)
lake build --wfail P521Sweep Solution Audit

# 3. Run full kernel equality, inductive-constructor, and axiom audit (ZERO warnings; prints Audit OK)
lake env lean -DwarningAsError=true Audit.lean

# 4. Run independent arithmetic, parameter, and package hygiene verifier (ZERO warnings)
python3 -W error -B verify_track26.py
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](./LICENSE)).
