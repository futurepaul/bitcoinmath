# `bitcoin-riesz-weil-mc-bip340`: Zero-Hypothesis Riesz–Weil Arbitrary-Depth `MC`, `MAJ ∘ XOR`, Taproot Symmetric ECDLP, Even-`y` BIP-340 `lift_x(x) ↦ lsb(k)`, Scalar-Mul Bits, Arbitrary Bit-Partition `signRank`/`UPP`, & Direct Multi-Output `k ↦ x_{0..d-1}(kG)` on Literal Bitcoin `secp256k1` & `NIST P-521`

> **Lean Toolchain:** `leanprover/lean4:v4.36.0` · **Mathlib4:** `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
> **Verification Standard:** Self-contained, 100% pure-Mathlib4 Lean 4 (`module`) package (`Challenge.lean`, `Solution.lean`, `Audit.lean`, `comparator.json`, `formalization.yaml`, plus independent verifier `verify_track33.py`). Every `.lean` file (all 22 files) is strictly under `6,000` lines, and every new Track 33 module (`RieszWeilMC.lean`, `RieszWeilMC/{Defs,RieszLyapunovEngine,CollapseAndMinorants,SingleOutputFloors,SignRankAndMultiOutput}.lean`, `Solution.lean`, `Audit.lean`) is strictly under `3,300` lines with **default `maxRecDepth`**, **default `maxHeartbeats`**, **zero `linter.*` overrides**, and **zero** forbidden tokens.
> **Scoped Axiom & `sorry` Guarantee:** Across `Solution.lean`, `RieszWeilMC.lean`, and all 18 modules in `RieszWeilMC/`: **zero** `sorry`, **zero** `admit`, **zero** custom `axiom`, **zero** `native_decide`, **zero** `unsafe`, **zero** `implemented_by`, **zero** `extern`, **zero** `maxHeartbeats`, and **zero** `RhoFloor` or `VCVio` imports or references. `Challenge.lean` carries ONLY the 62 intentional headline theorem `sorry` stubs audited against `Solution.lean` by `Audit.lean`, with **zero** `sorry` in all 100 `definition_names` and all 25 curve/primality model setup theorems/instances (`secp256k1_p_prime`, `p521_p_prime`, base-point nonsingularity, etc.) and **zero** internal proof-witness leaks (`lyapunovW`, `secpC`, `p521C`, `secpL1Bound`, `p521L1Bound` are excluded from `Challenge.lean`). All 62 headline theorems in `Solution.lean` depend strictly on `[propext, Classical.choice, Quot.sound]`.
> **Attribution:** Authored by Paul Miller with AI assistance and mechanically verified in the Lean 4.36.0 kernel (`Audit.lean`). Builds on Fouvry & Mauduit (1996, *Math. Ann.* 305, pp. 571–599; *Acta Arith.* 77, pp. 339–351), Schnorr (1988), Boyar, Peralta & Pochuev (2000), Boyar & Find (2015, p. 4, affine-subspace collapse immediately preceding Proposition 1.4), Forster (2002), Paturi & Simon (1986), Bombieri (1973, *Sém. Bourbaki* 430), and Stepanov (1972, *Izv. Akad. Nauk SSSR*), and embeds Ben Carman's Lean 4 Goldwasser–Kilian ECPP & `NIST P-521` group-order primality certificate (`RieszWeilMC/ECPP.lean`, `RieszWeilMC/P521.lean`) alongside the pure-Mathlib4 full `E1` Lang–Weil engine (`RieszWeilMC/WeilCharSumEngine.lean`, `RieszWeilMC/LangWeilStage{1A,1B,2A,2B}.lean`) and the unrestricted non-quadratic multi-output bias-sharing engine (`RieszWeilMC/BiasSharing{Expansion,Theorem}.lean`). Prior to external peer review, new results are stated as *proved and verified here* rather than claimed as peer-reviewed priority results.

---

## Abstract

This standalone pure-Mathlib4 package exports **62 unconditional, zero-hypothesis headline theorems** in [`Solution.lean`](./Solution.lean) against [`Challenge.lean`](./Challenge.lean) bridging elliptic-curve Weil / full `E1` Lang–Weil character-sum bounds directly onto **unrestricted arbitrary-depth Boolean circuit complexity** (`MCCircuit`, full 16-gate `B2Circuit`, `MAJ ∘ XOR`, and arbitrary bit-partition `signRank` / `UPP`) on **literal Bitcoin `secp256k1`** ($y^2 = x^3 + 7$ over $\mathbb{F}_p$, $p = 2^{256} - 2^{32} - 977$) and **`NIST P-521`** ($y^2 = x^3 - 3x + b_{521}$ over $\mathbb{F}_{2^{521} - 1}$), with **zero unproved primality, group-order, cofactor, Weil, or `G4` hypotheses**:

1. **Finite-Sum Discrete Trapezoidal Reproducing Kernel & 1-Term Rational Lyapunov Riesz–Weil Engine (16 Theorems):**
   - Pure finite-sum proofs across all Track 33 modules (zero `MeasureTheory` lemmas invoked; note that embedded `RieszWeilMC/WeilCharSumEngine.lean` and downstream modules import standard Mathlib complex-analysis modules which transitively pull `Mathlib.MeasureTheory.*`).
   - Exact zero-aliasing discrete reproduction for general degree-$< N$ trigonometric polynomials and arbitrary-subset Riesz products (`trapezoidal_exact_reproduction_general`, `trapezoidal_exact_reproduction_subset`, `trigPoly_modulus_L1_le_grid_L1`), with prime-modulus constants $K_{\mathrm{half}} \le \frac{500001}{300000}$ and $K_{\mathrm{full}} \le \frac{3000005}{1000000}$.
   - Internal 1-term rational Lyapunov certificate $w(\theta) = 1 + \frac{2}{7}|\sin(\pi\theta)|$ with transfer upper bound $\lambda = \frac{53}{40} = 1.325$ (active quadratic discriminant $-3{,}136{,}000 < 0$) and gap-$g \ge 1$ bound $M_{\mathrm{gap}} = \frac{1683}{1400}$ proving the uniform arbitrary-subset shifted dyadic bound $\le \frac{9}{7}(\frac{53}{40})^{|S|}$ (`subset_riesz_shifted_dyadic_L1_le`), tight `q = 4` full-cube bound $\le \frac{164143}{140000}(\frac{53}{40})^m$ (`walsh_riesz_q4_dyadic_L1_le`), prime-modulus transfers (`modulus_walsh_riesz_L1_le_tight`, `modulus_subset_riesz_L1_le`), elementary even-grid discrete Dirichlet $L^1 \le \frac{2}{\pi}\ln(2H) + 2$ (`discrete_dirichlet_even_grid_L1_le`), and shifted-geometric modulus $L^1 \le \ln p + 3$ (`shifted_geometric_modulus_L1_le`).
2. **Linear-Subspace Collapse, Log-Free Minorants, & Universal Smooth Cubic Shift Non-Squareness (10 Theorems):**
   - Linear-subspace collapse for arbitrary-depth `MCCircuit m 1` (`mc_affine_subspace_collapse`; cf. Schnorr 1988, Boyar–Peralta–Pochuev 2000, Boyar–Find 2015 p. 4 immediately preceding Prop. 1.4), uniform Walsh-flatness `MC` and `MAJ ∘ XOR` floors (`mc_lower_of_walsh_flat`, `maj_poly1_lower_of_walsh_flat`), and promise-domain weighted minorant `MC` criterion (`mc_lower_of_weighted_minorant`).
   - Paired-sine $\sin^2$ minorant (`sineMask_eq_stdAddChar`, `sineMask_mul_lsb_eq_sin`, `sin_sq_le_sin_and_eCircle`): for the even-$y$ BIP-340 `lift_x(x) ↦ lsb(k)` promise, the 4-character agreement weight and 9-character squared minorant (1 DC term + 8 non-DC modes split into **6 with $\eta \neq 0$** bounded by $4\sqrt{p}$ and **2 with $\eta = 0, \alpha \neq 0$** bounded by $3\sqrt{p}$ at $\xi \neq 0$ and $|-1| = 1$ at $\xi = 0$) eliminate BOTH $\ln p$ and $\ln n$ and require **zero `G4` assumption**.
   - Log-free Taproot symmetric $\cos^2$ minorant (`taproot_cos_sq_minorant`), single-log shifted-sine bit-$j$ minorant (`bit_j_shifted_sin_minorant`), and universal smooth short Weierstrass cubic shift-product non-squareness for all primes $p \ge 5$ and $c_1 \neq c_2$ (`smooth_cubic_shift_prod_not_isSquare`).
3. **Zero-Hypothesis `NIST P-521` Full `E1` Sharp Weil, Universal Cofactor-1 Engines, & All 22 Concrete Lower Bounds + 20-Conjunct Master Capstone (36 Theorems):**

### Certified Zero-Hypothesis Flagships on Literal Bitcoin `secp256k1` (`255`-bit) & `NIST P-521` (`520`-bit)

| Target Function (Literal Curve, `255`-bit / `520`-bit Half-Cube Input Domain) | Model | Bitcoin `secp256k1` | `NIST P-521` | `Solution.lean` Theorem(s) |
| :--- | :--- | :---: | :---: | :--- |
| Curve membership `isValidX` (`[0, 2²⁵⁵) / [0, 2⁵²⁰) ⊂ [0, p)`) | Arbitrary-depth `MCCircuit` | **`MC ≥ 21`** | **`MC ≥ 46`** | `secp256k1_isValidX_mc_ge_21`, `p521_isValidX_mc_ge_46` |
| Curve membership `isValidX` (`±1` sign on `[0, 2²⁵⁵) / [0, 2⁵²⁰)`) | `MAJ ∘ XOR` (`ComputedByMajOfPolyDeg 1`) | **`> 1,984,197` (`> 2^{20.92}`)** | **`> 6.26 × 10^{13}` (`> 2^{45.83}`)** | `secp256k1_isValidX_maj_xor_gt`, `p521_isValidX_maj_xor_gt` |
| Taproot symmetric ECDLP (`1_{n/4 < k < 3n/4}` from `x(kG) < 2²⁵⁵/2⁵²⁰`) | Arbitrary-depth `MCCircuit` | **`MC ≥ 19`** | **`MC ≥ 44`** | `secp256k1_taproot_sym_ecdlp_mc_ge_19`, `p521_taproot_sym_ecdlp_mc_ge_44` |
| BIP-340 / even-`y` `lift_x(x) ↦ lsb(k)` (`x < 2²⁵⁵/2⁵²⁰`, **zero `G4`**) | Arbitrary-depth `MCCircuit` | **`MC ≥ 18`** | **`MC ≥ 43`** | `secp256k1_bip340_lift_x_mc_ge_18`, `p521_bip340_lift_x_mc_ge_43` |
| Scalar mult LSB `k ↦ x_0(kG)` (`1 ≤ k < 2²⁵⁵ / 2⁵²⁰`) | Arbitrary-depth `MCCircuit` | **`MC ≥ 20`** | **`MC ≥ 45`** | `secp256k1_smul_x_lsb_mc_ge_20`, `p521_smul_x_lsb_mc_ge_45` |
| Scalar mult MSB `k ↦ x_m(kG)` (`m = 255 / 520`, `1 ≤ k < 2²⁵⁵ / 2⁵²⁰`) | Arbitrary-depth `MCCircuit` | **`MC ≥ 20`** | **`MC ≥ 45`** | `secp256k1_smul_x_msb_mc_ge_20`, `p521_smul_x_msb_mc_ge_45` |
| Scalar mult **EVERY** bit `k ↦ x_j(kG)` (`∀ j < 256 / 521`, `1 ≤ k < 2²⁵⁵/2⁵²⁰`) | Arbitrary-depth `MCCircuit` | **`MC ≥ 12`** | **`MC ≥ 36`** | `secp256k1_smul_x_any_bit_mc_ge_12`, `p521_smul_x_any_bit_mc_ge_36` |
| Arbitrary `(242, 13)` / `(491, 29)` bit-partition `isValidX` (no contiguity) | `signRank` (Forster) | **`signRank ≥ 54`** | **`signRank ≥ 11,760`** | `secp256k1_isValidX_arbitrary_partition_signRank_ge_54`, `p521_isValidX_arbitrary_partition_signRank_ge_11760` |
| Arbitrary `(242, 13)` / `(491, 29)` bit-partition `isValidX` (no contiguity) | `UPPProtocol.depth` (Paturi–Simon) | **`depth ≥ 6`** | **`depth ≥ 14`** | `secp256k1_isValidX_arbitrary_partition_upp_ge_6`, `p521_isValidX_arbitrary_partition_upp_ge_14` |
| Truncated multi-output `k ↦ x_{0..d-1}(kG)` (`d = 22` / `81`, total domain) | `MCCircuit` & full 16-gate `B2Circuit` | **`MC, C_{B₂}^{nl} ≥ 25`** | **`MC, C_{B₂}^{nl} ≥ 84`** | `secp256k1_smul_low22_{mc,b2_nl}_ge_25`, `p521_smul_low81_{mc,b2_nl}_ge_84` |

> **Exact `track33_unconditional_bitcoin_p521_master_capstone` Contents (20 Top-Level Conjuncts Bundling All 22 Concrete Floors):** Bundles `isValidX` `MC` (`≥ 21 / 46`) and `MAJ ∘ XOR` (`> 1984197, > 2^{20.92}` and `> 2^{45}, > 2^{45.83}`), Taproot symmetric ECDLP (`≥ 19 / 44`), even-`y` BIP-340 `lift_x` (`≥ 18 / 43`), **BOTH** standalone scalar-mult LSB (`≥ 20 / 45`) **AND** standalone scalar-mult MSB (`≥ 20 / 45`) together with EVERY bit `j` (`≥ 12 / 36`), arbitrary `(242, 13)` / `(491, 29)` bit-partition `signRank` & `UPP` (`54 / 6` and `11760 / 14`, paired per curve), and direct multi-output `MCCircuit` & `B2Circuit` floors (`≥ 25` at `d = 22` and `≥ 84` at `d = 81`).

---

## Honest Scope Qualifications & Exact Per-File `set_option` Disclosure

1. **Input-Domain Width (`255`-bit / `520`-bit Half-Cube vs. Full `256`/`521`-bit Strict `x < p`):** All concrete `secp256k1` theorems operate on **255-bit inputs** ($[0, 2^{255}) \subset [0, p)$ and $[0, 2^{255}) \subset [0, n)$) and all `NIST P-521` theorems operate on **520-bit inputs** ($[0, 2^{520}) \subset [0, p)$ and $[0, 2^{520}) \subset [0, n)$) — NOT full 256/521-bit strict `x < p` (which is handled in the companion package `bitcoin-block-squaring-deg2-deg3`). Single-bit scalar-multiplication floors exclude $k = 0$; multi-output `secp256k1SmulLow22` / `p521SmulLow81` are total with `affPointX (0 • G) = 0`. BIP-340 (`https://bips.dev/340/`) specifies `secp256k1` on full 256-bit `x` including off-curve failure semantics, whereas `secp256k1_bip340_lift_x_mc_ge_18` formalizes the even-`y` promise of successful lifts on $0 \le x < 2^{255}$ (and `p521_bip340_lift_x_mc_ge_43` formalizes the analogous even-`y` convention on `NIST P-521` for $0 \le x < 2^{520}$).
2. **Exact Formal Circuit & Communication Conventions (`RieszWeilMC/Defs.lean`):**
   - `MCCircuit n m`: unrestricted arbitrary-depth straight-line `(∧, ⊕, 1)` circuit counting AND gates (`mcSize`).
   - `B2Circuit n m`: unrestricted arbitrary-depth straight-line circuit over the full 16-gate binary basis $B_2$, counting essential nonlinear (`AND`-type) gates (`nonlinearGateCount`).
   - `ComputedByMajOfPolyDeg 1 s target` (`MAJ ∘ XOR`): requires a strictly positive signed margin $0 < \mathrm{target}(x)\cdot\sum_{i < s} (-1)^{p_i(x)}$ at every $x$ with $\mathrm{target}(x) \neq 0$ (exact $0$ ties excluded; any constant bias term is counted in fan-in $s$).
   - `signRank` & `UPPProtocol.depth`: `upp_ge_log_signRank` bounds `signRank ≤ leafCount ≤ 2^depth` via signed leaf contributions $2r - 1 \in [-1, 1]$, certifying `6 ≤ P.depth` from `54 ≤ signRank` and `14 ≤ P.depth` from `11760 ≤ signRank` (without the $+1$ bit-counting offset `⌈log₂ SR⌉ + 1`).
3. **Pure Finite-Sum Track 33 Proofs vs. Transitive `MeasureTheory` Import:** All Track 33 analytical proofs (`RieszLyapunovEngine.lean`, `CollapseAndMinorants.lean`, `SingleOutputFloors.lean`, `SignRankAndMultiOutput.lean`) use strictly finite sums and invoke **zero** `MeasureTheory` lemmas. Embedded `RieszWeilMC/WeilCharSumEngine.lean` (and modules importing `Mathlib`) import standard Mathlib complex-analysis modules (`Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar`, `Mathlib.Analysis.Complex.Polynomial.Basic`, etc.) which transitively pull `Mathlib.MeasureTheory.*`.
4. **Parseval & Natural-Proofs Boundary:** Single-output `MC` lower bounds from uniform Walsh flatness are mathematically capped at $\le m / 2$ by Parseval, and Walsh flatness is a Razborov–Rudich natural property; accordingly, these bounds give exponential lower bounds for depth-2 `MAJ ∘ XOR` and linear $\Omega(m)$ lower bounds for arbitrary-depth `MC`, rather than superlinear arbitrary-depth circuit bounds.
5. **Complete Per-File `set_option` Inventory (All 22 `.lean` Files in the Package):**
   - `RieszWeilMC.lean` (`20` L): **no `set_option` directives** (umbrella re-export module).
   - `Audit.lean` (`329` L), `RieszWeilMC/ECPP.lean` (`810` L), `RieszWeilMC/LangWeilModel.lean` (`237` L): `autoImplicit false`, `relaxedAutoImplicit false`.
   - All new Track 33 modules & `Solution.lean` — `RieszWeilMC/Defs.lean` (`398` L), `RieszWeilMC/RieszLyapunovEngine.lean` (`2,042` L), `RieszWeilMC/CollapseAndMinorants.lean` (`988` L), `RieszWeilMC/SingleOutputFloors.lean` (`3,211` L), `RieszWeilMC/SignRankAndMultiOutput.lean` (`1,649` L), `Solution.lean` (`756` L): `autoImplicit false`, `relaxedAutoImplicit false`, `exponentiation.threshold 1024` (**zero `maxRecDepth`**, **zero `maxHeartbeats`**, **zero `linter.*`**).
   - `RieszWeilMC/CurvePrimes.lean` (`445` L) & `Challenge.lean` (`1,552` L): `autoImplicit false`, `relaxedAutoImplicit false`, `maxRecDepth 16384`, `exponentiation.threshold 2048`.
   - `RieszWeilMC/Secp256k1.lean` (`421` L): `autoImplicit false`, `relaxedAutoImplicit false`, `maxRecDepth 16384`.
   - `RieszWeilMC/WeilCharSumEngine.lean` (`5,102` L): `autoImplicit false`, `relaxedAutoImplicit false`, `maxRecDepth 65536`.
   - `RieszWeilMC/P521.lean` (`695` L), `RieszWeilMC/ForsterSignRank.lean` (`1,914` L): `autoImplicit false`, `relaxedAutoImplicit false`, `maxRecDepth 65536`, `exponentiation.threshold 2048`.
   - `RieszWeilMC/BiasSharingExpansion.lean` (`4,104` L), `RieszWeilMC/BiasSharingTheorem.lean` (`2,297` L): `autoImplicit false`, `relaxedAutoImplicit false`, `exponentiation.threshold 2048`, `maxRecDepth 65536`.
   - `RieszWeilMC/LangWeilStage1A.lean` (`4,293` L), `RieszWeilMC/LangWeilStage1B.lean` (`4,246` L), `RieszWeilMC/LangWeilStage2A.lean` (`4,136` L), `RieszWeilMC/LangWeilStage2B.lean` (`3,509` L): `autoImplicit false`, `relaxedAutoImplicit false`, `exponentiation.threshold 1024`, `maxRecDepth 65536`, `linter.concreteInstances false`.
   - **Zero `maxHeartbeats` overrides anywhere in all 22 `.lean` files.**

For full mathematical proofs, verified citations, and the 62-theorem concordance table, see [`PROOF.md`](./PROOF.md).

---

## Package Layout (All 22 `.lean` Files `< 6,000` Lines; All New Track 33 Modules `< 3,300` Lines)

| File | Lines | Role |
|---|---:|---|
| [`Challenge.lean`](./Challenge.lean) | `1,552` | Standalone pure-Mathlib4 statement interface (0 `sorry` in all 100 `definition_names` & 25 model setup certificates; `sorry` stubs only on the 62 headline theorems; 0 witness leaks) |
| [`Solution.lean`](./Solution.lean) | `756` | Comparator solution root exporting complete proofs of all 62 headline theorems (0 `sorry`, default `maxRecDepth` / `maxHeartbeats`, exact kernel match to `Challenge.lean`) |
| [`Audit.lean`](./Audit.lean) | `329` | `#print axioms` + programmatic `Challenge` vs. `Solution` kernel equality, inductive-constructor, structure-projection, model-theorem, and foundation audit matching `comparator.json` 1-to-1 |
| [`RieszWeilMC.lean`](./RieszWeilMC.lean) | `20` | Library umbrella re-exporting all 18 pure-Mathlib4 submodules (0 `set_option`) |
| [`RieszWeilMC/Defs.lean`](./RieszWeilMC/Defs.lean) | `398` | Shared public mathematical interface (`MCCircuit`, `B2Circuit`, `signRank`, `UPPProtocol`, Walsh–Riesz sums, kernels, `MAJ ∘ Poly_d`, literal curve targets; 0 `maxRecDepth`) |
| [`RieszWeilMC/RieszLyapunovEngine.lean`](./RieszWeilMC/RieszLyapunovEngine.lean) | `2,042` | Finite-sum trapezoidal reproducing kernel, 1-term rational Lyapunov (`λ = 53/40`, `M_gap = 1683/1400`), uniform subset & `q = 4` full-cube bounds, discrete Dirichlet `L¹` (0 `maxRecDepth`) |
| [`RieszWeilMC/CollapseAndMinorants.lean`](./RieszWeilMC/CollapseAndMinorants.lean) | `988` | Linear-subspace collapse, `MAJ ∘ XOR` floor, paired-sine `sin²`, Taproot `cos²`, bit-`j` shifted-sine minorants, & universal smooth cubic shift non-squareness (0 `maxRecDepth`) |
| [`RieszWeilMC/SingleOutputFloors.lean`](./RieszWeilMC/SingleOutputFloors.lean) | `3,211` | Zero-hypothesis `NIST P-521` full `E1` sharp Weil, universal cofactor-1 engines, and all 14 concrete single-output zero-hypothesis flagships (0 `maxRecDepth`) |
| [`RieszWeilMC/SignRankAndMultiOutput.lean`](./RieszWeilMC/SignRankAndMultiOutput.lean) | `1,649` | Arbitrary bit-partition `signRank`/`UPP`, factorized low-`d` block `L¹` & direct multi-output `MC`/`B2Circuit` floors, and 20-conjunct master capstone (0 `maxRecDepth`) |
| [`RieszWeilMC/CurvePrimes.lean`](./RieszWeilMC/CurvePrimes.lean) | `445` | Embedded Pocklington `secp256k1_p_prime`, Mathlib Lucas–Lehmer `p521_p_prime`, & curve/base-point setup |
| [`RieszWeilMC/ECPP.lean`](./RieszWeilMC/ECPP.lean) | `810` | Embedded Goldwasser–Kilian ECPP verifier (Ben Carman attribution) |
| [`RieszWeilMC/Secp256k1.lean`](./RieszWeilMC/Secp256k1.lean) & [`RieszWeilMC/P521.lean`](./RieszWeilMC/P521.lean) | `421` / `695` | Embedded Pocklington `secp256k1_n_prime`, 27-step ECPP `p521_n_prime`, & Jacobian `n • G = 0` certificates |
| [`RieszWeilMC/LangWeilModel.lean`](./RieszWeilMC/LangWeilModel.lean) & [`WeilCharSumEngine.lean`](./RieszWeilMC/WeilCharSumEngine.lean) | `237` / `5,102` | Embedded Frobenius-trace model & unconditional Stepanov–Weil character-sum engine |
| [`RieszWeilMC/LangWeilStage{1A,1B,2A,2B}.lean`](./RieszWeilMC/LangWeilStage2B.lean) | `4,293` / `4,246` / `4,136` / `3,509` | Embedded full `E1` Lang–Weil engine split cleanly into 4 `< 4,300`-line shards |
| [`RieszWeilMC/ForsterSignRank.lean`](./RieszWeilMC/ForsterSignRank.lean) | `1,914` | Embedded Forster (2002) sign-rank & Paturi–Simon (1986) `UPP` communication engine |
| [`RieszWeilMC/BiasSharing{Expansion,Theorem}.lean`](./RieszWeilMC/BiasSharingTheorem.lean) | `4,104` / `2,297` | Embedded unrestricted non-quadratic multi-output `MCCircuit` / `B2Circuit` bias-sharing engine |
| [`verify_track33.py`](./verify_track33.py) | `596` | Standalone Python numerical, algebraic, 2D grid-split, and package hygiene verifier (`python3 -W error -B`) |
| [`comparator.json`](./comparator.json) & [`formalization.yaml`](./formalization.yaml) | — | Comparator config (`enable_nanoda: true`, 1-to-1 with `Audit.lean`) and Palomar v0.4 metadata |

---

## Reproducible Verification

```bash
# 1. Build standalone Challenge interface (ONLY the 62 expected sorry warnings on headline theorems; 0 in definitions)
lake build Challenge

# 2. Build library, Solution, and Audit with warnings-as-errors (ZERO warnings)
lake build --wfail RieszWeilMC Solution Audit

# 3. Run full kernel equality, inductive-constructor, and axiom audit (ZERO warnings)
lake env lean -DwarningAsError=true Audit.lean

# 4. Run independent numerical, algebraic, and package hygiene verifier (ZERO warnings)
python3 -W error -B verify_track33.py
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](./LICENSE)).
