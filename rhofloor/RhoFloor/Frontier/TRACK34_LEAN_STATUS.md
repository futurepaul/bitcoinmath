# Track 34 Lean 4 Status: Block-Squaring Degree-2, Degree-3, & Constant-Degree-`d` Non-Correlation on Literal Bitcoin `secp256k1` & `NIST P-521`, Helper ANDs (`h ≥ 7 / 15`), & `NIST P-521` Shift-Resultant Irreducibility

**Status:** COMPLETE & VERIFIED (`EXIT=0`, `0` warnings under `--wfail`, `157/157` public declarations audited strictly `⊆ [propext, Classical.choice, Quot.sound]`)
**Primary Lean module:** [`Track34.lean`](Track34.lean) (**4,970 lines**)
**Build command (guarded, 21s compile, 1.1 GB peak RAM):**
```sh
cd rhofloor && \
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 \
  taskset -c 3 env LEAN_NUM_THREADS=1 lake build --wfail RhoFloor.Frontier.Track34
```
**Independent Python verification (`EXIT=0`, 0 warnings):**
```sh
taskset -c 3 python3 -W error -B \
  rhofloor/sketches/frontier_tracks/track34_block_squaring_deg2_deg3/verify_track34.py
```

---

## 1. Zero-Shard Dependency Closure & Hygiene Audit

- **Direct imports of [`Track34.lean`](Track34.lean#L3-L6):**
  - `RhoFloor.WeilCharSumEngine` (unconditional Stepanov–Weil character sum engine)
  - `RhoFloor.Secp256k1` (`secp256k1` prime & curve parameters)
  - `RhoFloor.BitcoinPQShrincsVsP521Floor` (`p521_p = 2^521 - 1`, `p521_b`, `Fact p521_p.Prime`)
  - `RhoFloor.Frontier.Track25` (`MCCircuit`, `MCProgram`, `MCGate`, `MCAffine`, `mcAffine_eval_z2`)
- **Full transitive `RhoFloor.*` import closure (6 lightweight files, ZERO heavy Era-2 shards, ZERO `MeasureTheory`):**
  - `RhoFloor.BitcoinPQShrincsVsP521Floor`, `RhoFloor.Frontier.Track25`, `RhoFloor.Frontier.Track34`, `RhoFloor.Primality`, `RhoFloor.Secp256k1`, `RhoFloor.WeilCharSumEngine`.
- **Forbidden-token scan (`grep -inE 'sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|maxHeartbeats|maxRecDepth' RhoFloor/Frontier/Track34.lean`):** **0 matches** (code and comments).
- **Compiler warnings under `--wfail`:** **0 warnings**.
- **Peak memory / build time:** **1.1 GB peak RSS, 21s build** (`22.8s` total wall clock) on Core 3 (`LEAN_NUM_THREADS=1`).

---

## 2. Certified Flagship Bounds Summary

### 2.1 Literal Bitcoin `secp256k1` (`y² = x³ + 7` over `𝔽_p`, `p = 2²⁵⁶ - 2³² - 977`)

| Target & Input Domain | Lyapunov Engine | Deg-`d` Correlation Bound | `MAJ ∘ Poly_d` / `THR_W ∘ Poly_d` Floor | Helper ANDs (`mcCircuitHelperCount`, Unlimited Free Terminal ANDs) | Lean Theorem(s) |
| :--- | :---: | :---: | :---: | :---: | :--- |
| `isValidSecpXMod 255` (`[0, 2²⁵⁵) ⊂ [0, p)`) | 1-term (`53/40`) | `< 1/61` (`< 2⁻⁵.⁹³`) | **`≥ 62`** (`deg ≤ 2`) | **`h ≥ 6`** | [`secp256k1_255_thr_poly2_ge_62`](Track34.lean#L4776), [`secp256k1_255_helper_ands_ge_6`](Track34.lean#L4809) |
| `isValidSecpXMod 255` (`[0, 2²⁵⁵) ⊂ [0, p)`) | 2-term (`1323/1000`) | `< 1/68` (`< 2⁻⁶.¹⁰`) | **`≥ 69`** (`deg ≤ 2`) | **`h ≥ 7`** | [`secp256k1_255_thr_poly2_ge_69`](Track34.lean#L4783), [`secp256k1_255_maj_poly2_ge_69`](Track34.lean#L4790), [`secp256k1_255_helper_ands_ge_7`](Track34.lean#L4816) |
| `isValidSecpXStrict` (full 256-bit, strict `x < p`) | 2-term (`1323/1000`) | `< 1/78` (`< 2⁻⁶.³⁰`, incl. tail `≤ 2⁻²²²`) | **`≥ 79`** (`deg ≤ 2`) | **`h ≥ 7`** | [`secp256k1_256_strict_thr_poly2_ge_79`](Track34.lean#L4796), [`secp256k1_256_strict_maj_poly2_ge_79`](Track34.lean#L4803), [`secp256k1_256_strict_helper_ands_ge_7`](Track34.lean#L4824) |
| `isValidSecpXMod 255` (`deg ≤ 3`) | 2-term (`1323/1000`) | `< 1/4` (`< 2⁻².¹²`) | **`≥ 5`** (`deg ≤ 3`) | — | [`secp256k1_255_thr_poly3_ge_5`](Track34.lean#L4831) |
| `isValidSecpXStrict` (full 256-bit, `deg ≤ 3`) | 2-term (`1323/1000`) | `< 1/4` (`< 2⁻².¹⁹`) | **`≥ 5`** (`deg ≤ 3`) | — | [`secp256k1_256_strict_thr_poly3_ge_5`](Track34.lean#L4838) |

### 2.2 Literal `NIST P-521` (`y² = x³ - 3x + b₅₂₁` over `𝔽_{2⁵²¹-1}`)

| Target & Input Domain | Lyapunov Engine | Deg-`d` Correlation Bound | `MAJ ∘ Poly_d` / `THR_W ∘ Poly_d` Floor | Helper ANDs (`mcCircuitHelperCount`, Unlimited Free Terminal ANDs) | Lean Theorem(s) |
| :--- | :---: | :---: | :---: | :---: | :--- |
| `isValidP521XMod 520` (`[0, 2⁵²⁰) ⊂ [0, p)`) | 1-term (`53/40`) | `< 1/13642` (`< 2⁻¹³.⁷³`) | **`≥ 13,643`** (`deg ≤ 2`) | **`h ≥ 14`** | [`p521_520_thr_poly2_ge_13643`](Track34.lean#L4845), [`p521_520_helper_ands_ge_14`](Track34.lean#L4878) |
| `isValidP521XMod 520` (`[0, 2⁵²⁰) ⊂ [0, p)`) | 2-term (`1323/1000`) | `< 1/17329` (`< 2⁻¹⁴.⁰⁸`) | **`≥ 17,330`** (`deg ≤ 2`) | **`h ≥ 15`** | [`p521_520_thr_poly2_ge_17330`](Track34.lean#L4852), [`p521_520_maj_poly2_ge_17330`](Track34.lean#L4859), [`p521_520_helper_ands_ge_15`](Track34.lean#L4885) |
| `isValidP521XStrict` (full 521-bit, strict `x < p`) | 2-term (`1323/1000`) | `< 1/19928` (`< 2⁻¹⁴.²⁸`, incl. tail `≤ 2⁻⁵²⁰`) | **`≥ 19,929`** (`deg ≤ 2`) | **`h ≥ 15`** | [`p521_521_strict_thr_poly2_ge_19929`](Track34.lean#L4865), [`p521_521_strict_maj_poly2_ge_19929`](Track34.lean#L4872), [`p521_521_strict_helper_ands_ge_15`](Track34.lean#L4893) |
| `isValidP521XMod 520` (`deg ≤ 3`) | 1-term (`53/40`) | `< 1/40` (`< 2⁻⁵.³³`) | **`≥ 41`** (`deg ≤ 3`) | — | [`p521_520_thr_poly3_ge_41`](Track34.lean#L4900) |
| `isValidP521XMod 520` (`deg ≤ 3`) | 2-term (`1323/1000`) | `< 1/44` (`< 2⁻⁵.⁴⁸`) | **`≥ 45`** (`deg ≤ 3`) | — | [`p521_520_thr_poly3_ge_45`](Track34.lean#L4907) |
| `isValidP521XStrict` (full 521-bit, `deg ≤ 3`) | 2-term (`1323/1000`) | `< 1/47` (`< 2⁻⁵.⁵⁶`) | **`≥ 48`** (`deg ≤ 3`) | — | [`p521_521_strict_thr_poly3_ge_48`](Track34.lean#L4914) |

---

## 3. Section-by-Section Theorem Index

### Section 1: Finite-Sum Trapezoidal Reproducing Kernel & 1- and 2-Term Rational Lyapunov Engine ([`Track34.lean:L84-L1359`](Track34.lean#L84-L1359))
- [`fejerKernel`](Track34.lean#L108), [`trapKernel`](Track34.lean#L114), [`fejerKernel_eq_norm_sq`](Track34.lean#L460), [`trapKernel_fourier_coeff`](Track34.lean#L550) — discrete Fejér nonnegativity (zero division by `sin`) and shifted trapezoidal kernel.
- [`trapKernel_reproduces_trigPoly`](Track34.lean#L634), [`trapKernel_reproduces_walshRieszSum`](Track34.lean#L717) — exact zero-aliasing finite-grid reproduction.
- [`fejerKernel_prime_L1_eq_one`](Track34.lean#L744), [`trapKernel_prime_L1_subprime_le`](Track34.lean#L786) — exact zero-aliasing sub-prime `L¹` kernel constant `(A + B)/(A - B)` whenever `A ≤ p`.
- [`lyapunov1_transfer_step`](Track34.lean#L1090) (`w₁(θ) = 1 + (2/7) sin(πθ)`, `λ₁ = 53/40`) and [`lyapunov2_transfer_step`](Track34.lean#L1164) (`w₂(θ) = 1 + (7/20) sin(πθ) - (7/200) sin²(πθ)`, `λ₂ = 1323/1000`, proved via integer-scaled positive Bernstein certificates).
- [`walshRiesz_dyadic_L1_le_1term`](Track34.lean#L1222), [`walshRiesz_dyadic_L1_le_2term`](Track34.lean#L1239), [`prime_walshRiesz_L1_subprime_1term`](Track34.lean#L1261), [`prime_walshRiesz_L1_subprime_2term`](Track34.lean#L1312).

### Section 2: Universal Shifted-Cubic Non-Squareness & `NIST P-521` / `secp256k1` Global Shift-Smoothness ([`Track34.lean:L1363-L2255`](Track34.lean#L1363-L2255))
- [`weierstrass_shift_bezout_universal`](Track34.lean#L1368), [`weierstrass_disc_bezout_universal`](Track34.lean#L1378), [`weierstrass_cubic_shift_not_isSquare`](Track34.lean#L1426) — universal 2-shift non-squareness for every prime `p ≥ 5` and all `(a, b)`.
- [`p521_shift_resultant_no_roots`](Track34.lean#L1845), [`p521_cubic_ne_zero`](Track34.lean#L1868), [`p521_2shift_globally_smooth`](Track34.lean#L1887), [`p521_globallyShiftSmooth`](Track34.lean#L2137) — 521-squaring Frobenius certificates proving `c³ - 9c ± s₀` and `x³ - 3x + b₅₂₁` have no roots in `𝔽_{2⁵²¹-1}`.
- [`secp256k1_shift_resultant_no_roots`](Track34.lean#L2029), [`secp256k1_cubic_ne_zero`](Track34.lean#L2057), [`secp256k1_2shift_globally_smooth`](Track34.lean#L2085), [`secp256k1_globallyShiftSmooth`](Track34.lean#L2148) — self-contained cubic non-residuosity witnesses for `-1323` and `-7` mod `Secp256k1.p`.
- [`shifted_cubic_finset_prod_not_isSquare`](Track34.lean#L2164) — arbitrary-cardinality squarefree product `∏_{s ∈ S} H(X + s)` non-squareness over `𝔽_p[X]` via `AdjoinRoot` + formal derivative.

### Section 3: Block-Squaring Degree-2, Degree-3, & Arbitrary Constant-Degree-`d` Boolean Correlation ([`Track34.lean:L2259-L3267`](Track34.lean#L2259-L3267))
- [`HasBoolDegLe`](Track34.lean#L2263), [`hasBoolDegLe_one_iff`](Track34.lean#L2376), [`hasBoolDegLe_block_diff`](Track34.lean#L2512).
- [`affine_shifted_cubic_prod_corr_le`](Track34.lean#L2560) — unified `d = 1` shifted-cubic Weil + Riesz–Lyapunov correlation bound.
- [`block_squaring_step`](Track34.lean#L2767) — one-step dyadic Cauchy–Schwarz block-squaring reduction.
- [`deg2_block_squaring_corr_le`](Track34.lean#L2894) — universal `deg ≤ 2` block-squaring correlation theorem (`p ≥ 5`, all `a, b`).
- [`deg_d_block_squaring_corr_le`](Track34.lean#L3015) — general `d`-step iterated block-squaring correlation theorem for any globally shift-smooth cubic and any block-width list `rs` (zero shift collisions by dyadic-block disjointness in `[0, p)`).
- [`deg3_block_squaring_corr_le`](Track34.lean#L3202) — explicit two-level `deg ≤ 3` specialization.

### Section 4: Flagship Circuit Floors & Master Capstone ([`Track34.lean:L3271-L4968`](Track34.lean#L3271-L4968))
- [`ComputedByIntThresholdOfPolyDeg`](Track34.lean#L3319), [`ComputedByMajOfPolyDeg`](Track34.lean#L3327), [`intThreshold_polyDeg_ge_of_corr`](Track34.lean#L3345), [`intThreshold_polyDeg_nat_ge`](Track34.lean#L3414), [`majOfPolyDeg_nat_ge`](Track34.lean#L3496).
- [`mcWireReadByGate`](Track34.lean#L3511), [`mcProgramHelperCount`](Track34.lean#L3522), [`mcCircuitHelperCount`](Track34.lean#L3526), [`mcProgram_helper_collapse`](Track34.lean#L3717), [`mcCircuit_helper_collapse_deg2`](Track34.lean#L3962), [`helperGateCount_nat_ge_of_deg2_corr`](Track34.lean#L4001).
- [`isValidSecpXMod`](Track34.lean#L4251) / [`isValidSecpXStrict`](Track34.lean#L4256) / [`isValidP521XMod`](Track34.lean#L4262) / [`isValidP521XStrict`](Track34.lean#L4268) with exact iff characterizations ([`L4271-L4295`](Track34.lean#L4271-L4295)).
- [`track34_master_capstone`](Track34.lean#L4934) — unified zero-hypothesis capstone theorem bundling all `NIST P-521` and `secp256k1` algebraic smoothness, `MAJ/THR ∘ Poly₂`, `MAJ/THR ∘ Poly₃`, and helper-AND floors.

---

## 4. Honest Scope Matrix & Limitations

| Property / Question | Status | Exact Scope & Caveats |
| :--- | :---: | :--- |
| Correlation against **all** `deg ≤ d` `GF(2)` polynomials | **PROVED** | Holds unconditionally for **every** `q : (Fin m → Bool) → ZMod 2` with `HasBoolDegLe d q` (`d = 2, 3`, and general `d` via `deg_d_block_squaring_corr_le`). |
| Full-space Gowers `U^{d+1}` uniformity norm `‖f‖_{U^{d+1}}` | **NOT PROVED** | Block-squaring bounds the **restricted-subgroup** Gowers norm over low-bit dyadic shifts (`h_j ∈ {0,1}^{r_j} ≪ R_j`), which suffices to eliminate ALL `deg ≤ d` Boolean polynomials (since every pure-`v` degree-`d` monomial cancels under a single `u`-shift and cross terms drop in degree), but does **NOT** bound arbitrary full-space `h ∈ {0,1}^m` Gowers shifts. |
| `MAJ ∘ Poly₂` / `THR_W ∘ Poly₂` & `MAJ ∘ Poly₃` / `THR_W ∘ Poly₃` | **PROVED** | Concrete integer weight lower bounds on literal `secp256k1` (`m = 255` & strict `m = 256`) and `NIST P-521` (`m = 520` & strict `m = 521`). |
| Helper AND gates `h` with unlimited free terminal ANDs | **PROVED** | Proved on `Track25.MCCircuit m 1` (`mcCircuitHelperCount`): fixing at most `h` affine equations collapses all helper ANDs to affine, collapsing every terminal AND gate to `deg ≤ 2` (`h ≥ 7` on `secp256k1`, `h ≥ 15` on `NIST P-521`). |
| Total `MC` (`AND/XOR/1`) super-linear lower bounds | **NOT PROVED** | Block-squaring yields `h ≥ Ω(m / 2^{d-1})` for helper ANDs (here `d = 2 ⇒ h ≥ Ω(m)` with small constant `≈ 0.027 m`), not super-linear `ω(m)` total multiplicative complexity. |
| Razborov–Rudich natural-proofs barrier | **COMPATIBLE (BARRIER-RESPECTING)** | Correlation against `Poly_d` (`d = 2, 3`) is a **natural** property (large and `P`-constructive on truth tables); accordingly, it yields concrete polynomial/exponential-in-`m` floors against restricted low-degree classes (`MAJ ∘ Poly₂`, `MAJ ∘ Poly₃`, bounded-helper-AND circuits) without contradicting PRFs in `TC⁰`/`P/poly`. |

---

## 5. Attributions

- **Walsh–Riesz `L¹` Lyapunov transfer framework:** Fouvry & Mauduit (1996, *Acta Arithmetica*, dyadic trigonometric product `L¹` bounds); 1-term and 2-term rational certificates and zero-aliasing sub-prime trapezoidal reproducing kernel formalized self-containedly in Section 1.
- **Unconditional Stepanov–Weil character sum engine:** `RhoFloor.WeilCharSumEngine` (`norm_sum_quadraticChar_eval_mul_stdAddChar_le`).
- **Mersenne-prime `2^521 - 1` kernel-checkpoint pattern & `NIST P-521` primality:** Ben Carman (`RhoFloor.BitcoinPQShrincsVsP521Floor`, `RhoFloor.Primality`, PRs #1/#2/#4).
- **Straight-line `MCCircuit` / `MCProgram` formal model:** `RhoFloor.Frontier.Track25`.

---

## 6. Verbatim `#print axioms` Audit Transcript

Full automated audit (`157/157` public `theorem` and `lemma` declarations in `RhoFloor.Frontier.Track34`): **0 non-standard axioms, 0 diagnostics**. Key public declarations:

```text
'RhoFloor.Frontier.Track34.trapKernel_reproduces_walshRieszSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track34.prime_walshRiesz_L1_subprime_1term' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track34.prime_walshRiesz_L1_subprime_2term' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track34.weierstrass_cubic_shift_not_isSquare' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track34.p521_shift_resultant_no_roots' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track34.p521_cubic_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track34.p521_2shift_globally_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track34.secp256k1_2shift_globally_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track34.shifted_cubic_finset_prod_not_isSquare' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track34.deg2_block_squaring_corr_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track34.deg_d_block_squaring_corr_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track34.deg3_block_squaring_corr_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track34.intThreshold_polyDeg_nat_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track34.mcCircuit_helper_collapse_deg2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track34.helperGateCount_nat_ge_of_deg2_corr' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track34.secp256k1_255_thr_poly2_ge_62' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track34.secp256k1_255_thr_poly2_ge_69' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track34.secp256k1_256_strict_thr_poly2_ge_79' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track34.secp256k1_255_helper_ands_ge_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track34.secp256k1_255_helper_ands_ge_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track34.secp256k1_256_strict_helper_ands_ge_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track34.secp256k1_255_thr_poly3_ge_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track34.secp256k1_256_strict_thr_poly3_ge_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track34.p521_520_thr_poly2_ge_13643' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track34.p521_520_thr_poly2_ge_17330' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track34.p521_521_strict_thr_poly2_ge_19929' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track34.p521_520_helper_ands_ge_14' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track34.p521_520_helper_ands_ge_15' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track34.p521_521_strict_helper_ands_ge_15' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track34.p521_520_thr_poly3_ge_41' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track34.p521_520_thr_poly3_ge_45' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track34.p521_521_strict_thr_poly3_ge_48' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track34.track34_master_capstone' depends on axioms: [propext, Classical.choice, Quot.sound]
```
