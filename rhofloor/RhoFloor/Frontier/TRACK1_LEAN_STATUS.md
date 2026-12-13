# Track 1 Lean 4 Formalization Status (`RhoFloor/Frontier/Track1.lean`)

**Verification Command:**
```bash
cd /home/futurepaul/.t3/projects/rhofloor && lake env lean RhoFloor/Frontier/Track1.lean
```
**Status:** **PASS — Exit code `0`, `0` errors, `0` warnings, `0` `sorry`, `0` custom `axiom`, `0` `native_decide`.**
**Toolchain:** Lean `v4.36.0` / Mathlib4 `v4.36.0` (8,279 lines, single file [`RhoFloor/Frontier/Track1.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean), importing only `Mathlib` and prebuilt `RhoFloor.FixedGenWeilTransferFloor`).
**Axiom Footprint:** Every audited theorem depends strictly on a subset of `[propext, Classical.choice, Quot.sound]` (verified in `section AxiomAudit` and reproduced verbatim below).

---

## 1. Analytic Input Boundary (Zero Custom `axiom`s!)

No unproved analytic statement is asserted as a Lean `axiom`. Instead, the three 1D Deligne / Bombieri–Katz / Grothendieck–Ogg–Shafarevich Lang-sheaf exponential-sum bounds from `PROOF_DRAFT.md` and `PHASE2_PROOF_DRAFT.md` are isolated as explicit predicate hypotheses (`Prop` definitions), making every algebraic, Fourier, spectral, sign-rank, Gowers-norm, box-norm, circuit, and concrete numerical reduction **100% unconditional in Lean**:

| Analytic Hypothesis (Explicit Theorem Input) | Line | Mathematical Content (Not Proved From Scratch in Mathlib) |
|---|---:|---|
| `HasLangSheafGenus4Bound` | [L2148](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L2148) | Phase 1 genus-4 Lang-sheaf + Artin–Schreier GOS bound on the 2-shift cover `H = C̃_c` (`c ≠ 0`): `‖B_c(α, β, ξ, η₁, η₂)‖ ≤ 14√p` (`η ≠ 0`), `≤ 12√p` (`η = 0, ξ ≠ 0`), `≤ 6√p + 2` (`η = 0, ξ = 0`). |
| `HasLangSheafEllipticBound` | [L2163](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L2163) | Phase 1 genus-1 Lang-sheaf + Artin–Schreier GOS bound on `E \ {O}`: `‖A_α(ξ, η)‖ ≤ 4√p` (`η ≠ 0`), `≤ 3√p` (`η = 0, ξ ≠ 0`). |
| `HasLangSheaf4ShiftBound` | [L6807](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L6807) | Phase 2 genus-37 4-shift Lang-sheaf + Artin–Schreier GOS bound on `H_S` (`|S| = 4` distinct shifts): `‖B_S(α, ξ, η)‖ ≤ 104√p` (`η ≠ 0`), `≤ 96√p` (`η = 0, ξ ≠ 0`), `≤ 72√p + 8` (`η = 0, ξ = 0`). |

All algebraic obstructions feeding into those sheaves (`multiShiftGenus`, `multiShift_lift_cancellation`, `oddOrder_cubic_shift_coprime`, `multiShift_signCube_half_nonzero`), all Fourier / staircase / interval-completion inequalities, all Gowers `U^d` / `d`-party box-norm / circuit transfers, all compressed-key inheritance theorems, and **100% of Wall 1 and Wall 2** require **zero** analytic hypotheses at all.

---

## 2. Concrete Astra-Certified Cryptographic Floors Proved in Lean

Given ONLY `(hG4 : HasLangSheafGenus4Bound E)` and `(hE1 : HasLangSheafEllipticBound E)`:

| Curve & Observable | Split `(a, b)` | `signRank ≥` | `THR_W ∘ RealLTF` (`W ≥`) | `THR_s ∘ THR` (`s ≥`) | Lean Theorem |
|---|---|---:|---:|---:|---|
| **Bitcoin `secp256k1`** `g_min` (`xOnlyLsb`) | `(202, 53)` / `(203, 52)` | **`23,903,366`** | **`1,450,805`** | **`15`** | [`secp256k1_langSheaf_floors`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L4727) |
| **Bitcoin `secp256k1`** `g_ev` (BIP-340 `yEvenLsb`) | `(209, 46)` / `(210, 45)` | **`2,145,761`** | **`148,995`** | **`13`** | [`secp256k1_langSheaf_floors`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L4727) |
| **Bitcoin `secp256k1`** Compressed `(x, y_parity)` (`0x02`/`0x03`, either party) | `(209, 46)+1` / `(210, 45)+1` | **`2,145,761`** | **`148,995`** | **`13`** | [`secp256k1_compressedKey_floors`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L7389) |
| **NIST `P-521`** `g_min` (`xOnlyLsb`) | `(403, 117)` | **`131,254,322,183,194,505`** | **`3,674,513,928,844,310`** | **`31`** | [`p521_langSheaf_floors`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L4782) |
| **NIST `P-521`** `g_ev` (`yEvenLsb`) | `(411, 109)` | **`8,259,850,388,423,221`** | **`248,655,822,214,265`** | **`29`** | [`p521_langSheaf_floors`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L4782) |
| **NIST `P-521`** Compressed `(x, y_parity)` (`0x02`/`0x03`, either party) | `(411, 109)+1` | **`8,259,850,388,423,221`** | **`248,655,822,214,265`** | **`29`** | [`p521_compressedKey_floors`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L7430) |

---

## 3. Complete Index of Proved `[ADVANCE]` and `[WALL]` Theorems

### Section 1 (`[ADVANCE 1A]`): Multi-Shift Algebraic Genus, `2^(m - 1)` Cancellation & Arithmetic Obstructions (Unconditional)

| Tag | Lean Declaration | Line | Description |
|---|---|---:|---|
| `[ADVANCE]` | `multiShiftGenus` | [L81](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L81) | Exact genus formula `g(m) = 1 + 3 * (m - 1) * 2^(m - 2)` of the `m`-shift cover `H_S`. |
| `[ADVANCE]` | `multiShiftGenus_riemann_hurwitz` | [L87](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L87) | Exact Riemann–Hurwitz identity `2 g(m) - 2 = 3(m - 1) 2^(m - 1)` and `2 g(m) + 2 · 2^m = (3m + 1) 2^(m - 1) + 2` for all `m ≥ 2`. |
| `[ADVANCE]` | `multiShiftGenus_values` | [L107](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L107) | Exact values `g(2) = 4`, `g(4) = 37`, `g(8) = 1345`. |
| `[ADVANCE]` | `multiShiftGenus_two_pow` | [L112](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L112) | Specialized Gowers `U^d` genus formula at `m = 2^(d - 1)` (`d ≥ 2`). |
| `[ADVANCE]` | `multiShift_lift_cancellation` | [L124](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L124) | Exact `2^(m - 1)` lift cancellation `(1 / 2^m) * ((3m + 1) * 2^(m - 1) * s) = ((3m + 1) / 2) * s`. |
| `[ADVANCE]` | `oddPrime_not_dvd_two_pow` | [L141](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L141) | Unconditional odd-prime non-divisibility `¬ (n ∣ 2^k)`. |
| `[ADVANCE]` | `oddOrder_cubic_shift_coprime` | [L153](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L153) | For `p ≥ 5` and any root-free Weierstrass cubic `f`, `f(x + s₁)` and `f(x + s₂)` are coprime for `s₁ ≠ s₂`. |
| `[ADVANCE]` | `multiShift_signCube_half_nonzero` | [L320](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L320) | Sign-pairing on `{-1, +1}^m`: for any nonzero `η : Fin m → ZMod p` (`p ≥ 5`), at least `2^(m - 1)` sign choices produce a nonzero linear combination `∑ ε_i η_i ≠ 0`. |

### Section 2 (`[ADVANCE 1B]`): Sharp Fourier `L¹` Bounds, Frequency-Split Interval Completion & Constants (Unconditional)

| Tag | Lean Declaration | Line | Description |
|---|---|---:|---|
| `[ADVANCE]` | `inv_sin_le_inv_add_two_sevenths` | [L390](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L390) | Sharp elementary bound `(sin x)⁻¹ ≤ x⁻¹ + (2/7) x` on `(0, π/2]`. |
| `[ADVANCE]` | `cos_div_sin_le_inv` | [L414](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L414) | Elementary bound `cos x / sin x ≤ x⁻¹` on `(0, π/2]`. |
| `[ADVANCE]` | `stairConst_two_pow_sharp` | [L521](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L521) | Sharp dyadic staircase bound `stairConst (2^b) ≤ (4/π)(1 + ((b - 1)/2) ln 2) + π/14`. |
| `[ADVANCE]` | `log_two_gt_d20` / `log_two_lt_d20` | [L605](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L605), [L630](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L630) | 20-digit kernel-certified enclosure of `Real.log 2`. |
| `[ADVANCE]` | `oddParityFn_fourier_inversion` / `minRepParityFn_fourier_inversion` | [L692](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L692), [L701](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L701) | Exact DFT inversion for zero-ramp `oddParityFn` and `minRepParityFn` on `ZMod m`. |
| `[ADVANCE]` | `oddParityFourierCoeff_zero` / `oddParityFourierCoeff_norm_eq` | [L728](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L728), [L807](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L807) | Exact `c_0(m) = 0` and exact `‖c_α(m)‖` formula for odd `m`. |
| `[ADVANCE]` | `oddParityFourierCoeff_L1_le` | [L919](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L919) | Exact `L¹` bound `∑_{α ≠ 0} ‖c_α(m)‖ ≤ LcConst m = (2/π) ln m + (4/π)(1 - (ln 2)/2)`. |
| `[ADVANCE]` | `minRepFourierCoeff_zero_norm_le` / `minRepFourierCoeff_L1_le` | [L1047](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L1047), [L1125](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L1125) | Exact `‖d_0(n)‖ ≤ 1/n` and `L¹` bound `∑_{α ≠ 0} ‖d_α(n)‖ ≤ LdConst n = (1/π) ln n + (2/π)(1 - (ln 2)/2)`. |
| `[ADVANCE]` | `indicatorFourierSum_offDC_le` | [L1712](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L1712) | General AP off-DC indicator `L¹` bound `≤ PoffConst p = (2/π) ln p + 7/10`. |
| `[ADVANCE]` | `indicatorFourierSum_freqSplit_le` | [L1916](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L1916) | Frequency-split AP indicator `L¹` bound `≤ PoffStar p Y` / `≤ PStar p Y = 3/2 + (2/π) ln(2p/Y)` saving `ln Y`. |

### Section 3 (`[ADVANCE 1C]`): Phase 1 `14√p` Reduction & Concrete `secp256k1` / `P-521` Floors

| Tag | Lean Declaration | Line | Description |
|---|---|---:|---|
| `[ADVANCE]` | `xOnlyLsb_fourLift_eq` / `yEvenLsb_fourLift_eq` | [L2315](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L2315), [L2423](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L2423) | Exact zero-ramp 4-lift identities expressing `4 · C_2(c, ξ)` as fiber sums over `Icc 1 (n - 1)^2` (unconditional). |
| `[ADVANCE]` | `complete_minRep_corr_le` / `complete_yEven_corr_le` | [L2584](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L2584), [L2718](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L2718) | Exact complete shifted correlation bounds for `g_min` and `g_ev` under `HasLangSheafGenus4Bound` (`14√p` → `(7/2)√p` after `1/4` lift factor!). |
| `[ADVANCE]` | `incomplete_minRep_corr_freqSplit_le` / `incomplete_yEven_corr_freqSplit_le` | [L2884](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L2884), [L2933](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L2933) | Frequency-split incomplete shifted correlation bounds on arithmetic progressions. |
| `[ADVANCE]` | `singleInterval_bias_minRep_le` / `singleInterval_bias_yEven_le` | [L2972](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L2972), [L3072](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L3072) | Single-interval bias bounds for `g_min` and `g_ev` under `HasLangSheafEllipticBound`. |
| `[ADVANCE]` | `valid_box_card_ge_sharp` | [L3266](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L3266) | Sharp valid-point count lower bound inside `boxX p a b` via unconditional Weil `3√p` bound. |
| `[ADVANCE]` | `validSignMat_hasOpNormLe_freqSplit` / `chiMat_hasOpNormLe_freqSplit` | [L3420](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L3420), [L3491](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L3491) | Sharp-diagonal Gershgorin operator-norm bounds `HasOpNormLe` for `M_V` and `M_χ`. |
| `[ADVANCE]` | `partial_to_total_forster_signRank_unweighted` | [L3553](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L3553) | Exact unweighted partial-to-total Forster sign-rank inequality `√(|X||Y|) ≤ signRank S_F * (2 B_V + B_χ)` (unconditional). |
| `[ADVANCE]` | `partial_thrOfLTF_weightSum_biasAware` | [L3589](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L3589) | Exact bias-aware `THR_W ∘ RealLTF` / `MAJ_s ∘ RealLTF` lower bound with sharp right-staircase factor `stairConst |Y|` (unconditional). |
| `[ADVANCE]` | `murogaWeightBound_track1_certs` | [L3738](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L3738) | Kernel-verified Muroga thresholds `M(12) < 148,995`, `M(14) < 1,450,805`, `M(28) < 248,655,822,214,265`, `M(30) < 3,674,513,928,844,310`. |
| `[ADVANCE]` | `secp256k1_langSheaf_floors` | [L4727](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L4727) | **Flagship 1:** Exact Astra-certified `secp256k1` floors (`g_min`: `23,903,366` / `1,450,805` / `15`; `g_ev`: `2,145,761` / `148,995` / `13`). |
| `[ADVANCE]` | `p521_langSheaf_floors` | [L4782](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L4782) | **Flagship 2:** Exact Astra-certified NIST `P-521` floors (`g_min`: `131,254,322,183,194,505` / `3,674,513,928,844,310` / `31`; `g_ev`: `8,259,850,388,423,221` / `248,655,822,214,265` / `29`). |

### Section 4 (`[ADVANCE 2]`): Phase 2 Gowers `U^d`, General `d`-Party Box Norm & Discrepancy-to-Circuit Transfers

| Tag | Lean Declaration | Line | Description |
|---|---|---:|---|
| `[ADVANCE]` | `gowersUdPow` / `gowersUdNorm` | [L4851](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L4851), [L4858](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L4858) | General finite-abelian-group Gowers `U^d` norm `‖g‖_{U^d}^{2^d}` and `‖g‖_{U^d}`. |
| `[ADVANCE]` | `gowersUdPow_succ_eq_avg_sq` / `gowersUdPow_succ_eq_avg_slice` | [L4943](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L4943), [L4983](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L4983) | Exact `h_{d+1}` change-of-variables and inductive slice identities for `U^{d+1}` (unconditional). |
| `[ADVANCE]` | `gowersUdPow_tight_lower_bound` | [L5040](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L5040) | Unconditional tightness floor `|G|^{-1} (𝔼[g^2])^{2^d} ≤ gowersUdPow (d + 1) g` (proving `p^{-1/2^{d+1}}` is tight!). |
| `[ADVANCE]` | `gowersUdPow_distinct_shifts_bound` | [L5075](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L5075) | Exact `{-1, 0, 1}^d` hyperplane-collision bound `gowersUdPow (d + 1) g ≤ ((3^d - 1)/2) / p + (M / p)^2` over `ZMod p` (unconditional). |
| `[ADVANCE]` | `boxDNormPow` / `boxDNorm` | [L5286](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L5286), [L5297](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L5297) | General `(d + 1)`-party box norm `‖T‖_{□^{d+1}}^{2^{d+1}}` and `‖T‖_{□^{d+1}}`. |
| `[ADVANCE]` | `boxD_cylinder_corr_pow_le` / `boxD_cylinder_corr_le` | [L5323](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L5323), [L5524](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L5524) | Inductive Gowers–Cauchy–Schwarz cylinder-product inequality `‖𝔼[T · ∏ u_j]‖ ≤ ‖T‖_{□^{d+1}}` (unconditional). |
| `[ADVANCE]` | `nofD_lower_of_boxDNorm` | [L5557](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L5557) | Unconditional `(d + 1)`-NOF communication lower bound `𝔼[|T|] ≤ 2^c · ‖T‖_{□^{d+1}}`. |
| `[ADVANCE]` | `majOfGateClass_lower_of_corr_bound` | [L5618](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L5618) | General bias-aware `MAJ_s ∘ G` lower bound `𝔼[|T|] ≤ s · B_gate + (s + 1) |𝔼[T]|`. |
| `[ADVANCE]` | `polyDCylinder_corr_le` / `majOfPolyD_lower_of_boxDNorm` | [L5732](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L5732), [L5762](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L5762) | Unconditional `MAJ_s ∘ Poly_d(𝔽₂)` lower bound from `boxDNorm`. |
| `[ADVANCE]` | `stepPerFourierCoeff_L1_eq_stairConst` / `stairConst_odd_le_log` | [L5802](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L5802), [L5956](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L5956) | Exact `L¹` Fourier norm of odd-periodic step on `ZMod (2M)` equals `stairConst M`, and `stairConst (2W + 1) ≤ (2/π) ln(4W + 1) + 3/2`. |
| `[ADVANCE]` | `intPTFDCylinder_corr_le` / `majOfIntPTFD_lower_of_boxDNorm` | [L6093](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L6093), [L6161](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L6161) | Unconditional `MAJ_s ∘ IntPTF_d^W` lower bound `𝔼[|T|] ≤ s ((2/π) ln(4W + 1) + 3/2) ‖T‖_{□^{d+1}} + (s + 1) |𝔼[T]|`. |
| `[ADVANCE]` | `majOfRealPTFD_lower_of_boxDNorm` | [L6187](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L6187) | Unconditional `MAJ_s ∘ RealPTF_d` lower bound via Hadamard–Muroga (`realLTF_exists_intLTF_hadamard`). |
| `[ADVANCE]` | `symOfAndD_lower_of_boxDNorm` | [L6270](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L6270) | Unconditional `SYM ∘ AND_d` lower bound `𝔼[|T|] ≤ √(s + 1) · ‖T‖_{□^{d+1}}` via Parseval on `ZMod (s + 1)`. |
| `[ADVANCE]` | `boxDNormPow_real_eq_cube_avg` | [L6425](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L6425) | Exact cube-average expansion of `boxDNormPow` peeling the first `d` coordinates from the last. |
| `[ADVANCE]` | `mixedRadixNat_lt_and_inj` / `mixedRadixD_shifts_distinct` | [L6564](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L6564), [L6625](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L6625) | Mixed-radix injectivity and pairwise distinctness of all `2^d` corner shifts for `∀ j, u0 j ≠ u1 j`. |
| `[ADVANCE]` | `mixedRadixD_boxDNormPow_le` | [L6647](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L6647) | General `(d + 1)`-way mixed-radix box-norm bound `‖g‖_{□^{d+1}}^{2^{d+1}} ≤ ∑_{j < d} 2^{-b_j} + (C_corr / 2^{b_d})^2`. |
| `[ADVANCE]` | `complete_4shift_yEven_corr_le` / `incomplete_4shift_yEven_corr_le` | [L6824](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L6824), [L7019](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L7019) | Exact 4-shift (`104√p` → `(13/2)√p`) complete & incomplete correlation bounds for `g_ev` under `HasLangSheaf4ShiftBound`. |
| `[ADVANCE]` | `langSheaf4Shift_gowersU3_le` / `langSheaf4Shift_box3NormPow_le` | [L7054](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L7054), [L7095](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L7095) | Phase 2 `U³` Gowers norm and 3-way mixed-radix box norm bounds for BIP-340 `g_ev` under `HasLangSheaf4ShiftBound`. |

### Section 5 (`[ADVANCE 3]`): Compressed Bitcoin Key `(x, y_parity)` Inheritance

| Tag | Lean Declaration | Line | Description |
|---|---|---:|---|
| `[ADVANCE]` | `compressedKeyScalar_ptX_ptY` | [L7205](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L7205) | Decoding `(E.ptX k, decide ((E.ptY k).val % 2 = 1))` recovers the exact secret scalar `k ∈ {1, ..., n - 1}`. |
| `[ADVANCE]` | `compressedKey_bij_nonzeroScalars` | [L7241](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L7241) | Exact equivalence `{q : ZMod p × Bool // E.isValidX q.1} ≃ {k : ℕ // k ∈ Icc 1 (n - 1)}`. |
| `[ADVANCE]` | `compressedKeyLsb_identities` | [L7265](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L7265) | Exact `0x02`/`0x03` parity laws (`false ↦ yEvenLsb`, `true ↦ !yEvenLsb`, literal `decide (k % 2 = 1)` at every `kG`). |
| `[ADVANCE]` | `signRank_submatrix_le` | [L7297](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L7297) | Unconditional submatrix monotonicity `signRank (M.submatrix f g) ≤ signRank M`. |
| `[ADVANCE]` | `compressedKey_inherits_gEv_floors` | [L7317](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L7317) | Identical inheritance of `signRank`, `ThrOfLTF.weightSum`, and `RealThrOfLTF` gate count with `yOdd` on EITHER party. |
| `[ADVANCE]` | `secp256k1_compressedKey_floors` / `p521_compressedKey_floors` | [L7389](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L7389), [L7430](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L7430) | Concrete literal compressed-key floors for **Bitcoin `secp256k1`** (`2,145,761` / `148,995` / `13`) and **NIST `P-521`** (`8,259,850,388,423,221` / `248,655,822,214,265` / `29`). |
| `[ADVANCE]` | `compressedKey_dway_slice_preserves_cylinder` | [L7468](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L7468) | Fixing `yOdd = false` on ANY party `j₀` preserves `IsCylinder j` for all `j`, transferring all Phase 2 `d`-party `boxDNorm` bounds identically. |

### Section 6A (`[WALL 1]`): Uncompressed Sparse-Graph `signRank ≤ 3` Rim Wall (100% Unconditional)

| Tag | Lean Declaration | Line | Description |
|---|---|---:|---|
| `[WALL 1A]` | `partialFunction_graph_signRank_le_three` | [L7500](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L7500) | ANY `±1` partial-function graph `f : Fin m → Option (Fin n)` has **`signRank ≤ 3`** via explicit parabola realization `v(j) = (1, j, j²)`, `u(i) = (1/2 - j₀², 2 j₀, -1)`. |
| `[WALL 1B]` | `ellipticCurve_graph_signRank_le_three` | [L7544](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L7544) | ANY elliptic-curve locus `M(x, y) = if y² = f(x) then 1 else -1` over `ZMod p` (0, 1, or 2 `+1`-entries per row) has **`signRank ≤ 3`** via explicit folded-parabola realization `t(y) = (y.val - p/2)²`, `v(y) = (1, t(y), t(y)²)`. |
| `[WALL 1C]` | `uncompressed_xy_lsb_total_extension_signRank_eq_one` | [L7628](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L7628) | On EVERY `E : PrimeWeierstrassFixedGen p n`, literal secret-scalar parity `(-1)^k` on all affine points `(E.ptX k, E.ptY k)` extends to a total `F : ZMod p → ZMod p → Bool` with **exact `signRank (boolSignMatrix F) = 1`**. |
| `[WALL 1D]` | `hasOpNormLe_transpose` / `forster_sparse_graph_barrier` | [L7668](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L7668), [L7702](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L7702) | Frobenius spectral barrier: whenever `|V| ≤ |X|` or `|V| ≤ |Y|`, `|V| ≤ B · √(|X||Y|)`, proving the Forster spectral ratio `|V| / (B √(|X||Y|)) ≤ 1` (vacuous on sparse uncompressed 2D curve graphs). |

### Section 6B (`[WALL 2]`): Teichmüller / Anomalous `ℤ/p²ℤ` Degree-`p` Wall (100% Unconditional)

| Tag | Lean Declaration | Line | Description |
|---|---|---:|---|
| `[WALL 2A]` | `zmod_poly_degree_ge_of_zeros` | [L7765](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L7765) | Over `ZMod p` (`p` prime), any nonzero polynomial `P` vanishing on `S : Finset (ZMod p)` has `S.card ≤ P.natDegree`. |
| `[WALL 2B]` | `zmod_poly_degree_ge_p_sub_one` | [L7777](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L7777) | `(p - 1)`-point vanishing (`p - 1 ≤ P.natDegree`), full-field vanishing (`P = 0 ∨ p ≤ P.natDegree`), and interpolation uniqueness for `natDegree < p`. |
| `[WALL 2C]` | `zmod_kronecker_indicator_degree_ge` | [L7807](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L7807) | Any `P : (ZMod p)[X]` computing the Kronecker indicator `if x = a then 1 else 0` on `ZMod p` has `p - 1 ≤ P.natDegree`. |
| `[WALL 2D]` | `fermatQuotient_poly_degree_ge` | [L7861](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L7861) | For EVERY odd prime `p ≥ 3`, any `P : (ZMod p)[X]` interpolating the Frobenius-lift Fermat quotient `fermatQuotient p x = ((x^p - x) / p) mod p` on `ZMod p` has **`p - 1 ≤ P.natDegree`** (proved via exact finite-difference polynomial `D(X) = P(X + 1) - P(X) - R(X) = 1 - (X + 1)^(p - 1)` and `X^(p - 2)` coefficient contradiction `2 = 1` in `ZMod p`). |
| `[WALL 2E]` | `anomalous_linear_observable_signRank_collapse` | [L8116](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L8116) | On anomalous curves (`n = p`) exposing linear Smart-lift `z = c · k`: direct radix split `u + 2^a v` (`a ≥ 1`) collapses to **exact `signRank = 1`**; modular additive split `(u + v) mod p` (any odd `p`) collapses to **`signRank ≤ 2`**. |
| `[WALL 2F]` | `gos_vacuity_of_linear_conductor` | [L8209](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track1.lean#L8209) | Any 1D GOS exponential-sum bound with Swan conductor / genus `C ≥ √p` gives `p ≤ C · √p` (strictly weaker than the trivial bound `p`). |

---

## 4. Verbatim `#print axioms` Audit Output

Captured directly from `cd /home/futurepaul/.t3/projects/rhofloor && lake env lean RhoFloor/Frontier/Track1.lean` (exit code `0`, `0` warnings):

```text
'RhoFloor.Frontier.Track1.multiShiftGenus_riemann_hurwitz' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track1.multiShiftGenus_values' depends on axioms: [propext]
'RhoFloor.Frontier.Track1.multiShift_lift_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track1.multiShift_signCube_half_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track1.oddParityFourierCoeff_L1_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track1.minRepFourierCoeff_L1_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track1.indicatorFourierSum_freqSplit_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track1.complete_minRep_corr_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track1.complete_yEven_corr_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track1.partial_to_total_forster_signRank_unweighted' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track1.partial_thrOfLTF_weightSum_biasAware' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track1.secp256k1_langSheaf_floors' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track1.p521_langSheaf_floors' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track1.gowersUdPow_tight_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track1.gowersUdPow_distinct_shifts_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track1.boxD_cylinder_corr_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track1.nofD_lower_of_boxDNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track1.majOfPolyD_lower_of_boxDNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track1.majOfIntPTFD_lower_of_boxDNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track1.majOfRealPTFD_lower_of_boxDNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track1.symOfAndD_lower_of_boxDNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track1.mixedRadixD_boxDNormPow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track1.langSheaf4Shift_gowersU3_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track1.langSheaf4Shift_box3NormPow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track1.compressedKey_bij_nonzeroScalars' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track1.compressedKeyLsb_identities' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track1.compressedKey_inherits_gEv_floors' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track1.secp256k1_compressedKey_floors' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track1.p521_compressedKey_floors' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track1.compressedKey_dway_slice_preserves_cylinder' depends on axioms: [propext]
'RhoFloor.Frontier.Track1.partialFunction_graph_signRank_le_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track1.ellipticCurve_graph_signRank_le_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track1.uncompressed_xy_lsb_total_extension_signRank_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track1.forster_sparse_graph_barrier' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track1.zmod_poly_degree_ge_of_zeros' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track1.zmod_kronecker_indicator_degree_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track1.fermatQuotient_poly_degree_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track1.anomalous_linear_observable_signRank_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track1.gos_vacuity_of_linear_conductor' depends on axioms: [propext, Classical.choice, Quot.sound]
```
