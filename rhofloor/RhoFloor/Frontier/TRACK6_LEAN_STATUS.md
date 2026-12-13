# Track 6 Lean 4 Formalization Status (`RhoFloor/Frontier/Track6.lean`)

**Verification Command:**
```bash
cd /home/futurepaul/.t3/projects/rhofloor && lake env lean RhoFloor/Frontier/Track6.lean
```
**Status:** **PASS — Exit code `0`, `0` errors, `0` warnings, `0` `sorry`, `0` custom `axiom`, `0` `native_decide`.**
**Toolchain:** Lean `v4.36.0` / Mathlib4 `v4.36.0` (8,117 lines, single self-contained file [`RhoFloor/Frontier/Track6.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean), importing only `Mathlib` and prebuilt `RhoFloor.FixedGenWeilTransferFloor`).
**Axiom Footprint:** Every one of the **19 audited theorems** depends strictly on `[propext, Classical.choice, Quot.sound]` (verified in `section AxiomAudit` and reproduced verbatim below).

**Research & Verification Companions:**
- [`sketches/frontier_tracks/track6_paired_mask_ecc/BRIEF.md`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track6_paired_mask_ecc/BRIEF.md)
- [`sketches/frontier_tracks/track6_paired_mask_ecc/PROOF_DRAFT.md`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track6_paired_mask_ecc/PROOF_DRAFT.md)
- [`sketches/frontier_tracks/track6_paired_mask_ecc/exp1_antialias_optimizer.py`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track6_paired_mask_ecc/exp1_antialias_optimizer.py)
- [`sketches/frontier_tracks/track6_paired_mask_ecc/exp2_exact_certs_and_lang_uz_bz.py`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track6_paired_mask_ecc/exp2_exact_certs_and_lang_uz_bz.py)
- [`sketches/frontier_tracks/track6_paired_mask_ecc/exp3_raph_levien_c01_certs.py`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track6_paired_mask_ecc/exp3_raph_levien_c01_certs.py)

---

## 1. Model Scope & Analytic Input Boundary (Zero Custom `axiom`s!)

**Abstract Fixed-Generator Record (`PrimeWeierstrassFixedGen`):** All curve-observable theorems take an abstract fixed-generator enumeration record `E : PrimeWeierstrassFixedGen p n` (from `RhoFloor.FixedGenWeilTransferFloor`, encoding symmetry, valid-`x` coverage, cubic non-vanishing on `𝔽_p`, and the 4-element shift fiber; not yet wired to the literal elliptic-curve group homomorphism on Bitcoin's concrete generator `G`). Likewise, `secp256k1_langPolyU_B_foundation` takes `E`, `(ha0 : E.a_c = 0)`, and `(hb7 : E.b_c = 7)` explicitly.

**Zero Global Analytic Axioms:** The three 1D Deligne / Bombieri–Katz / Grothendieck–Ogg–Shafarevich Lang-sheaf exponential-sum bounds are isolated as explicit `Prop` hypotheses on theorem statements:

| Analytic Hypothesis (Explicit Theorem Input) | Line | Mathematical Content (Not Yet Discharged From Scratch in Mathlib) |
|---|---:|---|
| `HasLangSheafGenus4Bound` | [L95](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L95) | Genus-4 Lang-sheaf + Artin–Schreier GOS bound on the 2-shift cover `H = C̃_c` (`c ≠ 0`): `‖B_c(α, β, ξ, η₁, η₂)‖ ≤ 14√p` (`η ≠ 0`), `≤ 12√p` (`η = 0, ξ ≠ 0`), `≤ 6√p + 2` (`η = 0, ξ = 0`). |
| `HasLangSheafEllipticBound` | [L110](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L110) | Genus-1 Lang-sheaf + Artin–Schreier GOS bound on `E \ {O}`: `‖A_α(ξ, η)‖ ≤ 4√p` (`η ≠ 0`), `≤ 3√p` (`η = 0, ξ ≠ 0`). |
| `HasLangSheaf4ShiftBound` | [L120](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L120) | Genus-37 4-shift Lang-sheaf + Artin–Schreier GOS bound on `H_S` (`|S| = 4` distinct shifts): `‖B_S(α, ξ, η)‖ ≤ 104√p` (`η ≠ 0`), `≤ 96√p` (`η = 0, ξ ≠ 0`), `≤ 72√p + 8` (`η = 0, ξ = 0`). |

All paired-sine, single-cosine, and Raph-Levien `c = 1/10` witness identities, exact minorant Fourier decompositions (`M₀ = 10000`), weighted Gram / Forster / Muroga / 3-party box-norm / circuit / compressed-key reductions, **100% of Anti-Aliasing Walls 6A & 6B**, and **100% of the Bombieri–Stepanov Step 1 `(U_z(Y), B_z(S))` Lang-isogeny algebraic foundation** are **100% unconditional in Lean**.

---

## 2. Concrete Certified Bitcoin `secp256k1` Floors Proved in Lean

Replacing Track 1's sharp-edge lifted-mask Fourier $\ell_1$ penalty on $\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$ ($L_c(n) L_c(p) \approx 113.7974^2 = 12,949.85$, squared $1.6770 \times 10^8$) with the paired-sine witness $T(x) = s_n(k) s_p(y)$ (lifted-mask $\ell_1$ norm `= 1`) and the Raph-Levien `c = 1/10` plateau $T_{1/10}(x) = r_n(k) r_p(y)$ (peak $B = 0.81$, lifted-mask $\ell_1$ norm $A = 1.21$, minorant $Q_{10000}(\theta) = (1.1 + 0.2\cos 2\theta) L_{10000}(\theta)$):

| Regime, Witness & Observable | Explicit Analytic Input | Exact Split(s) | Exact Lean-Certified Floors | Notes / Outward-Rounded Python | Lean Theorem |
|---|---|---|---|---|---|
| **BIP-340 `g_ev`** — Pure paired sine `T` | **`G4` ONLY** (zero `E1`) | `(197, 58)` (SR) / `(196, 59)` (LTF, THR) | `signRank ≥ 65,250,000` · `THR_W ∘ RealLTF ≥ 5,200,000` · `THR_s ∘ THR ≥ 16` | Python outward-rounded SR: `65,314,599` | [`secp256k1_pairedSine_G4_only_floors`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L3183) |
| **BIP-340 `g_ev`** — Raph-Levien `c = 1/10` `T_{1/10}` | **`G4` ONLY** (zero `E1`) | **`(197, 58)`** | **`signRank ≥ 73,800,000`** · **`THR_W ∘ RealLTF ≥ 5,650,000`** · **`THR_s ∘ THR ≥ 16`** | **`+13.1%` SR / `+8.7%` LTF** over pure sine under `G4`-only! | [`secp256k1_raphLevien_G4_only_floors`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L6500) |
| **BIP-340 `g_ev`** — Pure paired sine `T` | **`G4 + E1`** | **`(197, 58)`** | **`signRank ≥ 85,800,000`** · **`THR_W ∘ RealLTF ≥ 7,750,000`** · **`THR_s ∘ THR ≥ 17`** | **`40.0×`** vs Track 1 · **new `THR ∘ THR ≥ 17` record** (`M(16) ≤ 7,021,936`); Python SR: `85,846,410` | [`secp256k1_pairedSine_G4E1_floors`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L3578) |
| **Compressed key `(x, y_parity)`** (`0x02`/`0x03`, either party) | **`G4 + E1`** | **`(197, 58)+1`** | **`signRank ≥ 85,800,000`** · **`THR_W ∘ RealLTF ≥ 7,750,000`** · **`THR_s ∘ THR ≥ 17`** | Exact inheritance with `y_parity` on row or column party | [`secp256k1_compressedKey_pairedSine_floors`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L3803) |
| **BIP-340 `g_ev` 4-shift** — Pure paired sine `T` | **`4-shift + G4`** (zero `E1`) | `(47, 47, 161)` | `MAJ ∘ Poly₂ ≥ 11` · `SYM ∘ AND₂ ≥ 113` · `3-NOF ≥ 4` | `boxDNorm ≤ 2/105` | [`secp256k1_pairedSine_4shift_floors`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L5310) |
| **BIP-340 `g_ev` 4-shift** — Raph-Levien `c = 1/10` `T_{1/10}` | **`4-shift + G4`** (zero `E1`) | `(46, 46, 163)` & `(47, 47, 161)` | **`MAJ ∘ Poly₂ ≥ 13`** (`12` on `(47,47,161)`) · **`SYM ∘ AND₂ ≥ 166`** (`129`) · **`3-NOF ≥ 4`** | `boxDNorm ≤ 67/4000` (`(46,46,163)`) / `19/1000` (`(47,47,161)`); **`0.81^8`** cuts collisions **`5.4×`**! | [`secp256k1_raphLevien_4shift_floors`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L6800) |
| **Compressed key `(x, y_parity)` 4-shift** (any party `j₀ : Fin 3`) | **`4-shift + G4`** (zero `E1`) | **`(46, 46, 163)+1`** | **`MAJ ∘ Poly₂ ≥ 13`** · **`SYM ∘ AND₂ ≥ 166`** · **`3-NOF ≥ 4`** | Exact 3-party inheritance for all `j₀ ∈ {0, 1, 2}` | [`secp256k1_compressedKey_4shift_floors`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L7066) |
| **Bonus `g_min` (`xOnlyLsb`)** — Single-cosine witness | **`G4 + E1`** | **`(197, 58)`** | **`signRank ≥ 132,300,000`** · **`THR_W ∘ RealLTF ≥ 10,390,000`** · **`THR_s ∘ THR ≥ 17`** | Python outward-rounded: `132,423,775` / `10,400,451` | [`secp256k1_cosine_gMin_floors`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L3866) |

---

## 3. Complete Index of Proved `[ADVANCE]` and `[WALL]` Theorems

### Section 1: Analytic Input Boundary, Sharp Frequency-Split Completion & Muroga Thresholds

| Tag | Lean Declaration | Line | Description |
|---|---|---:|---|
| `[HYP]` | `HasLangSheafGenus4Bound` / `HasLangSheafEllipticBound` / `HasLangSheaf4ShiftBound` | [L95](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L95), [L110](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L110), [L120](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L120) | Explicit `Prop` hypotheses isolating the three 1D GOS exponential-sum bounds (zero custom `axiom`s). |
| `[ADVANCE]` | `chiMat_hasOpNormLe_freqSplit` | [L1142](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L1142) | Sharp-diagonal Gershgorin operator-norm bound for `chiMat` on `boxX p a b`. |
| `[ADVANCE]` | `partial_thrOfLTF_weightSum_biasAware` | [L1270](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L1270) | Weighted bias-aware `THR_W ∘ RealLTF` lower bound using any real sign-agreeing witness `M` and `stairConst |Y|`. |
| `[ADVANCE]` | `murogaWeightBound_track6_certs` | [L1408](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L1408) | Kernel-verified Muroga thresholds `M(15) < 1,966,081` and **`M(16) ≤ 7,021,936 < 7,750,000`** (`THR_s ∘ THR ≥ 17`). |

### Section 2: Paired-Sine & Single-Cosine Anti-Aliased Witnesses + Exact `|T|` Minorant `L_{M₀}` (Unconditional)

| Tag | Lean Declaration | Line | Description |
|---|---|---:|---|
| `[ADVANCE]` | `sineMask` / `cosineMask` / `sineMask_eq_exp` / `cosineMask_eq_exp` | [L1423](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L1423), [L1427](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L1427), [L1443](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L1443), [L1468](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L1468) | Exact 2-exponential representations of `s_q(t) = (-1)^t sin(π t / q)` and `c_q(t) = (-1)^t cos(π t / q)` with lifted-mask Fourier `L¹` norm `= 1`. |
| `[ADVANCE]` | `absSinMinorant` / `absSinMinorant_bounds` | [L1540](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L1540), [L1570](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L1570) | Exact trigonometric minorant `L_{M₀}(θ) = absSinMean M₀ - absSinOsc M₀ θ` satisfying `0 ≤ L_{M₀}(θ) ≤ |sin θ|` pointwise with symbolic oscillation Fourier `L¹` norm `= absSinMean M₀ ≤ 2/π`. |
| `[ADVANCE]` | `pairedSine_two_lifts_exact` / `pairedSine_pointwise_identities` / `singleCosine_pointwise_identities` | [L1738](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L1738), [L1800](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L1800), [L1913](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L1913) | Exact 2-lift invariance, BIP-340 / `g_min` sign agreement, minorant inequality, and 1-line variance dominance. |

### Section 3 (A–F): Correlations, Concrete `secp256k1` Flagships, Raph-Levien `c = 1/10` Plateau & Compressed-Key Inheritance

| Tag | Lean Declaration | Line | Description |
|---|---|---:|---|
| `[ADVANCE]` | `complete_pairedSine_corr_le` / `complete_pairedAbsDev_corr_le` / `complete_4shift_pairedSine_corr_le` | [L2233](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L2233), [L2376](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L2376), [L5127](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L5127) | Exact complete 2-shift (`≤ 7√p/2`, `≤ 31 c⁴ √p`) and 4-shift (`≤ 13√p/2`) bounds for pure paired sine. |
| `[ADVANCE]` | `secp256k1_pairedSine_G4_only_floors` / `secp256k1_pairedSine_G4E1_floors` / `secp256k1_compressedKey_pairedSine_floors` / `secp256k1_cosine_gMin_floors` / `secp256k1_pairedSine_4shift_floors` | [L3183](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L3183), [L3578](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L3578), [L3803](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L3803), [L3866](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L3866), [L5310](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L5310) | Flagships 1–5 (pure paired-sine `G4`-only, `G4 + E1`, compressed key, `g_min` single cosine, and 4-shift). |
| `[ADVANCE]` | `plateauMask` / `raphLevien_c01_abs_le` / `plateauAbsMinorant` / `plateauVal` / `plateauAbsDev` | [L5529](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L5529), [L5544](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L5544), [L5660](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L5660), [L5838](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L5838), [L5845](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L5845) | Raph-Levien `c = 1/10` plateau (`sin θ + (1/10) sin 3θ`): exact peak `9/10` per factor (`B = 0.81` paired), lifted `L¹` norm `A = 1.21`, exact positive minorant `Q_{10000}(θ) = (11/10 + (1/5) cos 2θ) L_{10000}(θ) = μ_Q - ∑_{k=1}^{10001} q_k cos(2kθ)` with nonnegative weights `q_k ≥ 0` (so nonconstant cosine coefficients `-q_k ≤ 0`) summing to `∑ q_k = μ_Q > 0.65780`. |
| `[ADVANCE]` | `complete_plateau_corr_le` / `complete_plateauAbsDev_corr_le` / `complete_4shift_plateau_corr_le` / `mixedRadixD_boxDNormPow_le_bound` | [L5975](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L5975), [L6043](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L6043), [L6206](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L6206), [L6351](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L6351) | Complete 2-shift (`≤ (7/2)(1.21)²√p`), minorant residual (`≤ 31 dc_Q⁴ √p`), 4-shift (`≤ (13/2)(1.21)⁴√p`), and peak-scaled `B^(2^(d+1))` collision box-norm bound. |
| `[ADVANCE]` | `secp256k1_raphLevien_G4_only_floors` | [L6500](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L6500) | **Flagship 6 (`G4` only, zero `E1`, `(197, 58)`):** **`signRank ≥ 73,800,000`**, **`THR_W ∘ RealLTF ≥ 5,650,000`**, `THR_s ∘ THR ≥ 16`. |
| `[ADVANCE]` | `secp256k1_raphLevien_4shift_floors` | [L6800](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L6800) | **Flagship 7 (`4-shift + G4`, zero `E1`):** on `(46, 46, 163)`, **`MAJ ∘ Poly₂ ≥ 13`**, **`SYM ∘ AND₂ ≥ 166`**, **`3-NOF ≥ 4`**; on `(47, 47, 161)`, **`MAJ ∘ Poly₂ ≥ 12`**, **`SYM ∘ AND₂ ≥ 129`**, **`3-NOF ≥ 4`**. |
| `[ADVANCE]` | `secp256k1_compressedKey_4shift_floors` | [L7066](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L7066) | **Flagship 8 (`4-shift + G4`, compressed key `0x02`/`0x03`, any party `j₀ : Fin 3`):** inherits **`MAJ ∘ Poly₂ ≥ 13`**, **`SYM ∘ AND₂ ≥ 166`**, **`3-NOF ≥ 4`** on `(46, 46, 163)`. |

### Section 4 (`[WALL 6A]` & `[WALL 6B]`): Anti-Aliasing Conservation Walls & Raph Levien Tradeoff (100% Unconditional)

| Tag | Lean Declaration | Line | Description |
|---|---|---:|---|
| `[WALL 6A]` | `oddParitySign_exp_sum_exact` / `sineMask_fourierL1_and_mean_abs` | [L7126](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L7126), [L7284](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L7284) | Exact character sum `∑_{t=1}^{q-1} (-1)^t e_q(α t) = -i tan(π α.val / q)` (`‖·‖ ≤ cot(π / (2q))`, saturated at `α = ±(q-1)/2`). |
| `[WALL 6A]` | `wall6A_1d_oddSine_light_to_L1_optimal` | [L7373](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L7373) | **1D Uniform-Grid Light-to-Fourier-Mass Wall:** For every odd `q ≥ 3` and every parity-sign-agreeing mask `w` vanishing at `0`, `𝔼[|w|] ≤ ‖w‖_A · (cot(π/(2q)) / q)`, with exact equality attained by `sineMask q` and its positive scalar multiples. |
| `[WALL 6A]` | `wall6A_2d_pairedSine_light_to_L1_optimal` | [L7458](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L7458) | **Non-Separable 2D Light-to-Fourier-Mass Wall:** For every odd `n, p ≥ 3` and every (possibly non-separable) parity-sign-agreeing `W` vanishing on both axes, `𝔼[|W|] ≤ ‖W‖_A · (cot(π/(2n))/n) · (cot(π/(2p))/p)`, with exact equality attained by `sineMask n ⊗ sineMask p` and its positive scalar multiples. *(Optimizes the uniform-grid `𝔼[|W|]/‖W‖_A` ratio; circuit certificates also depend on peak amplitude `B`, Gram diagonals, and collision terms — demonstrated by Flagships 6 & 7!)* |
| `[WALL 6B]` | `wall6B_zeroCrossing_flattening_wall` / `wall6B_odd_mask_flattening_wall` | [L7578](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L7578), [L7600](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L7600) | **Zero-Crossing Flattening Conservation Wall:** For every mask vanishing at `0` (automatic for odd masks), `𝔼[|w|] ≤ ∑_{α ≠ 0} ‖(|w|)ˆ(α)‖` (relative off-DC Fourier `L¹` mass of `|w|` is always `≥ 1`). |
| `[ADVANCE]` | `raphLevien_2harm_plateau_properties` | [L7615](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L7615) | Exact Lean-proved properties of `raphPlateau c θ = sin θ + c sin(3θ)`: (1) factorization `sin θ (1 + 3c - 4c sin² θ)`, (2) nonnegativity on `[0, π]` for `-1/3 ≤ c ≤ 1`, and (3) peak flattening `|raphPlateau (1/5) θ| ≤ 9/10` (exact `max² = 512/675 < 81/100`). |

### Section 5 (`[ADVANCE — BOMBIERI–STEPANOV STEP 1]`): Exact `(U_z(Y), B_z(S))` Lang-Isogeny Algebraic Foundation (100% Unconditional)

| Tag | Lean Declaration | Line | Description |
|---|---|---:|---|
| `[ADVANCE]` | `langWeierstrassH` / `langArtinD` / `langPolyU` / `langPolyB` | [L7662](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L7662)–[L7677](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L7677) | Exact polynomial definitions over any `K` of characteristic `p`: `H(Y) = Y³ + aY + b`, `D(Y) = Y^p - Y`, `U_z(Y) = H(Y)(H(Y)^((p-1)/2) + 1)² - (z + Y^p + Y) D(Y)²`, `B_z(S) = (S^p - S)² - H(z)`. |
| `[ADVANCE]` | `langPolyU_monic_and_natDegree` | [L7695](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L7695) | For every odd prime `p ≥ 3` over any `Field K` (`CharP K p`, `a^p = a`, `b^p = b`), `U_z(Y)` is **monic of exact degree `2p + 1`**. |
| `[ADVANCE]` | `langPolyU_double_root_of_nonsquare` / `langPolyU_fixed_factor_strip_deg_n` | [L7800](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L7800), [L7819](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L7819) | Over `ZMod p`, every non-curve `y` (`¬ isValidX y`) is a `z`-independent root of multiplicity **at least two** (`(X - y)² ∣ U_z`; higher multiplicity can occur, e.g. triple root at `𝔽_7, H = X³ + 3, z = y = 0`). Stripping `F_ns = ∏_{¬isValidX y} (X - y)²` (`natDegree = 2p + 1 - n`) yields a monic primitive Lang-fiber polynomial `U_prim` of **exact degree `n`**. |
| `[ADVANCE]` | `langPolyU_iff_lang_x_eq` | [L7908](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L7908) | **Exact Lang Clearing Theorem:** For any `(Y, W)` on `E` (`W² = H(Y)`, `Y^p ≠ Y`), `x(Frob(P) - P) = z ↔ U_z(Y) = 0`. |
| `[ADVANCE]` | `langPolyU_ordinate_square_identity` | [L7938](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L7938) | **Universal Ordinate-Square Identity:** Whenever `U_z(Y) = 0` and `Y^p ≠ Y`, **`H(Y) · R² = H(z)`** unconditionally in `K`. |
| `[ADVANCE]` | `langPolyU_admits_twist_roots` | [L7993](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L7993) | **Quadratic-Twist Leakage of `U_z` Alone (for `H(z) ≠ 0`):** Every non-prime-field `Y` with non-square `H(Y)` yields `z` with `U_z(Y) = 0`, and whenever `H(z) ≠ 0`, `H(z)` is also non-square. |
| `[ADVANCE]` | `langPolyB_kills_all_twist_leakage` | [L8017](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L8017) | **100% Twist Killing by `B_z(S)` (for `H(z) ≠ 0`):** Requiring `U_z(Y) = 0`, `B_z(S) = 0`, `Y^p ≠ Y`, and **`H(z) ≠ 0`** forces `R ≠ 0` and `W := (S^p - S) / R` satisfying `W² = H(Y)`, `x(Frob(Y, W) - (Y, W)) = z`, and `y(Frob(Y, W) - (Y, W)) = S^p - S`. *(Necessity of `H(z) ≠ 0`: Astra's counterexample over `𝔽_{25} = 𝔽_5[t]/(t² - 2)` with `H(X) = X³ + 1, Y = 4 + 2t, z = 3 + 2t` has `R = H(z) = 0`.)* |
| `[ADVANCE]` | `secp256k1_langPolyU_B_foundation` | [L8054](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean#L8054) | Specialization of the complete `(U_z, B_z)` foundation to `Secp256k1.p, Secp256k1.n` given `(E : PrimeWeierstrassFixedGen Secp256k1.p Secp256k1.n)`, `(ha0 : E.a_c = 0)`, `(hb7 : E.b_c = 7)`. |

---

## 4. Verbatim `#print axioms` Audit Output

Captured directly from `cd /home/futurepaul/.t3/projects/rhofloor && lake env lean RhoFloor/Frontier/Track6.lean` (exit code `0`, `0` errors, `0` warnings, `22s` wall time):

```text
'RhoFloor.Frontier.Track6.secp256k1_pairedSine_G4_only_floors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track6.secp256k1_pairedSine_G4E1_floors' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track6.secp256k1_compressedKey_pairedSine_floors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track6.secp256k1_pairedSine_4shift_floors' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track6.secp256k1_cosine_gMin_floors' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track6.secp256k1_raphLevien_G4_only_floors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track6.secp256k1_raphLevien_4shift_floors' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track6.secp256k1_compressedKey_4shift_floors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track6.wall6A_1d_oddSine_light_to_L1_optimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track6.wall6A_2d_pairedSine_light_to_L1_optimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track6.wall6B_zeroCrossing_flattening_wall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track6.raphLevien_2harm_plateau_properties' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track6.langPolyU_monic_and_natDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track6.langPolyU_fixed_factor_strip_deg_n' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track6.langPolyU_iff_lang_x_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track6.langPolyU_ordinate_square_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track6.langPolyU_admits_twist_roots' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track6.langPolyB_kills_all_twist_leakage' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track6.secp256k1_langPolyU_B_foundation' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 5. Sharpest Remaining Fence

1. **Analytic Discharge of `HasLangSheafGenus4Bound` (Bombieri–Stepanov Steps 2–4) & Concrete Group Wiring:** Section 5 completes Step 1 of the `evtrapper` Bombieri–Stepanov roadmap unconditionally in Lean. The sharpest remaining fence is wiring `PrimeWeierstrassFixedGen` to the concrete elliptic-curve group homomorphism on Bitcoin's `secp256k1` generator `G` and formalizing Steps 2–4 (Stepanov auxiliary polynomial + Hasse-derivative vanishing count on the genus-4 2-shift cover `H = C̃_c`) to discharge `HasLangSheafGenus4Bound` (`14√p`) inside Lean without étale cohomology.
2. **Sign-Rank Ceiling Beyond `~10^8`:** While peak-flattening plateaus (`c = 1/10`) give real Lean-proved wins on `G4`-only (`73.8M` / `5.65M`) and 4-shift (`MAJ ∘ Poly₂ ≥ 13`, `SYM ∘ AND₂ ≥ 166`) by cutting peak variance and `B^8` collisions, across the explored paired-mask witness families (pure paired sine and low-harmonic plateaus) the `G4 + E1` Forster sign-rank estimates remain near `~8.6 × 10^7` *(neither Wall 6A nor Wall 6B proves a numerical circuit-certificate ceiling, as circuit bounds also depend on peak amplitude, Gram diagonals, and bias)*. Breaking toward `p^{1/4} ≈ 2^{64}` requires either a fundamentally different witness family or moving beyond Forster's `√(|X||Y|) / ‖M‖_op` spectral inequality / the `p^{1/2}` Gram exponent.
