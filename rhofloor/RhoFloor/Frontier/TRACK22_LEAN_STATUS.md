# Track 22 Lean 4 Status & Axiom Audit

**Module:** [`RhoFloor/Frontier/Track22.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean) (3,492 lines; 38 public `theorem`s + 9 public `lemma`s)  
**Companion Docs:** [`BRIEF.md`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track22_bitcoin_g4_and_taproot/BRIEF.md), [`PROOF_DRAFT.md`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track22_bitcoin_g4_and_taproot/PROOF_DRAFT.md), [`verify_track22.py`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track22_bitcoin_g4_and_taproot/verify_track22.py)  
**Imports:** `Mathlib` and prebuilt `RhoFloor.FixedGenWeilTransferFloor` ONLY (no `Track15`, `Track21`, `Track23`, no `lake build` needed).  
**Hygiene:** `0` `sorry`, `0` `admit`, `0` custom `axiom`, `0` `native_decide`, `0` `unsafe`, `0` `maxHeartbeats` overrides, `0` warnings, `0` errors (`set_option autoImplicit false`, `set_option relaxedAutoImplicit false`).

**Verification Commands (ALL passed, exit code `0`, zero warnings):**
- `cd /home/futurepaul/.t3/projects/rhofloor && lake env lean RhoFloor/Frontier/Track22.lean` (~12 s, exit `0`, empty output)
- `cd /home/futurepaul/.t3/projects/rhofloor && { cat RhoFloor/Frontier/Track22.lean; grep -oE "^(theorem|lemma) [A-Za-z0-9_']+" RhoFloor/Frontier/Track22.lean | awk '{print "#print axioms RhoFloor.Frontier.Track22." $2}'; } | lake env lean --stdin` (~12 s, exit `0`, **47/47** strictly `[propext, Classical.choice, Quot.sound]`)
- `cd /home/futurepaul/.t3/projects/rhofloor && python3 -W error -B sketches/frontier_tracks/track22_bitcoin_g4_and_taproot/verify_track22.py` (exit `0`, zero warnings)

---

## 1. Honest Scope & Dependency Matrix

| Result Class | Analytic Hypothesis | Concrete Target | Status |
| :--- | :--- | :--- | :--- |
| **Unconditional `α = 0` BIP-340 `y_parity` balance** | **NONE (100% unconditional)** | Literal `Secp256k1.G` (`k ∈ Icc 1 (n - 1)`) | **PROVED** (`∑ (-1)^{y_par} = 0`, `#{even} = #{odd} = (n-1)/2`) |
| **Unconditional `α = 0` `LSB(x)` equidistribution** | **NONE (100% unconditional)** | Literal `Secp256k1.G` (`k ∈ Icc 1 (n - 1)`) | **PROVED** (`|∑ s_p(x)| ≤ 3√p`, `|∑ (-1)^LSB(x)| < 345√p < (n-1)/2^{119}`) |
| **Front A — Forward Taproot / BIP-32 key-tweak parity floors** | **`E1` ONLY (ZERO `G4`!)** | Concrete `Secp256k1.G` & parameterized `NIST P-521` (`PrimeWeierstrassFixedGen`) | **PROVED** (`signRank > 2^{124}/2^{125}`, `UPP ≥ 125/126`, `THR_W ∘ RealLTF > 2^{117}`, **`THR_s ∘ THR ≥ 57`** on `secp256k1`; `signRank > 2^{257}`, `UPP ≥ 258`, **`THR_s ∘ THR ≥ 102/103`** on parameterized `P-521`) |
| **Front B — `G4` additive slice (`α = β = 0, η₁ = η₂ = 0, ξ ≠ 0`)** | **NONE (100% unconditional)** | ALL smooth/singular short Weierstrass curves (`p ≥ 5, c ≠ 0`) & concrete `Secp256k1.G` | **PROVED** (`≤ 12 √p`, exact match with `HasLangSheafGenus4Bound`; plus `|#C_c - p| ≤ 9 √p`) |
| **Front B — Disjoint-root & squarefreeness criterion on `secp256k1`** | **NONE (100% unconditional)** | ALL `c ∈ (ZMod Secp256k1.p) \ {0}` over EVERY field `K` of char `p` (incl. `𝔽̄_p`) | **PROVED** (`X³ + 7` & `(X + c)³ + 7` share NO root in `𝔽̄_p` & have no repeated roots; geometrically implies smooth genus-4 normalization via Riemann–Hurwitz) |
| **Front B — `E1 → G4` Fourier-Parseval second-moment bridge** | **`E1` ONLY (ZERO `G4`!)** | ALL `(α, β, ξ, η₁, η₂)` averaged in `L²` over `c ∈ 𝔽_p` | **PROVED** (`∑_c ‖B_c‖² ≤ 256 p²` for `η₁, η₂ ≠ 0`, RMS `≤ 16 √p`; `≤ 81 p²` for `α, β ≠ 0, η₁ = η₂ = 0`, **RMS `≤ 9 √p < 12 √p`**!) |
| **Front B — `G4 → HasCcCosYWeilBound (7 / 2)` bridge** | `HasLangSheafGenus4Bound E` | Any `PrimeWeierstrassFixedGen p n` | **PROVED** (sharpens `FixedGenWeilTransferFloor`'s constant `12` by `3.43×`!) |
| **Discrete-log floors (`x(kG) ↦ LSB(k)`)** | Still requires full `G4` (Track 6) | Track 6's `73.8M / 85.8M / 17-gate` floors | **NOT claimed from `E1` alone** (remaining `G4` fences: `α = β = 0, η ≠ 0` and general `(α, β)`) |
| **3-party NOF / `MAJ ∘ Poly_2`** | Requires `U^3` (quadratic phases `e_n(α k²)`) | — | **NOT claimed from `E1` alone** (`E1` controls `U^2` linear phases `e_n(α k)`) |

---

## 2. Complete Public Theorem & Lemma Inventory (47 Declarations)

### Section 1 — Spectral Hankel Engine, Anti-Aliased Sine Witness, Sharp `oddParitySign` `L¹` Bound, & Master Taproot Transfer

| Line | Declaration | Summary |
| :--- | :--- | :--- |
| [`Track22.lean#L105`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L105) | `hankelMatrix_hasOpNormLe_of_fourier_le` | Exact Parseval operator-norm ceiling `‖M_w‖_op ≤ max_α ‖ŵ(α)‖` for Hankel `M_w(a, b) = w(a + b)` on `ZMod n`. |
| [`Track22.lean#L177`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L177) | `hasOpNormLe_submatrix_inj` | Operator-norm preservation under arbitrary injective row/column restrictions (`ZMod n` ↩ `Cube b`). |
| [`Track22.lean#L218`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L218) | `decodeNat_lt_two_pow` | Little-endian `w`-bit decoding satisfies `decodeNat x < 2 ^ w`. |
| [`Track22.lean#L232`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L232) | `decodeNat_injective` | Injectivity of `decodeNat : Cube w → ℕ`. |
| [`Track22.lean#L253`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L253) | `cubeToZMod_injective` | Injectivity of `cubeToZMod n w : Cube w → ZMod n` whenever `2 ^ w ≤ n`. |
| [`Track22.lean#L273`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L273) | `halfFreq_ne_zero` | `((q - 1) / 2 : ZMod q) ≠ 0` for `3 ≤ q`. |
| [`Track22.lean#L281`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L281) | `sineMask_zero` | `sineMask q 0 = 0`. |
| [`Track22.lean#L285`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L285) | `sineMask_eq_exp` | Exact 2-term exponential identity `sineMask q t = (i/2) ψ_q(h t) - (i/2) ψ_q(-h t)` (`‖s_q‖_A = 1`, zero DC). |
| [`Track22.lean#L310`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L310) | `sineMask_neg` | Odd symmetry `sineMask q (-t) = -sineMask q t`. |
| [`Track22.lean#L320`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L320) | `sineMask_sign_and_abs` | Sign alignment with `(-1)^{t.val % 2}` and `|sineMask q t| = sin(π t.val / q)` for odd `q`. |
| [`Track22.lean#L382`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L382) | `absSinMean_pos` | Positivity of symbolic minorant mean `μ_{M₀} = (2/π)(1 - 1/(2M₀ + 1))` for `1 ≤ M₀`. |
| [`Track22.lean#L390`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L390) | `absSinOsc_zero` | Exact telescoping cancellation `absSinOsc M₀ 0 = absSinMean M₀` (`L_{M₀}(0) = 0`). |
| [`Track22.lean#L400`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L400) | `absSinMinorant_bounds` | Pointwise minorant `0 ≤ L_{M₀}(θ) ≤ |sin θ|` for all `θ ∈ ℝ`. |
| [`Track22.lean#L429`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L429) | `oddParitySign_dft_exact` | Exact closed-form DFT of `oddParitySign q` (`0` at `α = 0`, `-i tan(π α.val / q)` for `α ≠ 0`). |
| [`Track22.lean#L631`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L631) | `oddParitySign_fourier_L1_le` | Sharp Fourier `L¹` bound `‖oddParitySign q‖_A ≤ (2 / π) ln q + 1`. |
| [`Track22.lean#L799`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L799) | `stairConst_two_pow_sharp` | Sharp nuclear-norm staircase ceiling `stairConst (2 ^ b) ≤ (4 / π)(1 + ((b - 1)/2) ln 2) + π / 14`. |
| [`Track22.lean#L886`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L886) | `murogaWeightBound_track22_certs` | Kernel-certified Muroga thresholds `M(56) < 2^117`, `M(101) < 2^248`, `M(102) < 9 * 2^246`. |
| [`Track22.lean#L924`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L924) | `taproot_keyTweak_master_floors` | Master `E1`-only transfer theorem (`ZMod n` & `Cube b` `signRank`, `UPP`, `THR_W ∘ RealLTF`). |
| [`Track22.lean#L1237`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L1237) | `taproot_direct_signMatrix_hasOpNormLe` | Direct unweighted `±1` sign-matrix operator-norm bound `1 + z_cnt + C_E1 √p ((2/π) ln p + 1)`. |

### Section 2 — Concrete Bitcoin `Secp256k1.G` Cofactor-1 Wiring & 100% Unconditional `α = 0` Balance / Equidistribution

| Line | Declaration | Summary |
| :--- | :--- | :--- |
| [`Track22.lean#L1413`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L1413) | `shortWeierstrass_equation_iff` | Affine equation equivalence `y² = x³ + a x + b` for `shortWeierstrass a b`. |
| [`Track22.lean#L1419`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L1419) | `card_sq_eq_one_add_quadraticChar` | Universal finite-field square-root fiber count `#{y : y² = u} = 1 + χ₂(u)`. |
| [`Track22.lean#L1450`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L1450) | `shortWeierstrass_cofactor_one_card_and_sum` | Unconditional cofactor-1 group enumeration from Hasse bound + prime order `n`. |
| [`Track22.lean#L1599`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L1599) | `secp256k1_card_and_sum_eq_aff` | **UNCONDITIONAL** `#Secp256k1.affCurve.Point = Secp256k1.n` and exact affine sum bijection on Satoshi's `Secp256k1.G`. |
| [`Track22.lean#L1619`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L1619) | `secp256k1_coords_neg_and_ne_zero` | **UNCONDITIONAL** negation symmetry + `y(k•G) ≠ 0` AND `x(k•G) ≠ 0` (`7` non-square mod `p`) for ALL `k ∈ Icc 1 (n - 1)`. |
| [`Track22.lean#L1788`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L1788) | `secp256k1_yParity_exact_balance` | **UNCONDITIONAL** exact 50/50 BIP-340 `y_parity(k•G)` balance (`∑ (-1)^{y_par} = 0`, `#{even} = #{odd} = (n-1)/2`, `∑ s_p(y) = 0`). |
| [`Track22.lean#L1804`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L1804) | `shortWeierstrass_x_expSum_alpha0_unconditional` | **UNCONDITIONAL** `≤ 3 √p` pure-abscissa Weil bound for ALL short Weierstrass curves (`p ≥ 3`, `ξ ≠ 0`). |
| [`Track22.lean#L1850`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L1850) | `secp256k1_x_expSum_alpha0_unconditional` | **UNCONDITIONAL** `≤ 3 √p` pure-abscissa Weil bound directly on concrete `Secp256k1.G`. |
| [`Track22.lean#L1950`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L1950) | `secp256k1_xLsb_unconditional_equidistribution` | **UNCONDITIONAL** `|∑ s_p(x(k•G))| ≤ 3 √p` and `|∑ (-1)^LSB(x(k•G))| ≤ 3 √p ((2/π) ln p + 1) < 345 √p < (n - 1) / 2^{119}`. |

### Section 3 — Front A Flagships: Exponential `E1`-Only Taproot / BIP-32 Key-Tweak Parity Floors (Zero `G4`!)

| Line | Declaration | Summary |
| :--- | :--- | :--- |
| [`Track22.lean#L2514`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L2514) | `secp256k1_taproot_yParity_E1_floors` | **Concrete `Secp256k1.G`, `E1` ONLY:** `2^124 < signRank`, `125 ≤ UPP` (`ZMod n`); `2^123 < signRank`, `124 ≤ UPP`, `2^117 < THR_W ∘ RealLTF`, `2^117 < MAJ_s ∘ evalLTF` (510-bit), **`57 ≤ THR_s ∘ THR`** (`Cube 255`). |
| [`Track22.lean#L2554`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L2554) | `secp256k1_taproot_xLsb_E1_floors` | **Concrete `Secp256k1.G`, `E1` ONLY:** `2^125 < signRank`, `126 ≤ UPP` (`ZMod n`); `2^124 < signRank`, `125 ≤ UPP`, `2^117 < THR_W ∘ RealLTF`, `2^117 < MAJ_s ∘ evalLTF`, **`57 ≤ THR_s ∘ THR`** (`Cube 255`). |
| [`Track22.lean#L2585`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L2585) | `secp256k1_fixedGen_taproot_E1_floors` | Abstract `PrimeWeierstrassFixedGen` `secp256k1` twin matching `Track6.HasLangSheafEllipticBound E` for BOTH `y_parity` and `LSB(x)`. |
| [`Track22.lean#L2635`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L2635) | `p521_fixedGen_taproot_E1_floors` | **Parameterized NIST `P-521` (`[Fact p521_p.Prime]`, `[Fact p521_n.Prime]`, abstract `PrimeWeierstrassFixedGen`), `E1` ONLY:** `2^257 < signRank`, `258 ≤ UPP` (`ZMod n`); `2^256 < signRank`, `257 ≤ UPP` (`Cube 520`); `2^248 < THR_W ∘ RealLTF` + **`102 ≤ THR_s ∘ THR`** (`y_parity`); `9·2^246 < THR_W ∘ RealLTF` + **`103 ≤ THR_s ∘ THR`** (`LSB(x)`). |
| [`Track22.lean#L2687`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L2687) | `secp256k1_taproot_direct_signMatrix_opNorm` | **Concrete `Secp256k1.G`, `E1` ONLY:** direct unweighted `±1` `HasOpNormLe` bounds `< 460 √p` (`y_parity`) and `< 346 √p` (`LSB(x)`), with `z_cnt = 0`. |

### Section 4 — Front B: Attacking Genus-4 `G4` (`C_c`), Global Smoothness, & `E1 → G4` Parseval Bridge

| Line | Declaration | Summary |
| :--- | :--- | :--- |
| [`Track22.lean#L2769`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L2769) | `kEtaSum_zero` | `kEtaSum p 0 u = 1 + χ₂(u)` for odd `p ≥ 3`. |
| [`Track22.lean#L2784`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L2784) | `shortWeierstrass_2shift_Keta_factorization` | **UNCONDITIONAL** exact fiber factorization `∑_{C_c} ψ_p(ξx + η₁y₁ + η₂y₂) = ∑_x ψ_p(ξx) K_{η₁}(H(x)) K_{η₂}(H(x+c))`. |
| [`Track22.lean#L2827`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L2827) | `shortWeierstrass_2shift_klein4_splitting` | **UNCONDITIONAL** universal Klein-four (`V₄`) splitting on `C_c` for ALL `p ≥ 3, a, b, c, F` (including shared roots!). |
| [`Track22.lean#L2872`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L2872) | `shortWeierstrass_2shift_G4_alpha0_beta0_eta0_unconditional` | **UNCONDITIONAL** exact **`≤ 12 √p`** `G4` bound on `α = β = 0, η₁ = η₂ = 0, ξ ≠ 0` across ALL short Weierstrass curves & ALL `c ≠ 0`! |
| [`Track22.lean#L2937`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L2937) | `shortWeierstrass_2shift_pointCount_unconditional` | **UNCONDITIONAL** genus-4 point-count bound `|#C_c(𝔽_p) - p| ≤ 9 √p` across ALL short Weierstrass curves & ALL `c ≠ 0`. |
| [`Track22.lean#L3021`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L3021) | `secp256k1_2shift_G4_alpha0_beta0_eta0_unconditional` | **UNCONDITIONAL** exact **`≤ 12 √p`** `G4` bound wired directly to concrete `Secp256k1.G` (`k₁, k₂ ∈ Icc 1 (n - 1)`). |
| [`Track22.lean#L3054`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L3054) | `weierstrass_j0_shift_bezout_universal` | Universal `CommRing` Bézout identity placing `c (c⁶ + 27 b²)` inside `(x³ + b, (x + c)³ + b)`. |
| [`Track22.lean#L3063`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L3063) | `secp256k1_neg1323_not_cube` | **UNCONDITIONAL** kernel-verified Euler cubic non-residue proof that `-1323` is not a cube mod `Secp256k1.p` (`∀ c, c⁶ + 27·7² ≠ 0`). |
| [`Track22.lean#L3104`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L3104) | `secp256k1_2shift_globally_smooth` | **UNCONDITIONAL** disjoint-root & squarefreeness criterion on Bitcoin `secp256k1`: for ALL `c ≠ 0` and EVERY field `K` of char `p` (incl. `𝔽̄_p`), `X³ + 7` & `(X + c)³ + 7` share no root and have no repeated roots (geometrically implying smooth genus-4 normalization via Riemann–Hurwitz). |
| [`Track22.lean#L3145`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L3145) | `shortWeierstrass_2shift_eta1_only_splitting` | **UNCONDITIONAL** exact `η₂ = 0` splitting into `E₁` (`≤ 4 √p` when `(ξ, η₁) ≠ (0, 0)`) + Kummer-twisted elliptic sum (`χ₂(H(x + c)) ψ_p(ξx + η₁y)`). |
| [`Track22.lean#L3186`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L3186) | `g4_implies_hasCcCosYWeilBound` | Sharp bridge `HasLangSheafGenus4Bound E → E.HasCcCosYWeilBound (7 / 2)`. |
| [`Track22.lean#L3327`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L3327) | `g4_fourier_in_shift_eq_prod_E1` | **UNCONDITIONAL** exact Fourier-in-shift identity `zmodFourier B_• lam = A_α(ξ - lam, η₁) * A_β(lam, η₂)`. |
| [`Track22.lean#L3372`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L3372) | `g4_rms_over_shift_le_of_E1` | **`E1` ONLY:** Parseval second-moment bridge `∑_c ‖B_c‖² ≤ 256 p²` (`η₁, η₂ ≠ 0`, RMS `≤ 16 √p`) and `≤ (C₁ C₂)² p²` (`α, β ≠ 0`, giving `≤ 81 p²` / **RMS `≤ 9 √p`** at `η₁ = η₂ = 0`). |
| [`Track22.lean#L3474`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean#L3474) | `secp256k1_g4_rms_over_shift_of_E1` | Direct concrete `Secp256k1.G` instantiation of `g4_rms_over_shift_le_of_E1` (`≤ 256 p²` and `≤ 81 p²`). |

---

## 3. Verbatim `#print axioms` Audit Output (47/47 Clean)

Captured verbatim from `lake env lean --stdin` on [`RhoFloor/Frontier/Track22.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean) (exit code `0`, `0` warnings, `0` errors):

```text
'RhoFloor.Frontier.Track22.hankelMatrix_hasOpNormLe_of_fourier_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track22.hasOpNormLe_submatrix_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track22.decodeNat_lt_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track22.decodeNat_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track22.cubeToZMod_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track22.halfFreq_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track22.sineMask_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track22.sineMask_eq_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track22.sineMask_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track22.sineMask_sign_and_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track22.absSinMean_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track22.absSinOsc_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track22.absSinMinorant_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track22.oddParitySign_dft_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track22.oddParitySign_fourier_L1_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track22.stairConst_two_pow_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track22.murogaWeightBound_track22_certs' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track22.taproot_keyTweak_master_floors' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track22.taproot_direct_signMatrix_hasOpNormLe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track22.shortWeierstrass_equation_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track22.card_sq_eq_one_add_quadraticChar' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track22.shortWeierstrass_cofactor_one_card_and_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track22.secp256k1_card_and_sum_eq_aff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track22.secp256k1_coords_neg_and_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track22.secp256k1_yParity_exact_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track22.shortWeierstrass_x_expSum_alpha0_unconditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track22.secp256k1_x_expSum_alpha0_unconditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track22.secp256k1_xLsb_unconditional_equidistribution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track22.secp256k1_taproot_yParity_E1_floors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track22.secp256k1_taproot_xLsb_E1_floors' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track22.secp256k1_fixedGen_taproot_E1_floors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track22.p521_fixedGen_taproot_E1_floors' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track22.secp256k1_taproot_direct_signMatrix_opNorm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track22.kEtaSum_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track22.shortWeierstrass_2shift_Keta_factorization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track22.shortWeierstrass_2shift_klein4_splitting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track22.shortWeierstrass_2shift_G4_alpha0_beta0_eta0_unconditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track22.shortWeierstrass_2shift_pointCount_unconditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track22.secp256k1_2shift_G4_alpha0_beta0_eta0_unconditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track22.weierstrass_j0_shift_bezout_universal' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track22.secp256k1_neg1323_not_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track22.secp256k1_2shift_globally_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track22.shortWeierstrass_2shift_eta1_only_splitting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track22.g4_implies_hasCcCosYWeilBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track22.g4_fourier_in_shift_eq_prod_E1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track22.g4_rms_over_shift_le_of_E1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track22.secp256k1_g4_rms_over_shift_of_E1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Every single one of the **47/47** public theorems and lemmas depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`.
