# Track 33 Lean 4 Formalization Status

## Build & Hygiene Summary

| Metric | Value |
|---|---|
| Lean Modules | [Track33Core.lean](Track33Core.lean) (`3,050` lines) + [Track33.lean](Track33.lean) (`4,808` lines) = `7,858` lines total (both `< 6,000` lines) |
| Analytical Machinery | Uses finite sums throughout (no `MeasureTheory` lemmas invoked; both files import `Mathlib`) |
| Build Command | `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0 env LEAN_NUM_THREADS=1 lake build --wfail RhoFloor.Frontier.Track33` |
| Build Result | Exit `0`, `0` errors, `0` warnings (`Build completed successfully (18340 jobs)`) |
| Forbidden Substrings (case-insensitive: `sorry\|admit\|axiom\|native_decide\|unsafe\|implemented_by\|extern\|maxHeartbeats\|maxRecDepth`) | `0` matches across BOTH raw `.lean` files (code, comments, and docstrings) |
| Exhaustive `#print axioms` Audit | **172 / 172** public `theorem` (65) and `lemma` (107) declarations strictly within `[propext, Classical.choice, Quot.sound]` |
| Transitive `RhoFloor.*` Imports | `31` imported `RhoFloor.*` modules (`32` including `Track33` itself) — **0 heavy Era-2 shards** (zero `Push8`/`Push9`/`Low16`/`Low18`/`Low20`/`PTFDeg`, zero `MurogaThrThrFloor`/`SingleKeyExpMajTC0Floor`/`BezoutSchatten4LsbFloor`/`GradedQuotientMCFloor`/`KaneWilliamsTC0Floor`/`TC0FunnelFloor`) |
| Independent Python Verification | `taskset -c 0 python3 -W error -B sketches/frontier_tracks/track33_riesz_weil_bitcoin_mc/verify_track33.py` — exit `0`, `0` warnings |
| Companion Notes | [BRIEF.md](../../sketches/frontier_tracks/track33_riesz_weil_bitcoin_mc/BRIEF.md), [PROOF_DRAFT.md](../../sketches/frontier_tracks/track33_riesz_weil_bitcoin_mc/PROOF_DRAFT.md), [verify_track33.py](../../sketches/frontier_tracks/track33_riesz_weil_bitcoin_mc/verify_track33.py) |

---

## Public Theorem Inventory (All 65 Public Theorems with Exact Line Links)

### Core Engine — [Track33Core.lean](Track33Core.lean) (`3,050` lines; uses finite sums throughout, no `MeasureTheory` lemmas invoked)

#### Sections 0–1 (`A1.1`): Finite-Sum Discrete Trapezoidal Reproducing Kernel
- [`walshRieszSum_eq_subsetRieszProd_univ`](Track33Core.lean#L257) — Exact Riesz product factorization of Walsh exponential sums `F_a(θ) = R_{univ, a}(θ)`
- [`subsetRieszProd_eq_trigPoly`](Track33Core.lean#L299) — Trigonometric polynomial expansion of arbitrary-subset Riesz products `R_{S, a}(θ)`
- [`fejerKernel_eq_normSq_div`](Track33Core.lean#L399) — Exact Fejér kernel identity `K_R(φ) = |∑_{r < R} e(rφ)|² / R`
- [`norm_fejerKernel_eq_re`](Track33Core.lean#L495) — Nonnegativity & `‖K_R(φ)‖ = Re(K_R(φ))`
- [`fejerKernel_prime_avg_le`](Track33Core.lean#L502) — Exact prime-modulus Fejér average bound via finite sums
- [`trapezoidal_prime_L1_bound`](Track33Core.lean#L602) — Prime-modulus `L¹` constant for centered trapezoidal kernel `T_{A, B, c}`
- [`trapezoidal_exact_reproduction_general`](Track33Core.lean#L719) — Zero-aliasing discrete reproduction for general degree-`< N` trigonometric polynomials
- [`trapezoidal_exact_reproduction_subset`](Track33Core.lean#L815) — Zero-aliasing discrete reproduction specialized to subset Riesz products `R_{S, a}`
- [`trigPoly_modulus_L1_le_grid_L1`](Track33Core.lean#L845) — Master finite-orthogonality modulus-to-grid `L¹` transfer theorem

#### Section 2 (`A1.2` + `A2.1`): 1-Term Rational Lyapunov Riesz–Weil Engine (Transfer Upper Bound `λ = 53/40`) & Discrete Dirichlet `L¹`
- [`lyapunov_transfer_step`](Track33Core.lean#L924) — 1-term rational Lyapunov transfer bound `w(θ) = 1 + (2/7)|sin(πθ)|`, `λ = 53/40` (active quadratic discriminant `-3,136,000 < 0`; paired with `lyapunov_gap_avg_le` & `lyapunov_post_gap_step` at `M_gap = 1683/1400`)
- [`subsetRiesz_weighted_shifted_dyadic_avg_le`](Track33Core.lean#L1075) — Weighted shifted dyadic average induction for ANY bit-subset `S ⊆ Fin m`
- [`subset_riesz_shifted_dyadic_L1_le`](Track33Core.lean#L1312) — Uniform arbitrary-subset shifted dyadic `L¹` bound `≤ (9/7)(53/40)^|S|`
- [`subset_riesz_dyadic_L1_le`](Track33Core.lean#L1329) — Unshifted arbitrary-subset dyadic `L¹` bound `≤ (9/7)(53/40)^|S|`
- [`walsh_riesz_weighted_dyadic_avg_le`](Track33Core.lean#L1337) — Tight full-cube weighted dyadic average induction
- [`walsh_riesz_q4_dyadic_L1_le`](Track33Core.lean#L1477) — Tight `q = 4` full-cube dyadic `L¹` bound `≤ (164143/140000)(53/40)^m`
- [`modulus_walsh_riesz_L1_le_tight`](Track33Core.lean#L1497) — Half-cube prime-modulus Walsh `L¹` bound `≤ K_half * (164143/140000) * (53/40)^m`
- [`modulus_subset_riesz_L1_le`](Track33Core.lean#L1556) — Half-cube prime-modulus arbitrary-subset Riesz `L¹` bound `≤ K_half * (9/7) * (53/40)^|S|`
- [`discrete_dirichlet_even_grid_L1_le`](Track33Core.lean#L1700) — Even-grid discrete Dirichlet `L¹` bound `≤ (2/π) ln(2H) + 2` (via `inv_sin_le_inv_add_div_three` & `harmonic_sum_le_log_add_one`)
- [`shifted_geometric_modulus_L1_le`](Track33Core.lean#L1856) — Shifted prime-modulus geometric sum `L¹` bound `≤ ln p + 3`

#### Section 3 (`A1.3`): Linear-Subspace Collapse, Minorants, & Smooth Cubic Shift Non-Squareness
- [`mc_affine_subspace_collapse`](Track33Core.lean#L2335) — Linear-subspace collapse for arbitrary-depth `MCCircuit m 1` (agrees with `⟨a, x⟩ + b` on `K^⊥`, `dim K ≤ C.mcSize`; cf. Schnorr 1988, Boyar–Peralta–Pochuev 2000, Boyar–Find 2015 Prop. 1.4)
- [`mc_lower_of_walsh_flat`](Track33Core.lean#L2373) — Universal `MC` lower bound from uniform Walsh flatness
- [`mc_lower_of_weighted_minorant`](Track33Core.lean#L2501) — Universal promise-domain weighted minorant `MC` lower bound
- [`maj_poly1_lower_of_walsh_flat`](Track33Core.lean#L2569) — Universal `MAJ ∘ XOR` (`ComputedByMajOfPolyDeg 1`) lower bound from uniform Walsh flatness
- [`sineMask_eq_stdAddChar`](Track33Core.lean#L2642) — Exact 2-character additive expansion of `sineMask q t = (-1)^{t % 2} sin(πt/q)`
- [`sineMask_mul_lsb_eq_sin`](Track33Core.lean#L2668) — Parity sign cancellation `(-1)^{t % 2} * sineMask q t = sin(πt/q)`
- [`sin_sq_le_sin_and_eCircle`](Track33Core.lean#L2693) — Paired-sine `sin²(πt/q) ≤ sin(πt/q)` minorant & 3-term exponential expansion
- [`taproot_cos_sq_minorant`](Track33Core.lean#L2725) — Log-free `cos²(2πk/n)` minorant for Taproot symmetric ECDLP
- [`bit_j_shifted_sin_minorant`](Track33Core.lean#L2802) — Shifted-sine `sin(2π(x+1/2)/2^{j+1})` minorant for EVERY bit `j`
- [`smooth_cubic_shift_prod_not_isSquare`](Track33Core.lean#L2912) — Smooth Weierstrass cubic shift-product `H(X+c₁) H(X+c₂)` is monic of degree `6` and NOT a square for all `c₁ ≠ c₂` (`p ≥ 5`)

---

### Zero-Hypothesis Bitcoin `secp256k1` & `NIST P-521` Flagships — [Track33.lean](Track33.lean) (`4,808` lines)

#### Section 4 (`A1.4`): Universal Cofactor-1 Engines & 14 Concrete Zero-Hypothesis Single-Output Flagships
- [`p521_full_E1_sharp_weil`](Track33.lean#L246) — Zero-hypothesis full `E1` sharp Weil bound (`≤ 4√p` / `≤ 3√p`) on literal `NIST P-521`
- [`p521_pure_lang_eq_neg_one`](Track33.lean#L259) — Pure Lang character sum `= -1` on literal `NIST P-521`
- [`cofactor_one_validX_walsh_flat`](Track33.lean#L808) — Universal curve-membership Walsh flatness (`≤ 3 √p L1p`)
- [`cofactor_one_taproot_sym_mc_bound`](Track33.lean#L1216) — Universal Taproot symmetric ECDLP `MC` bound (`cos²` minorant, zero log)
- [`cofactor_one_bip340_lift_x_mc_bound`](Track33.lean#L1393) — Universal even-`y` `lift_x(x) ↦ lsb(k)` `MC` bound (4-char agreement weight / 9-char `sin²` minorant, zero `G4`, zero log)
- [`cofactor_one_smul_x_lsb_mc_bound`](Track33.lean#L1740) — Universal scalar-mult LSB `k ↦ x_0(kG)` `MC` bound (zero log)
- [`cofactor_one_smul_x_msb_mc_bound`](Track33.lean#L1861) — Universal scalar-mult MSB `k ↦ x_m(kG)` `MC` bound (zero log)
- [`cofactor_one_smul_x_any_bit_mc_bound`](Track33.lean#L2268) — Universal scalar-mult EVERY bit `j` `k ↦ x_j(kG)` `MC` bound (single `ln p`)
- [`secp256k1_isValidX_walsh_flat`](Track33.lean#L2690) — Uniform Walsh flatness of `secp256k1` curve membership (`≤ 3 * secpC * 2^232`)
- [`p521_isValidX_walsh_flat`](Track33.lean#L2702) — Uniform Walsh flatness of `NIST P-521` curve membership (`≤ 3 * p521C * 2^468`)
- [`secp256k1_isValidX_mc_ge_21`](Track33.lean#L2714) — **Bitcoin `secp256k1` `isValidSecpX` (`x < 2^255`): `MC ≥ 21`**
- [`secp256k1_isValidX_maj_xor_gt`](Track33.lean#L2739) — **Bitcoin `secp256k1` `isValidSecpX` (`x < 2^255`): `MAJ ∘ XOR > 1,984,197 > 2^{20.92}`**
- [`p521_isValidX_mc_ge_46`](Track33.lean#L2791) — **`NIST P-521` `isValidP521X` (`x < 2^520`): `MC ≥ 46`**
- [`p521_isValidX_maj_xor_gt`](Track33.lean#L2816) — **`NIST P-521` `isValidP521X` (`x < 2^520`): `MAJ ∘ XOR > 6.26 × 10^{13} > 2^{45.83}`**
- [`secp256k1_taproot_sym_ecdlp_mc_ge_19`](Track33.lean#L2865) — **Bitcoin `secp256k1` Taproot symmetric ECDLP (`x < 2^255`): `MC ≥ 19`** (beats Blueprint `15`)
- [`p521_taproot_sym_ecdlp_mc_ge_44`](Track33.lean#L2889) — **`NIST P-521` Taproot symmetric ECDLP (`x < 2^520`): `MC ≥ 44`** (beats Blueprint `38`)
- [`secp256k1_bip340_lift_x_mc_ge_18`](Track33.lean#L2913) — **Bitcoin `secp256k1` BIP-340 `lift_x(x) ↦ lsb(k)` (even-`y` promise on `x < 2^255`, zero `G4`): `MC ≥ 18`**
- [`p521_bip340_lift_x_mc_ge_43`](Track33.lean#L2938) — **`NIST P-521` even-`y` `lift_x(x) ↦ lsb(k)` (`x < 2^520`, zero `G4`): `MC ≥ 43`**
- [`secp256k1_smul_x_lsb_mc_ge_20`](Track33.lean#L2961) — **Bitcoin `secp256k1` scalar mult LSB `k ↦ x_0(kG)` (`1 ≤ k < 2^255`): `MC ≥ 20`** (beats Blueprint `15`)
- [`secp256k1_smul_x_msb_mc_ge_20`](Track33.lean#L2980) — **Bitcoin `secp256k1` scalar mult MSB `k ↦ x_{255}(kG)` (`1 ≤ k < 2^255`): `MC ≥ 20`** (beats Blueprint `15`)
- [`secp256k1_smul_x_any_bit_mc_ge_12`](Track33.lean#L3011) — **Bitcoin `secp256k1` scalar mult EVERY bit `j < 256` (`1 ≤ k < 2^255`): `MC ≥ 12`** (beats Blueprint `9`)
- [`p521_smul_x_lsb_mc_ge_45`](Track33.lean#L3072) — **`NIST P-521` scalar mult LSB `k ↦ x_0(kG)` (`1 ≤ k < 2^520`): `MC ≥ 45`** (beats Blueprint `38`)
- [`p521_smul_x_msb_mc_ge_45`](Track33.lean#L3094) — **`NIST P-521` scalar mult MSB `k ↦ x_{520}(kG)` (`1 ≤ k < 2^520`): `MC ≥ 45`** (beats Blueprint `38`)
- [`p521_smul_x_any_bit_mc_ge_36`](Track33.lean#L3122) — **`NIST P-521` scalar mult EVERY bit `j < 521` (`1 ≤ k < 2^520`): `MC ≥ 36`** (beats Blueprint `32`)

#### Section 5 (`A2.1`, `A2.2`, & Master Capstone): Arbitrary-Partition `signRank`/`UPP` & Multi-Output Sharing
- [`arbitrary_bit_partition_gram_offdiag_le`](Track33.lean#L3383) — Universal arbitrary bit-subset Gram off-diagonal bound (`6 √p K_half (9/7) (53/40)^|S|`)
- [`secp256k1_isValidX_arbitrary_partition_signRank_ge_54`](Track33.lean#L3636) — **Bitcoin `secp256k1` arbitrary `(242, 13)` bit-partition: `signRank ≥ 54` (`> 2^{5.75}`)**
- [`secp256k1_isValidX_arbitrary_partition_upp_ge_6`](Track33.lean#L3717) — **Bitcoin `secp256k1` arbitrary `(242, 13)` bit-partition: `UPPProtocol.depth ≥ 6`**
- [`p521_isValidX_arbitrary_partition_signRank_ge_11760`](Track33.lean#L3730) — **`NIST P-521` arbitrary `(491, 29)` bit-partition: `signRank ≥ 11,760` (`> 2^{13.52}`)**
- [`p521_isValidX_arbitrary_partition_upp_ge_14`](Track33.lean#L3816) — **`NIST P-521` arbitrary `(491, 29)` bit-partition: `UPPProtocol.depth ≥ 14`**
- [`low_d_block_factorized_L1_le`](Track33.lean#L3869) — Factorized low-`d` block `L¹` bound via 2D dyadic grid split (`K_full ≤ 3000005/1000000`)
- [`cofactor_one_low_d_block_walsh_le`](Track33.lean#L4126) — Universal cofactor-1 multi-output `k ↦ x_{0..d-1}(kG)` uniform Walsh bound feeding `Track25`
- [`secp256k1_smul_low22_mc_ge_25`](Track33.lean#L4606) — **Bitcoin `secp256k1` multi-output `k ↦ x_{0..21}(kG)`: `MC ≥ 25`**
- [`secp256k1_smul_low22_b2_nl_ge_25`](Track33.lean#L4613) — **Bitcoin `secp256k1` multi-output `k ↦ x_{0..21}(kG)`: full-`B₂` `C_{B₂}^{nl} ≥ 25`**
- [`p521_smul_low81_mc_ge_84`](Track33.lean#L4683) — **`NIST P-521` multi-output `k ↦ x_{0..80}(kG)`: `MC ≥ 84`**
- [`p521_smul_low81_b2_nl_ge_84`](Track33.lean#L4690) — **`NIST P-521` multi-output `k ↦ x_{0..80}(kG)`: full-`B₂` `C_{B₂}^{nl} ≥ 84`**
- [`track33_unconditional_bitcoin_p521_master_capstone`](Track33.lean#L4716) — **Unified Master Capstone (20 top-level conjuncts bundling all 22 concrete zero-hypothesis unconditional lower-bound theorems, including standalone LSB and MSB `≥ 20 / 45` floors)**

---

## Honest Scope Matrix

| Dimension | Exact Formal Scope | Known Mathematical Boundary / Caveat |
|---|---|---|
| Single-output `MC` | Unrestricted arbitrary-depth `AND/XOR/1` (`Track25.MCCircuit m 1`) | Walsh-flatness bounds are inherently capped by Parseval at `≤ m / 2`; linear `Ω(m)` scaling, not superlinear |
| `MAJ ∘ XOR` | Exact `ComputedByMajOfPolyDeg 1` majority of parities | Exponential scaling (`> 2^{20.92}` / `> 2^{45.83}`); Walsh flatness is a natural property (Razborov–Rudich) |
| Arbitrary-partition `signRank` & `UPP` | ANY subset `S ⊆ Fin m` (`|S| = 242` / `491` out of `255 / 520` bits), zero contiguity assumption | `ForsterSignRankFloor.upp_ge_log_signRank` bounds `signRank` via signed leaf contributions (`signRank ≤ leafCount ≤ 2^depth`), certifying lower bounds `6 ≤ P.depth` and `14 ≤ P.depth` with no matching upper bound established here; the Blueprint table used the `+1` bit-counting convention `⌈log₂ SR⌉ + 1` (`7` / `15`) |
| Multi-output `k ↦ x_{0..d-1}(kG)` | Both `MCCircuit` and full 16-gate `B2Circuit`, total domain `Fin 255 → Bool` / `Fin 520 → Bool` | Uses `Track25.sharing_mcCircuit_ge_d_add_m` at `m_bias = 3` (`d = 22 → 25`, `d = 81 → 84`); `k = 0` maps to `affPointX 0 = 0` |
| Input domains & BIP-340 promise | All theorems use 255-bit (`secp256k1`) / 520-bit (`NIST P-521`) inputs (`0 ≤ x < 2^{255}/2^{520}` or `k < 2^{255}/2^{520}`) | BIP-340 (`https://bips.dev/340/`) specifies `secp256k1` on full 256-bit `x` including failure behavior; our theorem captures the even-`y` promise of successful lifts on `0 ≤ x < 2^{255}` (and the analogous even-`y` lift convention on `NIST P-521` for `0 ≤ x < 2^{520}`); single-bit scalar-mult floors exclude `k = 0` |
| Curve membership predicate | `isSquareBool` (`@decide (IsSquare y) (Classical.propDecidable _)`) | Avoids synthesizing `Fintype.decidableExistsFintype` over 256/521-bit `ZMod p`; extensionally identical to `IsSquare` |

---

## Verbatim `#print axioms` Audit Output (All 65 Public Theorems)

All 172 public declarations (`65` theorems + `107` lemmas) across `Track33Core.lean` and `Track33.lean` were audited via `lake env lean --stdin`; 100% depend strictly on `[propext, Classical.choice, Quot.sound]`:

```text
'RhoFloor.Frontier.Track33.walshRieszSum_eq_subsetRieszProd_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.subsetRieszProd_eq_trigPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.fejerKernel_eq_normSq_div' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.norm_fejerKernel_eq_re' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.fejerKernel_prime_avg_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.trapezoidal_prime_L1_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.trapezoidal_exact_reproduction_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.trapezoidal_exact_reproduction_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.trigPoly_modulus_L1_le_grid_L1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.lyapunov_transfer_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.subsetRiesz_weighted_shifted_dyadic_avg_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.subset_riesz_shifted_dyadic_L1_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.subset_riesz_dyadic_L1_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.walsh_riesz_weighted_dyadic_avg_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.walsh_riesz_q4_dyadic_L1_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.modulus_walsh_riesz_L1_le_tight' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.modulus_subset_riesz_L1_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.discrete_dirichlet_even_grid_L1_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.shifted_geometric_modulus_L1_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.mc_affine_subspace_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.mc_lower_of_walsh_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.mc_lower_of_weighted_minorant' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.maj_poly1_lower_of_walsh_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.sineMask_eq_stdAddChar' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.sineMask_mul_lsb_eq_sin' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.sin_sq_le_sin_and_eCircle' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.taproot_cos_sq_minorant' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.bit_j_shifted_sin_minorant' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.smooth_cubic_shift_prod_not_isSquare' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.p521_full_E1_sharp_weil' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.p521_pure_lang_eq_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.cofactor_one_validX_walsh_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.cofactor_one_taproot_sym_mc_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.cofactor_one_bip340_lift_x_mc_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.cofactor_one_smul_x_lsb_mc_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.cofactor_one_smul_x_msb_mc_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.cofactor_one_smul_x_any_bit_mc_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.secp256k1_isValidX_walsh_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.p521_isValidX_walsh_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.secp256k1_isValidX_mc_ge_21' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.secp256k1_isValidX_maj_xor_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.p521_isValidX_mc_ge_46' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.p521_isValidX_maj_xor_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.secp256k1_taproot_sym_ecdlp_mc_ge_19' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.p521_taproot_sym_ecdlp_mc_ge_44' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.secp256k1_bip340_lift_x_mc_ge_18' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.p521_bip340_lift_x_mc_ge_43' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.secp256k1_smul_x_lsb_mc_ge_20' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.secp256k1_smul_x_msb_mc_ge_20' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.secp256k1_smul_x_any_bit_mc_ge_12' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.p521_smul_x_lsb_mc_ge_45' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.p521_smul_x_msb_mc_ge_45' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.p521_smul_x_any_bit_mc_ge_36' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.arbitrary_bit_partition_gram_offdiag_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.secp256k1_isValidX_arbitrary_partition_signRank_ge_54' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.secp256k1_isValidX_arbitrary_partition_upp_ge_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.p521_isValidX_arbitrary_partition_signRank_ge_11760' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.p521_isValidX_arbitrary_partition_upp_ge_14' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.low_d_block_factorized_L1_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.cofactor_one_low_d_block_walsh_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.secp256k1_smul_low22_mc_ge_25' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.secp256k1_smul_low22_b2_nl_ge_25' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.p521_smul_low81_mc_ge_84' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.p521_smul_low81_b2_nl_ge_84' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track33.track33_unconditional_bitcoin_p521_master_capstone' depends on axioms: [propext, Classical.choice, Quot.sound]
```
