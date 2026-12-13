# Track 11 Lean 4 Formalization Status (`RhoFloor/Frontier/Track11.lean`)

**Verification Commands:**
```bash
cd /home/futurepaul/.t3/projects/rhofloor && lake env lean RhoFloor/Frontier/Track11.lean
cd /home/futurepaul/.t3/projects/rhofloor && lake env lean --stdin < RhoFloor/Frontier/Track11.lean
```
**Status:** **PASS — Exit code `0`, `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` custom `axiom`, `0` `native_decide`.**
**Toolchain:** Lean `v4.36.0` / Mathlib4 `v4.36.0` (3,890 lines, single self-contained file [`RhoFloor/Frontier/Track11.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track11.lean), importing only `Mathlib` and prebuilt `RhoFloor.FixedGenWeilTransferFloor`, `<10s` check time).
**Axiom Footprint:** Every one of the **30 audited headline theorems/definitions** depends strictly on `[propext, Classical.choice, Quot.sound]` (verified via both direct file compilation and `lake env lean --stdin < RhoFloor/Frontier/Track11.lean`; verbatim output reproduced in Section 4 below).

**Research & Verification Companions:**
- [`sketches/frontier_tracks/track11_secp256k1_wiring_stepanov/BRIEF.md`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track11_secp256k1_wiring_stepanov/BRIEF.md)
- [`sketches/frontier_tracks/track11_secp256k1_wiring_stepanov/PROOF_DRAFT.md`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track11_secp256k1_wiring_stepanov/PROOF_DRAFT.md)
- [`sketches/frontier_tracks/track11_secp256k1_wiring_stepanov/verify_track11.py`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track11_secp256k1_wiring_stepanov/verify_track11.py)

---

## 1. Honest Scope & Walls vs. Fences Disclosure

1. **Abstract `PrimeWeierstrassFixedGen` Record Gap — COMPLETELY ELIMINATED (Front 1):**
   - `weierstrassGroupToFixedGen` constructs a genuine `PrimeWeierstrassFixedGen p n` instance unconditionally from ANY smooth short Weierstrass curve `shortWeierstrass a b : WeierstrassCurve (ZMod p)` (`p ≥ 5` prime) and ANY point `G : W.toAffine.Point` of odd prime order `n ≥ 3` satisfying `p + 1 + 2 √p < 2 n` — proving Hasse's Theorem, cofactor `h = 1`, full group generation `⟨G⟩ = E(𝔽_p)`, cubic non-vanishing, and the 4-element shift fiber directly from Mathlib's real chord **and** doubling group law!
   - `secp256k1FixedGen : PrimeWeierstrassFixedGen Secp256k1.p Secp256k1.n` instantiates it concretely on Bitcoin's `Secp256k1.curve` (`y² = x³ + 7`, `a_c = 0`, `b_c = 7`) and Satoshi's generator `Secp256k1.G = (Gx, Gy)` — proving (with zero `native_decide` and only standard axioms) that `Fintype.card Secp256k1.affCurve.Point = Secp256k1.n` (cofactor `h = 1`) and wiring it directly into `FixedGenWeilTransferFloor.secp256k1_fixed_G_weil_transfer_floor` (`secp256k1_concrete_G_weil_transfer_floor`, which eliminates the abstract `E` record while explicitly retaining the five analytic Weil/Lang-sheaf hypotheses). Because `secp256k1FixedGen` has the exact type `PrimeWeierstrassFixedGen Secp256k1.p Secp256k1.n` (with `a_c = 0` and `b_c = 7` by `rfl`), it is an immediate drop-in term for all 8 concrete `secp256k1` flagships and `secp256k1_langPolyU_B_foundation` in [`Track6.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track6.lean) (not imported directly here only because `lake build` is disabled across parallel Frontier tracks so `RhoFloor.Frontier.Track6` has no `.olean`).
2. **Bombieri–Stepanov Steps 2–3 — Formalized Core (with Explicit Theorem Hypotheses) vs. Sharpest Remaining Fence (Front 2):**
   - **Formalized in Lean 4 (standard axioms only; explicit theorem hypotheses listed):**
     - Hasse's Theorem on Mathlib's `WeierstrassCurve.Affine.Point` (`|#E(𝔽_p) - (p + 1)| ≤ 2 √p`) for smooth short Weierstrass curves over `ZMod p` (`p ≥ 5`).
     - Pure-abscissa (`α = β = η = 0`) slices of `Track6.HasLangSheafEllipticBound` (`≤ 3 √p`, exact match!) and `Track6.HasLangSheafGenus4Bound` (`≤ 12 √p`, exact match!) for every smooth `PrimeWeierstrassFixedGen` record (supplied by `weierstrassGroupToFixedGen` when a prime-order generator satisfies `p + 1 + 2 √p < 2 n`, as instantiated concretely on `secp256k1`), plus the 2-shift point count `|N_c - p| ≤ 9 √p`.
     - **Bombieri's (1973) Bourbaki auxiliary-function theorem for ARBITRARY genus `g`** (`BombieriCurveRing.bombieri_stepanov_point_bound_any_genus`: Weierstrass non-gap basis, 4-line ultrametric Frobenius linear independence over `R^Q`, and — assuming the two Riemann–Roch dimension lower bounds and Bézout zero-counting hypothesis — auxiliary function `W ≠ 0` and `S.card ≤ Q² + (2g + 1) Q - 1` for all `Q > g² + 3g + 1`).
     - **Concrete genus-1 instantiation of Bombieri (1973)** on `EllipticCoordRing F c_lead a b` (`y² = c_lead (x³ + a x + b)`), proving `|#E(𝔽_{p^{2k}}) - (p^{2k} + 1)| ≤ 3 p^k` directly from the coordinate ring + quadratic twist without `L`-series or cohomology (for prime `p ≥ 5`, `k ≥ 1`, `p^k ≥ 6`, smooth `(a, b)`).
     - **Exact Lang–Frobenius–Trace sequence over `𝔽_{p^m}` (`n ∤ m`)** on Mathlib's `WeierstrassCurve.Affine.Point`, exact Lang fiber count (`n` vs `0`), restricted two-direction bridge to Track 6's `(U_z, B_z)` polynomials (`langPt_bridge_to_langPolyU_and_B`: requires `Y^p ≠ Y` in both directions; forward yields `U_z(Y) = 0` and ordinate formula without proving a `B_z` root exists; reverse additionally requires a `B_z(S) = 0` root and `H(z) ≠ 0`), and Bombieri's Galois-twist cancellation theorem (`galois_twist_upper_to_charSum_and_lower`).
     - **Bombieri–Stepanov Step 3 power-sum root descent on ANY arithmetic progression `m = d₀ k` (`d₀ ≥ 1`)** — BOTH two-sided Cesàro (`norm_le_sqrt_of_power_sum_arithProg_bound`) AND **one-sided Dirichlet simultaneous approximation** (`norm_le_sqrt_of_one_sided_power_sum_bound`, proved purely by `11 × 11` unit-circle box pigeonhole with zero trigonometry!), plus the master assembly `bombieri_stepanov_langSheaf_master_assembly`.
   - **Sharpest Remaining Fence (Explicitly Isolated — NOT Discharged Here):**
     Discharging the remaining twisted cases of `HasLangSheafEllipticBound` (`α ≠ 0` or `η ≠ 0`) and `HasLangSheafGenus4Bound` (`α ≠ 0 ∨ β ≠ 0 ∨ η₁ ≠ 0 ∨ η₂ ≠ 0`) completely inside Lean 4 reduces to supplying ALL explicit inputs of `bombieri_stepanov_langSheaf_master_assembly`:
     1. **Fence 1 (`L`-Function Polynomiality & Degree Bound `D`):** Constructing the Weil/Lang–Artin–Schreier `L`-polynomial `L(T) = ∏_{ω ∈ R} (1 - ω T)` of degree `≤ D` (`D ∈ {3, 4}` for `E1`; `D ∈ {6, 12, 14}` for `G4`) with `S_m = -∑ ω^m` for all `m ≥ 1` (requiring Riemann–Roch for effective divisors / Swan conductor degree count on the Lang + Artin–Schreier cover of `E` and `C_c`).
     2. **Fence 2 (Complete Galois-Twist Family Obligations Across ALL `k ≥ k₀`, Including `n ∣ d₀ k`):** For every `k ≥ k₀` along `m = d₀ k` — explicitly resolving the extension degrees with **`n ∣ d₀ k`**, which occur infinitely often along every progression `d₀ k` and are excluded by `lang_exact_sequence_of_not_dvd` — supplying: (i) concrete `BombieriCurveRing` instances (geometric irreducibility `IsDomain`, degree-1 place at infinity `degInf`, genus-`g` Riemann–Roch lower bounds, and Bézout zero-counting) yielding individual twist upper bounds `N g ≤ (√p)^{2 d₀ k} + C (√p)^{d₀ k}`, (ii) a uniform aggregate lower bound `|ι| ((√p)^{2 d₀ k} - C₀ (√p)^{d₀ k}) ≤ ∑_g N g`, (iii) a unit-modulus zero-sum character (`‖χ g‖ = 1`, `∑_g χ g = 0`), and (iv) the exact normalized Fourier representation `S (d₀ k) = |ι|⁻¹ ∑_g N g · χ g`.

---

## 2. Complete Index of Proved `[ADVANCE]` Theorems

### Section 1: Unconditional Hasse Bound & General Weierstrass Group-Law Bridge (Front 1A)

| Tag | Lean Declaration | Line | Description |
|---|---|---:|---|
| `[ADVANCE]` | `shortWeierstrass_card_eq_sum_quadraticChar` | [L185](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track11.lean#L185) | Exact point count `#W(F) = |F| + 1 + ∑ x, χ(x³ + ax + b)` on Mathlib's `WeierstrassCurve.Affine.Point` over any odd-characteristic finite field `F`. |
| `[ADVANCE]` | `shortWeierstrass_hasse_bound` | [L262](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track11.lean#L262) | **Unconditional Hasse's Theorem:** `|#W(𝔽_p) - (p + 1)| ≤ 2 √p` for every smooth short Weierstrass curve over `ZMod p` (`p ≥ 5`). |
| `[ADVANCE]` | `shortWeierstrass_cofactor_one_of_hasse` | [L317](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track11.lean#L317) | Exact cofactor `h = 1` (`#W(𝔽_p) = n`), full group generation `⟨G⟩ = W(𝔽_p)`, and cubic non-vanishing `∀ x, x³ + ax + b ≠ 0` from `G ≠ 0`, `n • G = 0`, and `p + 1 + 2 √p < 2 n`. |
| `[ADVANCE]` | `shortWeierstrass_shift_fiber_le_four` | [L449](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track11.lean#L449) | **Real Group-Law 4-Element Shift Fiber:** proves `S.card ≤ 4` for ALL `c ≠ 0, d ≠ 0` (covering both chord `x ≠ x_R` and doubling `x = x_R` via `shiftQ4Poly` + `weierstrass_shift_q4_universal`). |
| `[ADVANCE]` | `weierstrassGroupToFixedGen` | [L658](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track11.lean#L658) | General unconditional bridge constructing `PrimeWeierstrassFixedGen p n` with literal `ptX k = affPointX (k • G)`, `ptY k = affPointY (k • G)`. |

### Section 2: Concrete Bitcoin `secp256k1` Cofactor-1 Certificate & Wiring (Front 1B)

| Tag | Lean Declaration | Line | Description |
|---|---|---:|---|
| `[ADVANCE]` | `secp256k1_card_eq_n_and_cofactor_one` | [L830](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track11.lean#L830) | Proves `Nat.card Secp256k1.affCurve.Point = Secp256k1.n`, `AddSubgroup.zmultiples Secp256k1.G = ⊤`, and `∀ x, x³ + 7 ≠ 0` unconditionally (zero `native_decide`). |
| `[ADVANCE]` | `secp256k1_card_eq_n` / `secp256k1_cubic_no_root` / `secp256k1_all_points_unique_smul_G` | [L847](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track11.lean#L847)–[L857](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track11.lean#L857) | Concrete `Fintype.card` (any instance), cubic non-vanishing, and unique discrete-log representation `∃! k : ZMod n, k.val • G = P` for every point on Bitcoin's `secp256k1`. |
| `[ADVANCE]` | `secp256k1FixedGen` | [L877](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track11.lean#L877) | Concrete `PrimeWeierstrassFixedGen Secp256k1.p Secp256k1.n` (`a_c = 0`, `b_c = 7`, `ptX 1 = Gx`, `ptY 1 = Gy`, `ptX k = x(k • G)`, `ptY k = y(k • G)`). |
| `[ADVANCE]` | `secp256k1_concrete_G_weil_transfer_floor` | [L905](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track11.lean#L905) | Concrete-generator instantiation of `FixedGenWeilTransferFloor.secp256k1_fixed_G_weil_transfer_floor` (eliminates the abstract `E` record while retaining its five explicit analytic Weil/Lang-sheaf hypotheses). |

### Section 3: Pure-Abscissa `E1` (`3√p`) & `G4` (`12√p` / `9√p`) Discharge (Front 2A)

| Tag | Lean Declaration | Line | Description |
|---|---|---:|---|
| `[ADVANCE]` | `smooth_shifted_cubic_prod_not_isSquare` | [L1015](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track11.lean#L1015) | For EVERY smooth depressed cubic `H(X) = X³ + aX + b` (`p ≥ 5`, `4a³ + 27b² ≠ 0`, both `a = 0` and `a ≠ 0`) and `c ≠ 0`, `H(X) H(X + c)` is monic of degree `6` and non-square (via explicit Bézout separability). |
| `[ADVANCE]` | `langSheafElliptic_alpha0_eta0_unconditional` | [L1162](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track11.lean#L1162) | Given a smooth `PrimeWeierstrassFixedGen` record, proves exact `≤ 3 √p` discharge of `HasLangSheafEllipticBound` at `α = 0, η = 0, ξ ≠ 0`. |
| `[ADVANCE]` | `langSheafGenus4_alpha0_beta0_eta0_unconditional` | [L1227](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track11.lean#L1227) | Given a smooth `PrimeWeierstrassFixedGen` record, proves exact **`≤ 12 √p`** discharge of `HasLangSheafGenus4Bound` at `α = β = η₁ = η₂ = 0, ξ ≠ 0`. |
| `[ADVANCE]` | `langSheafGenus4_pointCount_unconditional` | [L1313](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track11.lean#L1313) | Given a smooth `PrimeWeierstrassFixedGen` record, proves 2-shift pair count `|N_c - p| ≤ 9 √p`. |
| `[ADVANCE]` | `secp256k1_concrete_pure_abscissa_E1_G4_unconditional` | [L1397](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track11.lean#L1397) | All three pure-abscissa bounds specialized concretely to literal `k • Secp256k1.G` (via `secp256k1FixedGen`, no remaining curve record hypothesis). |

### Section 4: Bombieri (1973) Engine, Concrete Genus-1 Elliptic Coordinate Ring, & Exact Lang–Frobenius–Trace Sequence (Front 2B)

| Tag | Lean Declaration | Line | Description |
|---|---|---:|---|
| `[ADVANCE]` | `BombieriCurveRing.exists_distinct_degInf_basis` | [L1557](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track11.lean#L1557) | Automatic Weierstrass non-gap basis of `L(m)` with strictly distinct pole degrees and `finrank F (L m) = (nonGaps m).card ≤ m + 1`. |
| `[ADVANCE]` | `BombieriCurveRing.bombieri_frob_linIndep` | [L1660](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track11.lean#L1660) | Bombieri's 4-line ultrametric Frobenius linear independence over `R^Q` (`deg u_i < Q`, zero Hasse derivatives). |
| `[ADVANCE]` | `BombieriCurveRing.bombieri_stepanov_point_bound_any_genus` | [L1711](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track11.lean#L1711) | **Bombieri (1973) Theorem for Arbitrary Genus `g`:** assuming the two Riemann–Roch dimension lower bounds and Bézout zero-counting hypothesis, produces nonzero `W ∈ L(Q² + (2g + 1) Q - 1)` vanishing on `S` and proves `S.card ≤ Q² + (2g + 1) Q - 1` for all `Q > g² + 3g + 1`. |
| `[ADVANCE]` | `EllipticCoordRing.ellBombieri_finrank_eq` | [L2368](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track11.lean#L2368) | Exact genus-1 Riemann–Roch dimension `finrank F (L m) = m` for all `m ≥ 1` on `F[X][Y]/(Y² - c_lead(X³ + aX + b))`. |
| `[ADVANCE]` | `EllipticCoordRing.bombieri_twisted_elliptic_affine_le` & `bombieri_elliptic_card_bounds` | [L2447](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track11.lean#L2447), [L2588](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track11.lean#L2588) | Concrete instantiation of Bombieri (1973) on `E` and its quadratic twist `E_d` (`p ≥ 5` prime, `k ≥ 1`, `p^k ≥ 6`, smooth `(a, b)`), proving `|#E(𝔽_{p^{2k}}) - (p^{2k} + 1)| ≤ 3 p^k` directly without `L`-series. |
| `[ADVANCE]` | `frob_fix_iff_mem_zmod` / `ker_langPt_eq_range_baseChange` | [L2704](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track11.lean#L2704), [L2864](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track11.lean#L2864) | Exact Frobenius fixed-field characterization and `ker (Frob_p - id) = W(𝔽_p)` on Mathlib's `WeierstrassCurve.Affine.Point`. |
| `[ADVANCE]` | `lang_exact_sequence_of_not_dvd` | [L3021](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track11.lean#L3021) | Exact Lang–Frobenius–Trace sequence `im(L) = ker(Tr_m)`, surjectivity of `Tr_m` onto `W(𝔽_p)`, and exact Lang fiber cardinality (`n` vs `0`) over every `𝔽_{p^m}` (`n ∤ m`). |
| `[ADVANCE]` | `langPt_bridge_to_langPolyU_and_B` | [L3146](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track11.lean#L3146) | Two-direction bridge between Track 6's `(U_z, B_z)` polynomials and Mathlib's `langPt K Q = Frob_p(Q) - Q` (requires `Y^p ≠ Y` in both directions: forward gives `U_z(Y) = 0` and ordinate formula without proving a `B_z` root exists; reverse requires `U_z(Y) = 0`, a `B_z(S) = 0` root, and `H(z) ≠ 0`). |
| `[ADVANCE]` | `galois_twist_upper_to_charSum_and_lower` | [L3326](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track11.lean#L3326) | Bombieri's Galois-twist cancellation converting one-sided twist upper bounds `N g ≤ M` into both two-sided nontrivial character-sum bounds and one-sided twist lower bounds. |

### Section 5: Bombieri–Stepanov Step 3 Power-Sum Root Descent & Master Assembly (Front 2C)

| Tag | Lean Declaration | Line | Description |
|---|---|---:|---|
| `[ADVANCE]` | `norm_le_sqrt_of_power_sum_arithProg_bound` | [L3371](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track11.lean#L3371) | Two-sided Cesàro power-sum root descent along ANY arithmetic progression `d₀ * k` (`d₀ ≥ 1`): forces `∀ ω ∈ R, ‖ω‖ ≤ √p` and `‖∑ ω‖ ≤ |R| √p` at `m = 1`. |
| `[ADVANCE]` | `norm_le_sqrt_of_one_sided_power_sum_bound` | [L3617](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track11.lean#L3617) | **One-Sided Dirichlet Simultaneous Approximation Descent** (`11 × 11` unit-circle box pigeonhole, zero trigonometry): `(∑ ω^{d₀ k}).re ≤ A (√p)^{d₀ k}` (`k ≥ k₀`) alone forces `∀ ω ∈ R, ‖ω‖ ≤ √p` and `‖∑ ω‖ ≤ |R| √p` at `m = 1`! |
| `[ADVANCE]` | `bombieri_stepanov_langSheaf_master_assembly` | [L3802](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track11.lean#L3802) | End-to-end master assembly isolating Fences 1 & 2 and automatically deducing `‖S 1‖ ≤ D √p` with zero constant loss from `C, C₀, d₀, k₀, |ι|`. |

---

## 3. Verbatim `#print axioms` Audit Output

Captured directly from `cd /home/futurepaul/.t3/projects/rhofloor && lake env lean --stdin < RhoFloor/Frontier/Track11.lean` (exit code `0`, `0` errors, `0` warnings, `<10s` wall time):

```text
'RhoFloor.Frontier.Track11.shortWeierstrass_card_eq_sum_quadraticChar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track11.shortWeierstrass_hasse_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track11.shortWeierstrass_cofactor_one_of_hasse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track11.shortWeierstrass_shift_fiber_le_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track11.weierstrassGroupToFixedGen' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track11.secp256k1_card_eq_n_and_cofactor_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track11.secp256k1_card_eq_n' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track11.secp256k1_cubic_no_root' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track11.secp256k1_all_points_unique_smul_G' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track11.secp256k1FixedGen' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track11.secp256k1_concrete_G_weil_transfer_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track11.smooth_shifted_cubic_prod_not_isSquare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track11.langSheafElliptic_alpha0_eta0_unconditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track11.langSheafGenus4_alpha0_beta0_eta0_unconditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track11.langSheafGenus4_pointCount_unconditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track11.secp256k1_concrete_pure_abscissa_E1_G4_unconditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track11.BombieriCurveRing.exists_distinct_degInf_basis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track11.BombieriCurveRing.bombieri_frob_linIndep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track11.BombieriCurveRing.bombieri_stepanov_point_bound_any_genus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track11.EllipticCoordRing.ellBombieri_finrank_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track11.EllipticCoordRing.bombieri_twisted_elliptic_affine_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track11.EllipticCoordRing.bombieri_elliptic_card_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track11.frob_fix_iff_mem_zmod' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track11.ker_langPt_eq_range_baseChange' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track11.lang_exact_sequence_of_not_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track11.langPt_bridge_to_langPolyU_and_B' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track11.galois_twist_upper_to_charSum_and_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track11.norm_le_sqrt_of_power_sum_arithProg_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track11.norm_le_sqrt_of_one_sided_power_sum_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track11.bombieri_stepanov_langSheaf_master_assembly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
