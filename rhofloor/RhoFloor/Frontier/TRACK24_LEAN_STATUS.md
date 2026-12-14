# Track 24 Lean 4 Formalization Status

- **File:** [`Track24.lean`](./Track24.lean) (34,031 lines)
- **Status:** **100% UNCONDITIONAL — BOTH Stage 1 (Genus-4 `L`-Polynomiality `deg ≤ 14 / 12 / 6`) AND Stage 2 (Double-Lang + Artin–Schreier Function-Field Bombieri–Stepanov Engine) CLOSED!**
- **Imports:** `Mathlib`, `RhoFloor.FixedGenWeilTransferFloor` (prebuilt core library providing `Secp256k1`, `PrimeWeierstrassFixedGen`, and `HasCcCosYWeilBound`; zero imports of unbuilt frontier tracks).
- **Hygiene & Options:** Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `unsafe`, zero `@[extern]`, zero `maxHeartbeats` overrides; zero compiler errors, zero compiler warnings. File-level options at L43–L46: `autoImplicit false`, `relaxedAutoImplicit false`, `maxRecDepth 65536`, and `linter.concreteInstances false`.
- **Downstream `Track6` / `FixedGenWeilTransferFloor` Discharges:**
  - `secp256k1_full_G4_unconditional` unconditionally proves `HasLangSheafGenus4Bound secp256k1FixedGen` (signature character-for-character identical to `RhoFloor/Frontier/Track6.lean` L96–107 `HasLangSheafGenus4Bound`), wired directly to Satoshi's literal `Secp256k1.G`.
  - `secp256k1_direct_G4_sharp_weil` states the same `14 √p / 12 √p / 6 √p + 2` sharp Weil bound directly on `k • Secp256k1.G` with zero wrapper records.
  - `secp256k1_hasCcCosYWeilBound_unconditional` unconditionally proves `secp256k1FixedGen.HasCcCosYWeilBound (7 / 2)` (via the universal bridge `hasCcCosYWeilBound_of_hasLangSheafGenus4Bound`, sharpening the earlier `12` constant by `24 / 7 ≈ 3.43×`).
- **Palomar 10,000-line split note:** Because `Track24.lean` builds the entire self-contained function-field Bombieri–Stepanov engine, repartition Riemann–Roch, Tate residue theorem, Stage 1 genus-4 $L$-polynomiality, Stage 2 double-Lang/Artin–Schreier Galois & recursive $T$-adic Frobenius contraction in $K[[T]]$, and concrete Bitcoin `secp256k1` wiring in one standalone frontier module (34,031 lines), it splits cleanly for main-tree integration into five acyclic modules strictly under 8,600 lines each (note: splitting at L28,088/L28,089 requires removing `private` from `twoShiftBaseChange_f_eq` at L27,637, or moving it across the boundary, as it is referenced at L32,081 and L32,217):
  1. `Track24Engine.lean` (lines 1–7,962, ~7,962 lines): Sections 1, 2, 3A–3C (abstract Bombieri–Stepanov, universal function-field product formula & point bound, repartition RR, closed-point Euler product & Newton identities).
  2. `Track24Curves.lean` (lines 7,963–14,278, ~6,316 lines): Sections 3C-2 & 3D (smooth elliptic $g = 1$ RR, all-$m$ exact Lang sequence, smooth genus-4 2-shift curve `TwoShiftRing`, `g = 4` RR, exact infinite places $\infty_\pm$).
  3. `Track24Stage1.lean` (lines 14,279–19,580, ~5,302 lines): Section 4 (characteristic-$p$ Tate matrix residue theorem, exact residue formula on $C_c$, Abel–Jacobi projections $\Pi_1, \Pi_2$, complete Stage 1 $L$-polynomiality `deg ≤ 14, 12, 6`).
  4. `Track24Stage2Galois.lean` (lines 19,581–28,088, ~8,508 lines): Sections 5A–5C ($|C_c(K)| \ge Q^2 - 135 Q$, exact double-count identities, single-Lang Galois theory, double-Lang $F_X$ & Artin–Schreier $F_Y$ irreducibility & untwisting, uniform $\overline{\mathbb{F}}_p$ pole clearing; expose `twoShiftBaseChange_f_eq` at L27,637 for module 5).
  5. `Track24Stage2AndMain.lean` (lines 28,089–34,031, ~5,943 lines): Sections 5D & 6 (uniform denominator clearing, duplication bad-tuple bound, recursive $T$-adic Frobenius contraction in $K[[T]]$, Stage 2 upper bounds, master `G4` assembly, and literal `secp256k1` discharges).

---

## 1-to-1 Status & Axiom Audit Table (49 Audited Public Declarations)

Every declaration below was directly audited via single-threaded `(cat RhoFloor/Frontier/Track24.lean; ...) | taskset -c 2 env LEAN_NUM_THREADS=1 lake env lean --stdin` (exit code `0`, 0 errors, 0 warnings).

| # | Declaration | Section / Role | Exact Axioms | Status |
|---|---|---|---|---|
| 1 | [`multiPole_bombieri_point_bound`](./Track24.lean#L369) | Sec 1: Abstract Multi-Pole Bombieri–Stepanov point bound (`MultiPoleVal`) | `[propext, Classical.choice, Quot.sound]` | Verified |
| 2 | [`galois_twist_upper_to_charSum_and_lower`](./Track24.lean#L569) | Sec 1: Galois-twist upper-bound to character-sum cancellation | `[propext, Classical.choice, Quot.sound]` | Verified |
| 3 | [`norm_le_sqrt_of_power_sum_arithProg_bound`](./Track24.lean#L598) | Sec 1: Power-sum root descent along arithmetic progression to $\|\omega\| \le \sqrt{p}$ | `[propext, Classical.choice, Quot.sound]` | Verified |
| 4 | [`bombieri_stepanov_langSheaf_master_assembly`](./Track24.lean#L757) | Sec 1: Master Stage 1 + Stage 2 root-descent assembly | `[propext, Classical.choice, Quot.sound]` | Verified |
| 5 | [`additive_hilbert90_all_m`](./Track24.lean#L987) | Sec 1: Finite-field additive Hilbert 90 ($\ker(\mathrm{Tr}) = \mathrm{im}(\wp)$) | `[propext, Classical.choice, Quot.sound]` | Verified |
| 6 | [`product_formula_integral`](./Track24.lean#L2066) | Sec 2: Universal function-field product formula ($\sum v(f)\deg v = 0$) | `[propext, Classical.choice, Quot.sound]` | Verified |
| 7 | [`poleSpace_baseChange_finrank_eq`](./Track24.lean#L4110) | Sec 2: Galois-trace integral-closure base change $\dim_K L_F(MD_\infty) = \dim_L L_{F_L}(MD_\infty)$ | `[propext, Classical.choice, Quot.sound]` | Verified |
| 8 | [`functionField_bombieri_point_bound`](./Track24.lean#L4372) | Sec 2: Universal function-field Bombieri–Stepanov point bound ($\le Q^2 + (2g_0+2d+3)Q$, $g_0 = d M_0 + 1$) | `[propext, Classical.choice, Quot.sound]` | Verified |
| 9 | [`CurveValData.repartition_riemann_roch_vanishing`](./Track24.lean#L5309) | Sec 3A: Abstract Repartition Riemann–Roch vanishing ($\deg D > 2g-2$) | `[propext, Classical.choice, Quot.sound]` | Verified |
| 10 | [`curveValDataOfDedekind_rr_vanishing`](./Track24.lean#L6372) | Sec 3B: Universal `CurveValData` RR vanishing from any Dedekind pair $(S_{\mathrm{fin}}, S_{\mathrm{inf}})$ | `[propext, Classical.choice, Quot.sound]` | Verified |
| 11 | [`dedekind_euler_newton_rec`](./Track24.lean#L7246) | Sec 3C: Affine Dedekind closed-point Euler product Newton recurrence | `[propext, Classical.choice, Quot.sound]` | Verified |
| 12 | [`dedekind_proj2_euler_newton_rec`](./Track24.lean#L7335) | Sec 3C: Projective (2 rational $\infty$-places) Euler product Newton recurrence | `[propext, Classical.choice, Quot.sound]` | Verified |
| 13 | [`exists_roots_of_newton_rec`](./Track24.lean#L7453) | Sec 3C: Reciprocal root multiset extraction from terminating Newton recurrence | `[propext, Classical.choice, Quot.sound]` | Verified |
| 14 | [`smooth_elliptic_dedekind_and_rr`](./Track24.lean#L9094) | Sec 3C-2: Smooth elliptic curve Dedekind coordinate ring & $g = 1$ RR | `[propext, Classical.choice, Quot.sound]` | Verified |
| 15 | [`lang_exact_sequence_all_smooth_all_m`](./Track24.lean#L11527) | Sec 3C-2: All-$m$ exact Lang sequence on all smooth elliptic curves $E/\mathbb{F}_p$ | `[propext, Classical.choice, Quot.sound]` | Verified |
| 16 | [`TwoShiftRing.twoShift_dedekind_and_rr`](./Track24.lean#L12986) | Sec 3D: Smooth 2-shift curve `TwoShiftRing` Dedekind property & $g = 4$ RR | `[propext, Classical.choice, Quot.sound]` | Verified |
| 17 | [`TwoShiftRing.twoShift_exact_infPlaces`](./Track24.lean#L14096) | Sec 3D: Exact characterization of the two rational infinite places $\infty_+, \infty_-$ on $C_c$ | `[propext, Classical.choice, Quot.sound]` | Verified |
| 18 | [`tate_matrix_residue_theorem`](./Track24.lean#L15318) | Sec 4B: Characteristic-$p$ Tate matrix commutator / change-of-variables residue theorem | `[propext, Classical.choice, Quot.sound]` | Verified |
| 19 | [`twoShift_residue_formula_field`](./Track24.lean#L15989) | Sec 4B: Exact global residue formula $\sum v(g)\mathrm{Tr}(f) = -\mathrm{Res}_{\infty_+}-\mathrm{Res}_{\infty_-}$ on $C_c$ | `[propext, Classical.choice, Quot.sound]` | Verified |
| 20 | [`twoShift_exists_deg2_witness_div`](./Track24.lean#L17241) | Sec 4C: Explicit degree-$2$ witness divisor for nontrivial pure-Lang character shift | `[propext, Classical.choice, Quot.sound]` | Verified |
| 21 | [`twoShift_stage1_additive_vanishing`](./Track24.lean#L18815) | Sec 4D: Stage 1 additive vanishing ($c_d = 0$ for $d \ge 15$ or $d \ge 13$) | `[propext, Classical.choice, Quot.sound]` | Verified |
| 22 | [`twoShift_stage1_pure_lang_vanishing`](./Track24.lean#L19048) | Sec 4D: Stage 1 pure-Lang projective vanishing ($c_d^{\mathrm{proj}} = 0$ for $d \ge 7$) | `[propext, Classical.choice, Quot.sound]` | Verified |
| 23 | [`twoShift_stage1_roots_all_cases`](./Track24.lean#L19442) | Sec 4D: **Stage 1 Closure:** Reciprocal roots $\|R\| \le 14 / 12 / 6$ across ALL slices | `[propext, Classical.choice, Quot.sound]` | Verified |
| 24 | [`twoShift_pointCharSum_eq_triple_sum`](./Track24.lean#L19502) | Sec 4D: Identification of Dedekind closed-point sum with $C_c(K_m)$ triple sum | `[propext, Classical.choice, Quot.sound]` | Verified |
| 25 | [`twoShift_card_lower_bound`](./Track24.lean#L19945) | Sec 5A: Uniform lower bound $\|C_{c,\mathrm{aff}}(K)\| \ge Q^2 - 135 Q$ ($Q \ge 856$) | `[propext, Classical.choice, Quot.sound]` | Verified |
| 26 | [`twoShift_double_count_additive`](./Track24.lean#L20221) | Sec 5A: Exact $(n^2 p)$-fold double-Lang + Artin–Schreier Fourier double-count identity | `[propext, Classical.choice, Quot.sound]` | Verified |
| 27 | [`twoShift_double_count_pure_lang`](./Track24.lean#L20485) | Sec 5A: Exact $n^2$-fold pure double-Lang Fourier double-count identity | `[propext, Classical.choice, Quot.sound]` | Verified |
| 28 | [`elliptic_finrank_lang_eq_card`](./Track24.lean#L23677) | Sec 5B: Exact single-Lang extension degree $[F(E_K) : \Phi_0(F(E_K))] = n$ | `[propext, Classical.choice, Quot.sound]` | Verified |
| 29 | [`exists_lang_primitive_poly`](./Track24.lean#L24092) | Sec 5B: Uniform separable degree-$n$ Lang primitive polynomial $P_{\mathrm{lang}}$ | `[propext, Classical.choice, Quot.sound]` | Verified |
| 30 | [`twoShift_doubleLang_untwisted_irred`](./Track24.lean#L25877) | Sec 5B: Geometric irreducibility of untwisted double-Lang cover $F_X$ (odd $n$) | `[propext, Classical.choice, Quot.sound]` | Verified |
| 31 | [`twoShift_doubleLang_twisted_equiv_and_field`](./Track24.lean#L26062) | Sec 5B: Geometric untwisting $F_X(P_{01}, P_{02}) \simeq_{F_c(\overline{K})} F_{X,0}$ & irreducibility | `[propext, Classical.choice, Quot.sound]` | Verified |
| 32 | [`twoShift_doubleLang_AS_irred_and_untwist`](./Track24.lean#L27687) | Sec 5C: Geometric Artin–Schreier irreducibility & untwisting $F_Y \simeq_{F_c(\overline{K})} F_{Y,0}$ | `[propext, Classical.choice, Quot.sound]` | Verified |
| 33 | [`ps_elliptic_lang_lift`](./Track24.lean#L28957) | Sec 5D: Purely algebraic recursive $T$-adic Frobenius contraction in $K[[T]]$ for elliptic Lang map | `[propext, Classical.choice, Quot.sound]` | Verified |
| 34 | [`ps_artinSchreier_lift`](./Track24.lean#L29117) | Sec 5D: Purely algebraic recursive $T$-adic Frobenius contraction in $K[[T]]$ for Artin–Schreier map | `[propext, Classical.choice, Quot.sound]` | Verified |
| 35 | [`twoShift_doubleLang_pure_stage2_upper`](./Track24.lean#L31777) | Sec 5D: **Stage 2 Pure-Lang Closure:** Uniform upper bound $N_0 \le Q^2 + C_{FX} Q$ | `[propext, Classical.choice, Quot.sound]` | Verified |
| 36 | [`twoShift_doubleLang_AS_stage2_upper`](./Track24.lean#L32784) | Sec 5D: **Stage 2 Additive Closure:** Uniform upper bound $N \le Q^2 + C_{FY} Q$ | `[propext, Classical.choice, Quot.sound]` | Verified |
| 37 | [`smooth_elliptic_full_G4_sharp_weil_all_m`](./Track24.lean#L32881) | Sec 6A: **Headline:** Universal all-$m$ sharp `G4` Weil bounds ($\le 14 / 12 / 6 \cdot p^{m/2}$) | `[propext, Classical.choice, Quot.sound]` | Verified |
| 38 | [`smooth_elliptic_full_G4_sharp_weil`](./Track24.lean#L33019) | Sec 6A: **Headline:** Universal concrete $\mathbb{F}_p$ sharp `G4` Weil bounds ($\le 14\sqrt{p} / 12\sqrt{p} / 6\sqrt{p}+2$) | `[propext, Classical.choice, Quot.sound]` | Verified |
| 39 | [`shortWeierstrass_primeOrder_full_G4_unconditional`](./Track24.lean#L33214) | Sec 6B: **Headline:** Prime-order scalar-multiple double-sum full `G4` Weil bound | `[propext, Classical.choice, Quot.sound]` | Verified |
| 40 | [`weierstrass_j0_shift_bezout_universal`](./Track24.lean#L33391) | Sec 6C: Universal $j = 0$ resultant identity $c(c^6 + 27b^2) \in (x^3+b, (x+c)^3+b)$ | `[propext, Quot.sound]` | Verified |
| 41 | [`secp256k1_neg1323_not_cube`](./Track24.lean#L33400) | Sec 6C: Kernel-verified $(-1323)^{(p-1)/3} \not\equiv 1 \pmod p$ & $c^6 + 27\cdot 7^2 \neq 0$ | `[propext, Classical.choice, Quot.sound]` | Verified |
| 42 | [`secp256k1_2shift_squarefree`](./Track24.lean#L33435) | Sec 6C: Global squarefreeness of $(X^3+7)((X+c)^3+7)$ on `secp256k1` for ALL $c \neq 0$ | `[propext, Classical.choice, Quot.sound]` | Verified |
| 43 | [`secp256k1_card_eq_n_and_cofactor_one`](./Track24.lean#L33504) | Sec 6C: Unconditional $\|E(\mathbb{F}_p)\| = n$ & cofactor-1 certification on `secp256k1` | `[propext, Classical.choice, Quot.sound]` | Verified |
| 44 | [`shortWeierstrassFixedGen`](./Track24.lean#L33624) | Sec 6C: Canonical `PrimeWeierstrassFixedGen` constructor for cofactor-1 curves | `[propext, Classical.choice, Quot.sound]` | Verified |
| 45 | [`secp256k1FixedGen`](./Track24.lean#L33878) | Sec 6C: Concrete `PrimeWeierstrassFixedGen Secp256k1.p Secp256k1.n` wired to `Secp256k1.G` | `[propext, Classical.choice, Quot.sound]` | Verified |
| 46 | [`secp256k1_full_G4_unconditional`](./Track24.lean#L33895) | Sec 6C: **MAIN THEOREM:** Unconditional `HasLangSheafGenus4Bound secp256k1FixedGen` | `[propext, Classical.choice, Quot.sound]` | Verified |
| 47 | [`secp256k1_direct_G4_sharp_weil`](./Track24.lean#L33909) | Sec 6C: **MAIN THEOREM:** Coordinate-free direct `G4` bound on literal `k • Secp256k1.G` | `[propext, Classical.choice, Quot.sound]` | Verified |
| 48 | [`hasCcCosYWeilBound_of_hasLangSheafGenus4Bound`](./Track24.lean#L33925) | Sec 6C: Universal bridge `HasLangSheafGenus4Bound E → E.HasCcCosYWeilBound (7 / 2)` | `[propext, Classical.choice, Quot.sound]` | Verified |
| 49 | [`secp256k1_hasCcCosYWeilBound_unconditional`](./Track24.lean#L34025) | Sec 6C: **MAIN THEOREM:** Unconditional `secp256k1FixedGen.HasCcCosYWeilBound (7 / 2)` | `[propext, Classical.choice, Quot.sound]` | Verified |

---

## Verbatim Verification Logs

### 1. Single-Threaded File Check (`taskset -c 2 env LEAN_NUM_THREADS=1 lake env lean RhoFloor/Frontier/Track24.lean`)
- **Exit code:** `0` (`11m30s`, 0 errors, 0 warnings; 3 benign `Try this: ring_nf` / `abel_nf` info suggestions only).

### 2. Hygiene Audit (`grep -niE 'sorry|admit|axiom |native_decide|unsafe|implemented_by|extern |maxHeartbeats' RhoFloor/Frontier/Track24.lean`)
- **Result:** **ZERO matches** (including comments and docstrings; `set_option maxRecDepth 65536` and `set_option linter.concreteInstances false` at L45–L46 are explicitly disclosed above).

### 3. Mandatory `--stdin` Axiom Audit (`(cat RhoFloor/Frontier/Track24.lean; ...) | taskset -c 2 env LEAN_NUM_THREADS=1 lake env lean --stdin`)
- **Exit code:** `0` (`10m53s`, 0 errors, 0 warnings).
- **Verbatim output (all 49 audited public declarations):**
```text
'RhoFloor.Frontier.Track24.multiPole_bombieri_point_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track24.galois_twist_upper_to_charSum_and_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track24.norm_le_sqrt_of_power_sum_arithProg_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track24.bombieri_stepanov_langSheaf_master_assembly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track24.additive_hilbert90_all_m' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track24.product_formula_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track24.poleSpace_baseChange_finrank_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track24.functionField_bombieri_point_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track24.CurveValData.repartition_riemann_roch_vanishing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track24.curveValDataOfDedekind_rr_vanishing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track24.dedekind_euler_newton_rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track24.dedekind_proj2_euler_newton_rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track24.exists_roots_of_newton_rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track24.smooth_elliptic_dedekind_and_rr' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track24.lang_exact_sequence_all_smooth_all_m' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track24.TwoShiftRing.twoShift_dedekind_and_rr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track24.TwoShiftRing.twoShift_exact_infPlaces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track24.tate_matrix_residue_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track24.twoShift_residue_formula_field' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track24.twoShift_exists_deg2_witness_div' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track24.twoShift_stage1_additive_vanishing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track24.twoShift_stage1_pure_lang_vanishing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track24.twoShift_stage1_roots_all_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track24.twoShift_pointCharSum_eq_triple_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track24.twoShift_card_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track24.twoShift_double_count_additive' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track24.twoShift_double_count_pure_lang' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track24.elliptic_finrank_lang_eq_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track24.exists_lang_primitive_poly' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track24.twoShift_doubleLang_untwisted_irred' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track24.twoShift_doubleLang_twisted_equiv_and_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track24.twoShift_doubleLang_AS_irred_and_untwist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track24.ps_elliptic_lang_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track24.ps_artinSchreier_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track24.twoShift_doubleLang_pure_stage2_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track24.twoShift_doubleLang_AS_stage2_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track24.smooth_elliptic_full_G4_sharp_weil_all_m' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track24.smooth_elliptic_full_G4_sharp_weil' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track24.shortWeierstrass_primeOrder_full_G4_unconditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track24.weierstrass_j0_shift_bezout_universal' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track24.secp256k1_neg1323_not_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track24.secp256k1_2shift_squarefree' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track24.secp256k1_card_eq_n_and_cofactor_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track24.shortWeierstrassFixedGen' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track24.secp256k1FixedGen' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track24.secp256k1_full_G4_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track24.secp256k1_direct_G4_sharp_weil' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track24.hasCcCosYWeilBound_of_hasLangSheafGenus4Bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track24.secp256k1_hasCcCosYWeilBound_unconditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### 4. Python Computational Verification (`taskset -c 2 python3 -W error -B sketches/frontier_tracks/track24_unconditional_g4_weil/verify_track24.py`)
- **Exit code:** `0` (`~8.4s`, 0 errors, 0 warnings; all 6 suites passed: `G4` bounds across 6 curves over $p \in \{5, 7, 11, 13, 19\}$ — exhaustive for $p \le 7$, sampled grid for $p \in \{11, 13, 19\}$ including noncyclic $\mathbb{Z}/6 \times \mathbb{Z}/2$ at $p=19$ with 3 shared-root shifts; non-vacuous $m=4$ ($\mathbb{F}_{625}$) check with $|C_1(\mathbb{F}_{625})| = 740 > 350$ and phase-stripped negative control rejected; exact $\mathbb{Q}[\zeta_9]$ Newton recurrence through $m=7$ confirming $c_7 = 0$ for 80/80 nontrivial pure-Lang pairs WITH $+2$ and $c_7 \neq 0$ for 80/80 WITHOUT $+2$; exact Lang sequence ($m=1,2,3$) & integer fiber-by-fiber double-count over $\mathbb{F}_{5^2}$ with exact 405-twist histogram `{0: 381, 405: 12, 810: 12}`; exact monomial RR counts for reduced $D_\infty$ ($0 \le m \le 14$) and $x$-pullback ($3 \le M \le 14$: $4M - 3$) plus $\mathbb{P}^1$-trace residue identity on $p=7$; exact pole orders $(m_+, m_-)$ over $p \in \{5, 7, 11\}$; and `secp256k1` cubic non-residuosity, Hasse margins, and 64-base Miller–Rabin check with composite negative control $n + 2$ rejected).
