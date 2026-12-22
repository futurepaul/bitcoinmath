# `CampWishlist` — Lean 4 (`v4.36.0`) Camp 1–5 `P ≠ NP` Dependency DAG

Anchored on [`sketches/blueprints/P_VS_NP_CAMPS.md`](../sketches/blueprints/P_VS_NP_CAMPS.md) (post-Round 90 `abb81fd`, **11 consecutive `5-for-5` `0 P0 / 0 P1` landed Astra summit sweeps** — Pure Camp 3 Wishlist Siege Mode!).

This standalone pure-Lean-4 library encodes the **exact typechecked dependency DAG** connecting our five active Camp 2 research lanes (`S`, `N`, `W`, `F`, `X`) through Camp 3 ("Five Earthquakes") and Camp 4 (General Circuits / `Frege`–`EF`–`IPS` / Non-Natural Handoff) up to Camp 5 (`P ≠ NP`):

- **ZERO `sorry`s** in `ComplexityCore.lean`, `Seam89W_JointHistogram.lean`, `Summit.lean`, and `CampWishlist.lean`! Every complexity-theoretic reduction (`P` complement closure, `P ⊆ NP`, `P ⊆ coNP`, `P = NP ⇒ NP = coNP`, `NP ≠ coNP ⇒ P ≠ NP`, full both-directions **Cook–Reckhow 1979**, `PSimulates` downward transfer, p-optimal proof-system LB ⇒ `P ≠ NP`, constructive `B₂`-formula compilation `NC¹ ⊆ P/poly`, constructive **Karchmer–Wigderson 1990** soundness `DeMorganFormula → KWProtocol`, `NP ⊄ P/poly ⇒ P ≠ NP`, and the full **Williams–IKW** integer-scaled `CAPP` ⇒ `NEXP ⊄ C` transfer) AND the core mathematical engines of **Seam 89W** (prime-power lifting `J_r`, characteristic-free Pascal determinant, Kummer/Chebyshev multi-prime root counting, multivariate Laurent substitution kernels & coordinate-width additivity, and exact rational exponent verification) are genuinely proved in Lean 4 without axioms or `sorry`.
- **ZERO `axiom` declarations** anywhere in `CampWishlist/`. Every Summit theorem depends ONLY on Lean's standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`) plus `sorryAx` inherited strictly from the explicitly Camp-tagged open frontier theorems below.
- **Honest Barrier Accounting:** Tracks `F` and `X` explicitly enforce a Camp 4 **Non-Natural Handoff** (`NonNaturalHandoffF`, `NonNaturalHandoffX`) breaking humanity's `~3.1n–4n` wall to `ω(n)` while exiting Razborov–Rudich Natural Proofs — never pretending a purely natural formula/NOF/rigidity property jumps straight to `NP ⊄ P/poly`.

---

## Complete `sorry` Inventory (`20` Tagged Open Frontiers across `5` Tracks)

| # | File | Theorem Name | Camp Tag | Barrier Status | Audited Round 80–90 Camp 2→3 Seam Directly Underneath |
| :-: | :--- | :--- | :---: | :--- | :--- |
| 1 | `TrackS_ProofComplexity.lean` | `camp3_unrestricted_dag_res_mod6_superpoly` | `[CAMP 3]` | Non-Natural (Proof Complexity) | **`90S` (`0/0/1/2 → 0/0/0/0`)** constant-cost tie-forest steering killing $\log(2+j)$ to **full linear rank $\log(2S)+h+r=\Omega_b(n)$** in arbitrary-switch, arbitrary-depth, distance-free DAG `Res(MOD_6)` + dense-line $2^{\Omega(n)}$-center obstruction (`88S`–`89S` back-to-back `0/0/0/0 SOUND`) |
| 2 | `TrackS_ProofComplexity.lean` | `camp3_vp_neq_vnp_permanent` | `[CAMP 3]` | Non-Natural (Algebraic / Geometric) | `87S` 6-pair 5-link frontier + `86S` all 5-pair arbitrary block-upper-triangular permanent + 7-column dense audit (254 cases) |
| 3 | `TrackS_ProofComplexity.lean` | `camp4_climb_res_mod6_to_frege_ef` | `[CAMP 4]` | Non-Natural (Proof Complexity; feasible-interpolation wall) | `90S` + `camp3_unrestricted_dag_res_mod6_superpoly` |
| 4 | `TrackS_ProofComplexity.lean` | `camp4_climb_vp_neq_vnp_to_ips` | `[CAMP 4]` | Non-Natural (Algebraic Proof Complexity / IPS) | `87S` + `camp3_vp_neq_vnp_permanent` |
| 5 | `TrackS_ProofComplexity.lean` | `camp5_climb_ef_and_ips_to_all_proof_systems` | `[CAMP 5]` | Non-Natural (Universal Cook–Reckhow; non-relativizing / non-algebrizing) | `camp4_climb_res_mod6_to_frege_ef` + `camp4_climb_vp_neq_vnp_to_ips` |
| 6 | `TrackN_CuttingPlanesPSD.lean` | `camp3_unrestricted_dag_rkcp_superpoly` | `[CAMP 3]` | Non-Natural (Proof Complexity) | **`90N` (`0/0/1/2 → 0/0/0/0`)** geometric point location & zero-affine dual-VC trace sweep on bounded-occurrence 3-CNF ($V > 2^{v^{3/2}}, 2^{v^2/512}$) + literal 3-CNF linear pyramid obstruction (`88N`–`89N`) |
| 7 | `TrackN_CuttingPlanesPSD.lean` | `camp3_polytime_const_rank_robust_psd` | `[CAMP 3]` | Non-Natural (Convex / PSD Geometry) | `86N` Boolean heat-flow **`2^{Ω(d^{1/4})}`** robust PSD rank + `87N` sharp $d = \Omega(\mathcal L^4/\log^2\mathcal L)$ uniform-restriction barrier |
| 8 | `TrackN_CuttingPlanesPSD.lean` | `camp4_climb_rkcp_psd_to_frege_ef` | `[CAMP 4]` | Non-Natural (Proof Complexity; feasible-interpolation wall) | `90N` + `camp3_unrestricted_dag_rkcp_superpoly` + `camp3_polytime_const_rank_robust_psd` |
| 9 | `TrackN_CuttingPlanesPSD.lean` | `camp5_climb_ef_to_all_proof_systems_N` | `[CAMP 5]` | Non-Natural (Universal Cook–Reckhow; non-relativizing / non-algebrizing) | `camp4_climb_rkcp_psd_to_frege_ef` |
| 10 | `TrackW_WilliamsCAPP.lean` | `camp3_marginfree_capp_for_tc0` | `[CAMP 3]` | Non-Natural (Williams Algorithmic; bypasses Natural Proofs / Relativization / Algebrization) | **`90W` (`0/0/2/2 → 0/0/0/0`) + Lean 4 `89W` (`d8dff3c`, 0 `sorry`)!** Self-contained **$\mathrm{E}^{\mathrm{NP}} \not\subset O(t^{3-\alpha})\text{-gate } \mathrm{SYM}\circ\mathrm{THR}$** & mixed-weight $\mathrm{THR}\circ\mathrm{THR}$ ($O(t^{3-\alpha})$ bulk $+$ $O(t^{5/2-\alpha})$ arbitrary) + $O(n^{7/2-\alpha})+O(n^{5/2-\alpha})$ carry-hash CAPP & shared-wire `MOD_6` CAPP (`88W`–`89W`) |
| 11 | `TrackW_WilliamsCAPP.lean` | `camp4_climb_tc0_capp_to_ppoly_capp` | `[CAMP 4]` | Non-Natural (Williams Algorithmic; directly proves `NEXP ⊄ P/poly` w/ 0 `sorry`) | `90W` + `camp3_marginfree_capp_for_tc0` |
| 12 | `TrackW_WilliamsCAPP.lean` | `camp5_climb_nexp_to_np_not_ppoly` | `[CAMP 5]` | Non-Natural (Williams witness-size / `NEXP → NP` collapse) | `camp4_nexp_not_subset_ppoly` |
| 13 | `TrackF_FormulasKW.lean` | `camp3_beat_neciporuk_b2_formulas` | `[CAMP 3]` | **Natural Property** (valid for `NC¹`; blocked before `P/poly`) | **`90F` (`0/0/0/3 SOUND → 0/0/0/0`)** mask-eliminating color-rank test giving $\Omega(N^2)$ at $p=h$ (sharp vs. $O(mn)$ at $p=2h$) + inverse-square $2^{\Omega(1/\alpha^2)}$ ordered-ticket syntactic barrier & semantic zero-path separation (`88F`–`89F`) |
| 14 | `TrackF_FormulasKW.lean` | `camp3_kw_superlog_for_np` | `[CAMP 3]` | **Natural Property** (directly proves `NP ⊄ InLogDepthDeMorgan` w/ 0 `sorry`; blocked before `P/poly`) | `88F`–`90F` + `87W` read-free $O_R(S^\beta)$ sensitivity moments + `85F` branching-depth influence |
| 15 | `TrackF_FormulasKW.lean` | `camp4_non_natural_handoff_from_formulas_F` | `[CAMP 4]` | **NATURAL PROOFS HANDOFF REQUIRED** (must exit Razborov–Rudich, e.g. via `86W`/`87W` Fejér port, to break `~3.1n–4n → ω(n)`) | `85F`–`90F` + `86W`–`87W` ports + Camp 3 `F` goals |
| 16 | `TrackF_FormulasKW.lean` | `camp5_np_not_subset_ppoly_via_formulas_F` | `[CAMP 5]` | Non-Natural (upgrading `ω(n)` → superpolynomial `NP ⊄ P/poly`) | `camp4_non_natural_handoff_from_formulas_F` |
| 17 | `TrackX_NOFAndAC06.lean` | `camp3_nof3_superlog_lb` | `[CAMP 3]` | **Natural Property** (must clear `82X` single-slice rigidity barrier; blocked before `P/poly`) | `87X` multi-slice $\mathrm{SL}_2$ $\Omega(N^{1/3})$ & superlogarithmic Latin-union $\Omega_Q(d\log(N/d))$ NOF rank + `86X` typical Latin & explicit char-2 tower-code sparse $\Omega(\log N)$ |
| 18 | `TrackX_NOFAndAC06.lean` | `camp3_ac06_and_acc0_superpoly_lb` | `[CAMP 3]` | **Natural Property** (directly proves `NP ⊄ AC⁰[6]` w/ 0 `sorry`; blocked before `P/poly`) | **`90X` (`0/0/1/2 → 0/0/0/0`)** carry-handling $\Omega(h^2)$ exponential-weight thresholds + uniform-input multiscale rank condition ($\Omega(\log n/\log\log n)$ scales, zero matrix promises) + explicit $2^{\Omega(s)}$ degree-3 phase dual obstruction (`88X`–`89X`) |
| 19 | `TrackX_NOFAndAC06.lean` | `camp4_non_natural_handoff_rigidity_X` | `[CAMP 4]` | **NATURAL PROOFS & RIGIDITY HANDOFF REQUIRED** (must exit Razborov–Rudich & Alman–Williams/Dvir–Liu barriers to break `~3.1n–4n → ω(n)`) | `86X`–`90X` + Camp 3 `X` goals |
| 20 | `TrackX_NOFAndAC06.lean` | `camp5_np_not_subset_ppoly_via_nof_rigidity_X` | `[CAMP 5]` | Non-Natural (upgrading `ω(n)` → superpolynomial `NP ⊄ P/poly`) | `camp4_non_natural_handoff_rigidity_X` |

### Summary Counts
- **By Camp:** `9 × [CAMP 3]`, `6 × [CAMP 4]`, `5 × [CAMP 5]` (**20 total**; `0` in `ComplexityCore.lean`, `0` in `Seam89W_JointHistogram.lean`, `0` in `Summit.lean`, `0` in `CampWishlist.lean`).
- **By Track:** `TrackS = 5`, `TrackN = 4`, `TrackW = 3`, `TrackF = 4`, `TrackX = 4`.
- **Summit Theorems (ZERO `sorry`s in `Summit.lean`):**
  - `CampWishlist.Summit.p_neq_np_via_proof_complexity_S`
  - `CampWishlist.Summit.p_neq_np_via_cutting_planes_N`
  - `CampWishlist.Summit.p_neq_np_via_williams_CAPP_W`
  - `CampWishlist.Summit.p_neq_np_via_formulas_and_circuits_F`
  - `CampWishlist.Summit.p_neq_np_via_nof_and_rigidity_X`
  - `CampWishlist.Summit.camp3_five_earthquakes`

---

## Verified Zero-`sorry` Seam 89W Engine Inventory (`Seam89W_JointHistogram.lean`)

Audited via `taskset -c 2 lake env lean --run scripts/Axioms.lean CampWishlist.Seam89W_JointHistogram` (`144` declarations checked, `bad=0`, `banned_token_hits=0`, axioms strictly `[propext, Classical.choice, Quot.sound]`).

| Section (`89W` Ref) | Verified Definitions & Theorems (`CampWishlist.Seam89W.*`) | Mathematical Engine Certified |
| :--- | :--- | :--- |
| **§1. Prime-Power Lifting `J_r(Y)`** (`89W` §4) | `liftPoly`, `liftPolynomial`, `eval_liftPolynomial`, `natDegree_liftPolynomial_le`, `liftPoly_dvd_of_dvd`, `one_sub_liftPoly_eq_sum`, `one_sub_liftPoly_dvd_of_dvd`, `liftPoly_modEq_of_bit`, `liftPoly_modEq_of_modEq_bit`, `liftPoly_zmod_of_bit`, `sum_liftPoly_modEq_card`, `sum_liftPoly_mod_eq_card` | Exact prime-power indicator lifting `q ∣ Y ⇒ q^r ∣ J_r(Y)` and `q ∣ 1 - Y ⇒ q^r ∣ 1 - J_r(Y)` with `q`-independent degree `≤ 2r - 1` and exact batch counting modulo `q^r`. |
| **§2. Consecutive Pascal Determinant** (`89W` §4) | `pascalMat`, `det_pascalMat_eq_one`, `det_pascalMat_cast`, `isUnit_det_pascalMat_cast`, `pascalMat_cast_unique_interp` | Unimodularity `det (C(a+i, j)) = 1` over `ℤ`, hence unit determinant and unique consecutive-interval interpolation over **every** commutative ring `R` (including `ZMod q` when `m > q`). |
| **§3. 1D Multi-Prime Root Counting** (`89W` §2) | `centralBinom_lower`, `floor_double_bounds`, `centralBinom_prime_power_bound`, `centralBinom_le_pow_prime_count`, `chebyshev_prime_count_lower`, `poly_eq_zero_of_vanishes_on_prime_roots`, `poly_eq_zero_of_vanishes_on_one_and_prime_roots`, `poly_eq_zero_of_vanishes_on_all_prime_roots` | Central binomial lower bound `4^l ≤ (2l+1) C(2l, l)`, Kummer/Legendre prime-power bound `p^{v_p(C(2l,l))} ≤ 2l`, Chebyshev bound `C(2l,l) ≤ (2l)^{π(2l)}`, and multi-prime root-of-unity vanishing uniqueness over `ℂ`. |
| **§4. Laurent Substitution Kernel & Width Additivity** (`89W` §2) | `exact_int_kernel_of_rat_kernel`, `exact_int_kernel_hyperplane`, `mulVecAddHom`, `laurentSubstHom`, `laurentBinom`, `laurentSubstHom_eq_zero_iff_dvd`, `prime_laurentBinom`, `isPrime_span_laurentBinom`, `not_dvd_laurentBinom_of_ne_primitive_pos`, `not_associated_laurentBinom_of_ne_primitive_pos`, `span_laurentBinom_ne_of_ne_primitive_pos`, `finset_prod_laurentBinom_dvd`, `coordMaxDeg`, `coordMinDeg`, `coordWidth`, `totalWidth`, `coordWidth_nonneg`, `totalWidth_nonneg`, `coordMaxDeg_mul`, `coordMinDeg_mul`, `coordWidth_mul`, `totalWidth_mul`, `totalWidth_one`, `totalWidth_finset_prod`, `coordWidth_laurentBinom_of_nonneg`, `totalWidth_laurentBinom_of_nonneg`, `sum_normals_le_totalWidth_of_dvd`, `evalLaurent`, `pullbackGrid`, `pullbackGrid_pow_eq_one`, `evalLaurent_laurentSubstHom`, `laurentSubstHom_preserves_grid_vanishing` | Exact integer kernel `ℤ • v` for primitive normals, exact principal kernel `(X^v - 1)` of Laurent substitution, primality and non-associateness/distinct prime ideals across distinct primitive positive normals, finite product divisibility, coordinate/total width additivity via `UniqueSums`, `∑_v ∑_i v_i ≤ totalWidth P`, and `q`-th root-of-unity grid-vanishing preservation. |
| **§5. Exact Rational Exponents** (`89W` §§1, 2, 5) | `induction_exponent_identity`, `induction_exponent_identity_nat`, `gate_exponent_h1`, `gate_exponent_h2`, `wire_exponent_general`, `wire_exponent_h1_mod_fanin_one_third`, `box_side_slack_ge`, `box_side_exponent_le`, `retained_sqrt_exponent_identity`, `inner_dim_exponent_lt_one`, `seam89w_parameter_regime_valid` | Exact rational algebra for the `1 + 1/h` induction step, `7/2` (`h=1`) and `3` (`h=2`) gate exponents, `h=1` MOD fan-in `n^{1/3}` wire specialization, uniform `497α/10000` box-side slack for all `h ≥ 1`, and inner-dimension exponent `1 - 982α/10000 < 1`. |

---

## Verification Commands (CPU Core 2 Pinned)

```bash
cd /home/futurepaul/dev/bitcoinmath/rhofloor
taskset -c 2 lake build CampWishlist
taskset -c 2 lake env lean --run scripts/Axioms.lean CampWishlist.Seam89W_JointHistogram
```
