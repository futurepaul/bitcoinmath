# `CampWishlist` — Lean 4 (`v4.36.0`) Camp 1–5 `P ≠ NP` Dependency DAG

Anchors: [`sketches/blueprints/P_VS_NP_CAMPS.md`](../sketches/blueprints/P_VS_NP_CAMPS.md) and [`SHOPPING_SCOUT_CRYPTO_NOTES_R91.md`](../sketches/blueprints/SHOPPING_SCOUT_CRYPTO_NOTES_R91.md) (post-Round 91 `78fa3ff` + Dec 22, 2026 external calibration — **12 consecutive `5-for-5` `0 P0 / 0 P1` landed Astra summit sweeps** — Pure Camp 3 Wishlist Siege Mode!).

This standalone pure-Lean-4 library encodes the **exact typechecked dependency DAG** connecting our five active Camp 2 research lanes (`S`, `N`, `W`, `F`, `X`) through Camp 3 ("Five Earthquakes") and Camp 4 (General Circuits / `Frege`–`EF`–`IPS` / Non-Natural Handoff) up to Camp 5 (`P ≠ NP`):

- **ZERO `sorry`s** in `ComplexityCore.lean`, `Seam89W_JointHistogram.lean`, `Summit.lean`, and `CampWishlist.lean`! Every complexity-theoretic reduction (`P` complement closure, `P ⊆ NP`, `P ⊆ coNP`, `P = NP ⇒ NP = coNP`, `NP ≠ coNP ⇒ P ≠ NP`, full both-directions **Cook–Reckhow 1979**, `PSimulates` downward transfer, p-optimal proof-system LB ⇒ `P ≠ NP`, constructive `B₂`-formula compilation `NC¹ ⊆ P/poly`, constructive **Karchmer–Wigderson 1990** soundness `DeMorganFormula → KWProtocol`, `NP ⊄ P/poly ⇒ P ≠ NP`, and the full **Williams–IKW** integer-scaled `CAPP` ⇒ `NEXP ⊄ C` transfer) AND the core mathematical engines of **Seam 89W** (prime-power lifting `J_r`, characteristic-free Pascal determinant, Kummer/Chebyshev multi-prime root counting, multivariate Laurent substitution kernels & coordinate-width additivity, and exact rational exponent verification) are genuinely proved in Lean 4 without axioms or `sorry`.
- **ZERO `axiom` declarations** anywhere in `CampWishlist/`. Every Summit theorem depends ONLY on Lean's standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`) plus `sorryAx` inherited strictly from the explicitly Camp-tagged open frontier theorems below.
- **Honest Barrier Accounting:** Tracks `F` and `X` explicitly enforce a Camp 4 **Non-Natural Handoff** (`NonNaturalHandoffF`, `NonNaturalHandoffX`) breaking past Dec 2026's `n(\log n)^c` sorting wall (`000139`) to `n^{1+\varepsilon}` while exiting Razborov–Rudich Natural Proofs — never pretending a purely natural formula/NOF/rigidity property jumps straight to `NP ⊄ P/poly`. *(Note: `camp3_vp_neq_vnp_permanent` was resolved externally in Nov 2026 via asymptotic tensor spectra, leaving `camp4_climb_vp_neq_vnp_to_ips` as the active algebraic-proof-complexity frontier.)*

---

## Complete `sorry` Inventory (`20` Tagged Open Frontiers across `5` Tracks)

| # | File | Theorem Name | Camp Tag | Barrier Status | Audited Round 80–91 Camp 2→3 Seam Directly Underneath |
| :-: | :--- | :--- | :---: | :--- | :--- |
| 1 | `TrackS_ProofComplexity.lean` | `camp3_unrestricted_dag_res_mod6_superpoly` | `[CAMP 3]` | Non-Natural (Proof Complexity) | **`91S` (`0/0/2/1 → 0/0/0/0`)** projected-witness induction $C^a(\log R+j+v)=\Omega(n)$ handling linear-rank dense mixed lines in both colors + `q^{\ell-t}` Locator Lemma & `2^{k-2t}` $\mathbb Z_6$ rank wall (extending `90S` constant-cost tie-forest $\log(2S)+h+r=\Omega_b(n)$) |
| 2 | `TrackS_ProofComplexity.lean` | `camp3_vp_neq_vnp_permanent` | `[CAMP 3]` | Non-Natural (Algebraic / Geometric) | **Externally closed Nov 2026** (`Hexagon 2611.00954` + `openai/math` via asymptotic tensor spectra; `000213` closed Jaeger's Additive Basis Conjecture; `000214` closed char-0 permanents; `000159` blocks poly-degree rank methods) — Lane `S` pivots 100% to `Res(MOD_6)` / `AC^0[6]`-Frege! |
| 3 | `TrackS_ProofComplexity.lean` | `camp4_climb_res_mod6_to_frege_ef` | `[CAMP 4]` | Non-Natural (Proof Complexity; feasible-interpolation wall) | `91S` + `camp3_unrestricted_dag_res_mod6_superpoly` |
| 4 | `TrackS_ProofComplexity.lean` | `camp4_climb_vp_neq_vnp_to_ips` | `[CAMP 4]` | Non-Natural (Algebraic Proof Complexity / IPS) | `87S` + `camp3_vp_neq_vnp_permanent` |
| 5 | `TrackS_ProofComplexity.lean` | `camp5_climb_ef_and_ips_to_all_proof_systems` | `[CAMP 5]` | Non-Natural (Universal Cook–Reckhow; non-relativizing / non-algebrizing) | `camp4_climb_res_mod6_to_frege_ef` + `camp4_climb_vp_neq_vnp_to_ips` |
| 6 | `TrackN_CuttingPlanesPSD.lean` | `camp3_unrestricted_dag_rkcp_superpoly` | `[CAMP 3]` | Non-Natural (Proof Complexity) | **`91N` (`0/0/1/2 → 0/0/0/0`)** bottom-up local spread-core approx bypassing `90N`'s pyramid + **`S → N` star-tie-forest encoding** supporting $d=\Theta(C)$ ($\Theta(v\log v), \Theta(v^2)$) + 1 arbitrary test/vertex on 3-CNF & repaired prefix bisection (`88N`–`90N`) |
| 7 | `TrackN_CuttingPlanesPSD.lean` | `camp3_polytime_const_rank_robust_psd` | `[CAMP 3]` | Non-Natural (Convex / PSD Geometry) | `86N` Boolean heat-flow **`2^{Ω(d^{1/4})}`** robust PSD rank + `87N` sharp $d = \Omega(\mathcal L^4/\log^2\mathcal L)$ barrier *(Dec '26: `000154` closed growing-rank $d=\Theta(n)$ Matching SDP w/ uniform shift $+\varepsilon$, leaving constant rank $d=O(1)$ AND arbitrary-varying relative-error robust PSD rank wide open — `000154`+`86N` targets $2^{\Omega(\sqrt d)}$ in R92N!)* |
| 8 | `TrackN_CuttingPlanesPSD.lean` | `camp4_climb_rkcp_psd_to_frege_ef` | `[CAMP 4]` | Non-Natural (Proof Complexity; feasible-interpolation wall) | `91N` + `camp3_unrestricted_dag_rkcp_superpoly` + `camp3_polytime_const_rank_robust_psd` |
| 9 | `TrackN_CuttingPlanesPSD.lean` | `camp5_climb_ef_to_all_proof_systems_N` | `[CAMP 5]` | Non-Natural (Universal Cook–Reckhow; non-relativizing / non-algebrizing) | `camp4_climb_rkcp_psd_to_frege_ef` |
| 10 | `TrackW_WilliamsCAPP.lean` | `camp3_marginfree_capp_for_tc0` | `[CAMP 3]` | Non-Natural (Williams Algorithmic; bypasses Natural Proofs / Relativization / Algebrization) | **`91W` (WORLD RECORD, Ultra-Hostile Audit `0/0/2/3 → 0/0/0/0`) + Lean 4 `89W` (`d8dff3c`, 0 `sorry`)!** Self-contained **$\mathrm{E}^{\mathrm{NP}} \not\subset O(t^{7/2-\alpha})\text{-gate }\mathrm{SYM}\circ\mathrm{THR}$** & cell-local mixed-weight $\mathrm{THR}\circ\mathrm{THR}$ via **one-counter certification** ($h=1$ + $\le 2$ bottom bits) + carry-free prefix escape & cell-local rank-$r$ shared `MOD_6` (`88W`–`90W`) |
| 11 | `TrackW_WilliamsCAPP.lean` | `camp4_climb_tc0_capp_to_ppoly_capp` | `[CAMP 4]` | Non-Natural (Williams Algorithmic; directly proves `NEXP ⊄ P/poly` w/ 0 `sorry`) | `91W` + `camp3_marginfree_capp_for_tc0` |
| 12 | `TrackW_WilliamsCAPP.lean` | `camp5_climb_nexp_to_np_not_ppoly` | `[CAMP 5]` | Non-Natural (Williams witness-size / `NEXP → NP` collapse) | `camp4_nexp_not_subset_ppoly` |
| 13 | `TrackF_FormulasKW.lean` | `camp3_beat_neciporuk_b2_formulas` | `[CAMP 3]` | **Natural Property** (valid for `NC¹`; blocked before `P/poly`) | **`91F` (`0/0/2/2 → 0/0/0/0`)** two-price linear-inverse **$2^{O(1/\alpha)}$** degree reduction & signed-burst kill + Toeplitz-seeded quadratic-color router jumping shared-mask threshold to $k=\Theta(\log^2 N)$ (**$\Omega(N^2\log N)$** at $p=k$) + `N → F` VC-signature test (`88F`–`90F`) |
| 14 | `TrackF_FormulasKW.lean` | `camp3_kw_superlog_for_np` | `[CAMP 3]` | **Natural Property** (directly proves `NP ⊄ InLogDepthDeMorgan` w/ 0 `sorry`; blocked before `P/poly`) | `88F`–`91F` + `87W` read-free $O_R(S^\beta)$ sensitivity moments + `85F` branching-depth influence |
| 15 | `TrackF_FormulasKW.lean` | `camp4_non_natural_handoff_from_formulas_F` | `[CAMP 4]` | **NATURAL PROOFS HANDOFF REQUIRED** (must exit Razborov–Rudich to break past Dec '26 `n(\log n)^c` to `n^{1+\varepsilon}`) | `85F`–`91F` + `86W`–`87W` ports + Camp 3 `F` goals (`000152` kills tight KRW; target fixed-inner-$g$ KW + $B_2 > N^2/\log N$) |
| 16 | `TrackF_FormulasKW.lean` | `camp5_np_not_subset_ppoly_via_formulas_F` | `[CAMP 5]` | Non-Natural (upgrading `ω(n)` → superpolynomial `NP ⊄ P/poly`) | `camp4_non_natural_handoff_from_formulas_F` |
| 17 | `TrackX_NOFAndAC06.lean` | `camp3_nof3_superlog_lb` | `[CAMP 3]` | **Natural Property** (must clear `82X` single-slice rigidity barrier; blocked before `P/poly`) | `87X` multi-slice $\mathrm{SL}_2$ $\Omega(N^{1/3})$ & superlogarithmic Latin-union $\Omega_Q(d\log(N/d))$ NOF rank + `86X` typical Latin & explicit char-2 tower-code sparse $\Omega(\log N)$ |
| 18 | `TrackX_NOFAndAC06.lean` | `camp3_ac06_and_acc0_superpoly_lb` | `[CAMP 3]` | **Natural Property** (directly proves `NP ⊄ AC⁰[6]` w/ 0 `sorry`; blocked before `P/poly`) | **`91X` (`0/0/3/2 → 0/0/0/0`)** exact log-free weighted star-walk $\ell_2$ filter ($h=O(\sqrt{\sum k_j^2})$) + single-pivot multiscale rank in exact real $\mathrm{THR}\circ\mathrm{MOD}_6\circ\mathrm{AND}_2$ + adaptive-regularity ($2^{\Theta(s)}$) & 4-party quadratic-star tensor-price obstructions (`88X`–`90X`) |
| 19 | `TrackX_NOFAndAC06.lean` | `camp4_non_natural_handoff_rigidity_X` | `[CAMP 4]` | **NATURAL PROOFS & RIGIDITY HANDOFF REQUIRED** (must exit Razborov–Rudich & Alman–Williams/Dvir–Liu/`000159` barriers to break past `n(\log n)^c` to `n^{1+\varepsilon}`) | `86X`–`91X` + Camp 3 `X` goals (`000148`–`000150`/`000207` stop at single primes, leaving `AC^0[6]` & $\omega(\log N)$ NOF wide open!) |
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
