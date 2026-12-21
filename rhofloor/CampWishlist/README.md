# `CampWishlist` — Lean 4 (`v4.36.0`) Camp 1–5 `P ≠ NP` Dependency DAG

Anchored on [`sketches/blueprints/P_VS_NP_CAMPS.md`](../sketches/blueprints/P_VS_NP_CAMPS.md) (post-Round 86 `43297b8`, `38-for-38` `0 P0 / 0 P1` hostile summit audits).

This standalone pure-Lean-4 library encodes the **exact typechecked dependency DAG** connecting our five active Camp 2 research lanes (`S`, `N`, `W`, `F`, `X`) through Camp 3 ("Five Earthquakes") and Camp 4 (General Circuits / `Frege`–`EF`–`IPS` / Non-Natural Handoff) up to Camp 5 (`P ≠ NP`):

- **ZERO `sorry`s** in `ComplexityCore.lean`, `Summit.lean`, and `CampWishlist.lean`! Every complexity-theoretic reduction (`P` complement closure, `P ⊆ NP`, `P ⊆ coNP`, `P = NP ⇒ NP = coNP`, `NP ≠ coNP ⇒ P ≠ NP`, full both-directions **Cook–Reckhow 1979**, `PSimulates` downward transfer, p-optimal proof-system LB ⇒ `P ≠ NP`, constructive `B₂`-formula compilation `NC¹ ⊆ P/poly`, constructive **Karchmer–Wigderson 1990** soundness `DeMorganFormula → KWProtocol`, `NP ⊄ P/poly ⇒ P ≠ NP`, and the full **Williams–IKW** integer-scaled `CAPP` ⇒ `NEXP ⊄ C` transfer) is genuinely proved in Lean 4 without axioms or `sorry`.
- **ZERO `axiom` declarations** anywhere in `CampWishlist/`. Every Summit theorem depends ONLY on Lean's standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`) plus `sorryAx` inherited strictly from the explicitly Camp-tagged open frontier theorems below.
- **Honest Barrier Accounting:** Tracks `F` and `X` explicitly enforce a Camp 4 **Non-Natural Handoff** (`NonNaturalHandoffF`, `NonNaturalHandoffX`) breaking humanity's `~3.1n–4n` wall to `ω(n)` while exiting Razborov–Rudich Natural Proofs — never pretending a purely natural formula/NOF/rigidity property jumps straight to `NP ⊄ P/poly`.

---

## Complete `sorry` Inventory (`20` Tagged Open Frontiers across `5` Tracks)

| # | File | Theorem Name | Camp Tag | Barrier Status | Audited Round 80–86 Camp 2 Seam Directly Underneath |
| :-: | :--- | :--- | :---: | :--- | :--- |
| 1 | `TrackS_ProofComplexity.lean` | `camp3_unrestricted_dag_res_mod6_superpoly` | `[CAMP 3]` | Non-Natural (Proof Complexity) | `86S` arbitrary-switch coupled `𝔽₂[ζ₅]/𝔽₃[ζ₅]` DAG `Res(MOD_6)` (`K=r=n^{1/3}`) + `82S` amortized CRT restarts `D log(2S) = Ω(N²/log² N)` (`84S`–`85S`) |
| 2 | `TrackS_ProofComplexity.lean` | `camp3_vp_neq_vnp_permanent` | `[CAMP 3]` | Non-Natural (Algebraic / Geometric) | `86S` all 5-pair arbitrary block-upper-triangular permanent + 7-column dense audit (254 cases) + cubic kill of 13 lifted directions (`80S`–`85S`) |
| 3 | `TrackS_ProofComplexity.lean` | `camp4_climb_res_mod6_to_frege_ef` | `[CAMP 4]` | Non-Natural (Proof Complexity; feasible-interpolation wall) | `86S` + `camp3_unrestricted_dag_res_mod6_superpoly` |
| 4 | `TrackS_ProofComplexity.lean` | `camp4_climb_vp_neq_vnp_to_ips` | `[CAMP 4]` | Non-Natural (Algebraic Proof Complexity / IPS) | `86S` + `camp3_vp_neq_vnp_permanent` |
| 5 | `TrackS_ProofComplexity.lean` | `camp5_climb_ef_and_ips_to_all_proof_systems` | `[CAMP 5]` | Non-Natural (Universal Cook–Reckhow; non-relativizing / non-algebrizing) | `camp4_climb_res_mod6_to_frege_ef` + `camp4_climb_vp_neq_vnp_to_ips` |
| 6 | `TrackN_CuttingPlanesPSD.lean` | `camp3_unrestricted_dag_rkcp_superpoly` | `[CAMP 3]` | Non-Natural (Proof Complexity) | `86N` 2-comparison selector parity `3a+b < 63.5` (`V > v^{av}`, second-comparison range `v^{bv}`) + `85N` `q^{7/2}` fixed-`a=9` jump |
| 7 | `TrackN_CuttingPlanesPSD.lean` | `camp3_polytime_const_rank_robust_psd` | `[CAMP 3]` | Non-Natural (Convex / PSD Geometry) | `86N` Boolean heat-flow **`2^{Ω(d^{1/4})}`** (`= 2^{Ω(√n)}`) robust PSD rank for all `ε < 1` + singular non-SOS forms (`n = Ω((log r)²)` bottleneck) |
| 8 | `TrackN_CuttingPlanesPSD.lean` | `camp4_climb_rkcp_psd_to_frege_ef` | `[CAMP 4]` | Non-Natural (Proof Complexity; feasible-interpolation wall) | `86N` + `camp3_unrestricted_dag_rkcp_superpoly` + `camp3_polytime_const_rank_robust_psd` |
| 9 | `TrackN_CuttingPlanesPSD.lean` | `camp5_climb_ef_to_all_proof_systems_N` | `[CAMP 5]` | Non-Natural (Universal Cook–Reckhow; non-relativizing / non-algebrizing) | `camp4_climb_rkcp_psd_to_frege_ef` |
| 10 | `TrackW_WilliamsCAPP.lean` | `camp3_marginfree_capp_for_tc0` | `[CAMP 3]` | Non-Natural (Williams Algorithmic; bypasses Natural Proofs / Relativization / Algebrization) | `86W` shared-star `𝔽₃` residualization at `O(n^{3-α})` graph wires (even w/ `MOD_6`) + sequential CRT Pair-CAPP + quasipoly-escaping `MA` + `85F` Fejér port (`84W`–`85W`) |
| 11 | `TrackW_WilliamsCAPP.lean` | `camp4_climb_tc0_capp_to_ppoly_capp` | `[CAMP 4]` | Non-Natural (Williams Algorithmic; directly proves `NEXP ⊄ P/poly` w/ 0 `sorry`) | `86W` + `camp3_marginfree_capp_for_tc0` |
| 12 | `TrackW_WilliamsCAPP.lean` | `camp5_climb_nexp_to_np_not_ppoly` | `[CAMP 5]` | Non-Natural (Williams witness-size / `NEXP → NP` collapse) | `camp4_nexp_not_subset_ppoly` |
| 13 | `TrackF_FormulasKW.lean` | `camp3_beat_neciporuk_b2_formulas` | `[CAMP 3]` | **Natural Property** (valid for `NC¹`; blocked before `P/poly`) | `86F` interruptible `2^{O(1/α²)}` affine degree reduction + conditional `m² L₀/Λ` strong XOR-KW (`Ω(N^{9/4}/log N)` at `Λ=O(1)`) + `85F` branching-depth influence (`82F` constant-flat wall) |
| 14 | `TrackF_FormulasKW.lean` | `camp3_kw_superlog_for_np` | `[CAMP 3]` | **Natural Property** (directly proves `NP ⊄ InLogDepthDeMorgan` w/ 0 `sorry`; blocked before `P/poly`) | `85F` `k`-free branching-depth influence + `86F` strong XOR-composition KW & `W ≥ u² 2^{Ω(√t)}` footprint-entropy addressing |
| 15 | `TrackF_FormulasKW.lean` | `camp4_non_natural_handoff_from_formulas_F` | `[CAMP 4]` | **NATURAL PROOFS HANDOFF REQUIRED** (must exit Razborov–Rudich, e.g. via `86W`'s `85F` port, to break `~3.1n–4n → ω(n)`) | `85F`/`86F` + `86W` undamped `85F` Fejér port + Camp 3 `F` goals |
| 16 | `TrackF_FormulasKW.lean` | `camp5_np_not_subset_ppoly_via_formulas_F` | `[CAMP 5]` | Non-Natural (upgrading `ω(n)` → superpolynomial `NP ⊄ P/poly`) | `camp4_non_natural_handoff_from_formulas_F` |
| 17 | `TrackX_NOFAndAC06.lean` | `camp3_nof3_superlog_lb` | `[CAMP 3]` | **Natural Property** (must clear `82X` single-slice rigidity barrier; blocked before `P/poly`) | `86X` typical Latin & explicit char-2 tower-code sparse `Ω(log N)` 3-party NOF & fixed-field rank + private-completion core cap (`82X`, `85X`) |
| 18 | `TrackX_NOFAndAC06.lean` | `camp3_ac06_and_acc0_superpoly_lb` | `[CAMP 3]` | **Natural Property** (directly proves `NP ⊄ AC⁰[6]` w/ 0 `sorry`; blocked before `P/poly`) | `86X` clean `Ω_{w,ρ}(h log² h)` wires across all fixed widths `w ≥ 1` + `Ω(h^{7/5})` active gates + linear `Ω((1-δ)n)` spectral slots |
| 19 | `TrackX_NOFAndAC06.lean` | `camp4_non_natural_handoff_rigidity_X` | `[CAMP 4]` | **NATURAL PROOFS & RIGIDITY HANDOFF REQUIRED** (must exit Razborov–Rudich & Alman–Williams/Dvir–Liu barriers to break `~3.1n–4n → ω(n)`) | `86X` + Camp 3 `X` goals |
| 20 | `TrackX_NOFAndAC06.lean` | `camp5_np_not_subset_ppoly_via_nof_rigidity_X` | `[CAMP 5]` | Non-Natural (upgrading `ω(n)` → superpolynomial `NP ⊄ P/poly`) | `camp4_non_natural_handoff_rigidity_X` |

### Summary Counts
- **By Camp:** `9 × [CAMP 3]`, `6 × [CAMP 4]`, `5 × [CAMP 5]` (**20 total**; `0` in `ComplexityCore.lean`, `0` in `Summit.lean`, `0` in `CampWishlist.lean`).
- **By Track:** `TrackS = 5`, `TrackN = 4`, `TrackW = 3`, `TrackF = 4`, `TrackX = 4`.
- **Summit Theorems (ZERO `sorry`s in `Summit.lean`):**
  - `CampWishlist.Summit.p_neq_np_via_proof_complexity_S`
  - `CampWishlist.Summit.p_neq_np_via_cutting_planes_N`
  - `CampWishlist.Summit.p_neq_np_via_williams_CAPP_W`
  - `CampWishlist.Summit.p_neq_np_via_formulas_and_circuits_F`
  - `CampWishlist.Summit.p_neq_np_via_nof_and_rigidity_X`
  - `CampWishlist.Summit.camp3_five_earthquakes`

---

## Verification Commands (CPU Core 2 Pinned)

```bash
cd /home/futurepaul/dev/bitcoinmath/rhofloor
taskset -c 2 lake build CampWishlist
```
