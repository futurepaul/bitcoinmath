# Track 31: `𝔽₄`-Sound `Res(⊕)` Proof Complexity via Track 20 Sheet Covers, Exact Odd-`b` Hyperbolic Covers (`Q_5` Linear `= 20`, All-Affine `≥ 2^{2k} + 3`), & Exact `minAvoidCodim(3, 4, K) = 4`

## Executive Summary

Track 31 simultaneously delivers **Upgrade C12** (wiring Track 20's sharp finite-field sheet-cover theorems directly into `𝔽₄`-sound `Res(⊕)` seam conservation with **zero** Era-1/2 shard imports) AND advances **both** open combinatorial fences left by Track 20 ([`Track20.lean`](../../../RhoFloor/Frontier/Track20.lean)), following strict `[ADVANCE]` + `[WALL]` rim-sealing discipline:

---

### 1. Front A — Upgrade C12: `𝔽₄`-Sound `Res(⊕)` Proof Complexity + Track 20 Sheet Covers

1. **Zero-Shard Self-Contained `𝔽₄` & `K`-Sound `Res(⊕)` Seam Conservation (Section 1):**
   - Clean, self-contained port of Track 5's `F4` (`Field F4`, `Fintype.card F4 = 4`, `Algebra (ZMod 2) F4`), linear clauses `LinLit n`, `evalLin`, `sheet`, `variety`, `KSoundEncoding`, `GhostRefutation`, `IsFirstCaptureSeamStep`, `seam_conservation_cover` (5-rule + semantic weakening + `Sem-Lin`, where semantic weakening never leaks — only binary steps `res`/`lin`/`sem2` leak, matching Itsykson–Sokolov §6), `refutation_inputClauses_cover_bool`, and `sheet_eq_affine_and_codim_invariance` — importing **ONLY `RhoFloor.Frontier.Track20` + `Mathlib.Algebra.MvPolynomial.Basic`** (1 `RhoFloor` module, 0 Era-1/2 shards).
2. **Exact `b = 3` Hyperbolic `𝔽₄` Cover (`= 20`), Non-Vacuous First-Capture Seam Bound, & Unconfined `[WALL]` (Section 2.1):**
   - **`[ADVANCE A1.1–A1.2]` `f4_hyperbolic_b3_exact_cover_20` & `res_xor_f4_q3_seam_cover_ge_20`:** Instantiating `Track20.hyperbolic_b3_exact_cover_general` at `K = F4` (`q = 4`) gives **exact** `cover(Q_3⁻¹(0), 𝔽₄) = 4² + 4 = 20` (matching the projective generator-cover theorem of Eisfeld–Storme–Sziklai 2001, Thm 2.3 / Cor. 2.4, with an explicit 20-sheet linear witness). Every `𝔽₄`-sound `Res(⊕)` refutation whose projected variety contains `Q_3⁻¹(0)` and whose **first-capture variety seam steps** (`IsFirstCaptureSeamStep`, excluding later steps such as the final empty clause `[]` once all variety points are captured) project wholly inside `Q_3⁻¹(0)` has **at least 20** distinct first-capture seam steps.
   - **`[NON-VACUITY A1.4–A1.5]` `exists_satisfiable_confined_tblock_seam_refutation` & `exists_satisfiable_confined_q3_seam_refutation`:** Proves inside the Lean kernel for EVERY `t ≥ 1, b ≥ 1` (and explicitly specializes to `Q_3` over `𝔽₄` at `n = 13`) that ALL hypotheses of `res_xor_f4_q3_seam_cover_ge_20`, `res_xor_f4_tblock_q3_seam_cover_ge`, and `res_xor_f4_tblock_q5_seam_cover_ge` are **simultaneously satisfiable** (100% non-vacuous!), via an `𝔽₄`-linear projection `π(u_0, u_1, g) = u_0 + ω u_1` and a boolean-pinning resolution tree.
   - **`[WALL A1.3]` `res_xor_f4_q3_unconfined_wall`:** Proves honestly that WITHOUT first-capture confinement, the Boolean-UNSAT 7-variable system `F_3 = { Q_3(X_0..X_5), X_6² + X_6 + 1 }` (whose `𝔽₄`-variety projects surjectively onto `Q_3⁻¹(0)`) admits a 3-line `𝔽₄`-sound `Res(⊕)` refutation with ONLY **1** first-capture seam step (`≤ 1` binary step total), whose single resolution step `[]` genuinely violates first-capture confinement `hconf`.
3. **Rectangular `X * Yᵀ` `𝔽₄`-Sound `Res(⊕)` Lower Bounds & `m = 2` Specialization (Section 2.2):**
   - **`[ADVANCE A2.1]` `res_xor_f4_rect_matmul_unconditional_width_and_count`:** For ALL `2 ≤ m < b`, every `𝔽₄`-sound input clause with nonempty falsifier sheet for `rectMatmulUnsatPoly` has codimension `≥ b - m + 2` and literal width `≥ b - m + 2`, and EVERY `GhostRefutation` contains **at least `2^{b - m + 2}` input-clause line indices** unconditionally. *(This is a general lower bound from avoiding codimension alone; because `rectMatmulUnsatPoly` depends only on the zeroth rows `(X * Yᵀ)_{0,0}`, `𝔽₄`-soundness makes every Boolean input sheet monochromatic for the `2b`-bit inner product, where Track 14's monochromatic cube-cover bound gives the stronger `≥ 3 · 2^{b - 1}`, e.g. `24` at `(3, 4)`.)*
   - **`[ADVANCE A2.2]` `res_xor_f4_rect_matmul_f4_cover_ge_four_pow` & `f4_matmul_m2_exact_threshold`:** Every `𝔽₄`-domain cover by `𝔽₂`-defined linear clauses where each clause avoids at least one (possibly clause-dependent!) target matrix `T_α` of `X * Yᵀ` has cardinality **at least `4^{b - m + 2}`** for all `2 ≤ m < b`, and **`≥ 4^b`** for `m = 2, b ≥ 3`, paired with the exact individual avoiding-codimension witness `minAvoidCodim(2, b, 𝔽₄) = b`. *(Equality `= 4^b` is unattainable for `𝔽₂`-defined clauses covering `(𝔽₄^{2×b})²`, since `4^b` disjoint codim-`b` `𝔽₂`-defined sheets would require `4^b · 2^{3b} = 2^{5b} > 2^{4b}` Boolean points.)*
4. **Tensorized `t`-Block `∏_{i=1}^t Q_b⁻¹(0)` `[ADVANCE]` & Strict Submultiplicativity `[WALL]` (Section 2.3):**
   - **`[ADVANCE A3.1]` `affine_sheet_in_prod_decouples`:** Over EVERY field `K`, any arbitrarily coupled affine sheet inside a direct product `∏_{i=1}^t S_i` sits inside the product box of its coordinate projections — coupling gives zero advantage on direct products.
   - **`[ADVANCE A3.2–A3.3]` `hyperbolic_prod_cover_lb_general` & `res_xor_f4_tblock_q3_seam_cover_ge`:** Over every finite field `𝔽_q` (`q ≥ 3`), if single-block covers of `Q_b⁻¹(0)` satisfy `|I| ≥ L`, then ANY (possibly coupled!) affine cover of `(Q_b⁻¹(0))^t` has size **`≥ L · (q^{b-1} + 1)^{t-1}`**! Instantiated at `K = F4, b = 3` (`L = 20`): **exponential `≥ 20 · 17^{t - 1}`** first-capture seam-step lower bound for fiber-confined `𝔽₄`-sound `Res(⊕)`.
   - **`[WALL A3.4]` `hyperbolic_b3_prod_submultiplicative_wall_f2`:** Refutes naive exact multiplicativity `cover(S₁ × S₂) ≥ cover(S₁) · cover(S₂)` by exhibiting an explicit **kernel-verified 33-sheet product cover** (`pg32SqCover33`, `33 < 36 = 6²`) of ALL `1,296` vector pairs of `Q_3⁻¹(0) × Q_3⁻¹(0)` over `𝔽₂`.

---

### 2. Front B1 — Closing Track 20's Odd-`b` Hyperbolic Cover Fences (`Q_5` Linear `= 20`, All-Affine `≥ 2^{2k} + 3`, Universal `𝔽_q`)

1. **Exact `cover_linear(Q_5⁻¹(0), 𝔽₂) = 20` (`[ADVANCE B1.3]` `ip_f2_b5_linear_cover_exact_20`):**
   - Using hyperbolic 2-family parity (`hyperbolic_max_ts_inter_parity`, proved via even rank of alternating bilinear forms over **every** field `K` including char 2), point-multiplicity ceiling (`hyperbolic_linear_cover_mult_le`), concentration-subspace extraction (`ip_f2_b5_linear19_extract_Wstar`), exact integer Diophantine case classification (`q5_f2_linear19_arith_cases` → 4 surviving cases), and **Fano-plane closure** on the 7 zero-multiplicity points of `W* \ {0}` (`ip_f2_b5_linear19_case2_fano_contra`), we rule out `N = 19` completely.
   - Combined with Track 20's 20-sheet construction (`ip_f2_b5_cover_le_20`), this establishes the **EXACT** linear cover number **`cover_linear(Q_5⁻¹(0), 𝔽₂) = 20`**!
2. **Universal `𝔽_q` Odd-`b` Quadratic Lower Bound (`[ADVANCE B1.2]` `hyperbolic_odd_fq_linear_cover_ineq` & `hyperbolic_odd_fq_affine_cover_ineq`):**
   - For EVERY finite field `𝔽_q` and EVERY `k ≥ 1`, every linear cover of `Q_{2k+1}⁻¹(0)` (and every affine cover when `q ≥ 3`) satisfies:
     $$N(N - 2)(q - 1) \;\le\; 2(N - q^{2k})(N - q^{2k} - 1)(q^{2k+1} - 1),$$
     yielding **`cover(Q_{2k+1}⁻¹(0), 𝔽_q) ≥ q^{2k} + Ω(q^k)`**.
   - Concrete `b = 5` upgrades (prior lower bounds `83` / `258` from `Track17.lean:5741`; upper bounds `91` / `274` from `Track20.lean:5723`):
     - **`𝔽₃` (`hyperbolic_b5_f3_cover_ge_88`):** upgrades `83` to **`≥ 88`**, narrowing `[83, 91] → [88, 91]`.
     - **`𝔽₄` (`hyperbolic_b5_f4_cover_ge_267`):** upgrades `258` to **`≥ 267`**, narrowing `[258, 274] → [267, 274]`.
     - **`t`-block `Q_5` over `𝔽₄` (`res_xor_f4_tblock_q5_seam_cover_ge`):** exponential `≥ 267 · 257^{t-1}` first-capture seam-step lower bound.
3. **Unconditional All-Affine `𝔽₂` Odd-`b` Upgrade `≥ 2^{2k} + 3` (`[ADVANCE B1.4]`):**
   - Over `𝔽₂`, affine-to-linear lifting fails (`|K| = 2`), so ruling out non-linear affine covers requires a genuinely new mechanism:
     1. **Shift-Isometry Transfer (`exists_shift_parity_f2`):** Every `b`-dim affine sheet `p + W_ref ⊆ Q_b⁻¹(0)` induces a symplectic-quadratic isomorphism `Φ : V ≃ₗ V` with `Q_b(p + Φ w) = Q_b(w)`, transferring the 2-family intersection-parity law to EVERY point `p ∈ Q_b⁻¹(0)`.
     2. **All-Affine Directional Multiplicity Ceiling (`hyperbolic_f2_dir_mult_le`):** `2^{b-1} + c(v) ≤ |I|` for EVERY nonzero direction `v`.
     3. **Upper-Bound `phiWeight` & Convex Slope Inequality (`phiWeight_ge_same_opp`, `phiWeight_convex_slope`):** Together with `hyperbolic_no_dim_b_sheet_in_nonzero_fiber`, eliminates `N = 2^{2k} + 2` unconditionally for ALL `k ≥ 2` (`ip_f2_odd_affine_cover_ge_2pow2k_add_3`)!
   - **Concrete `b = 5` Bracketing Breakthroughs:**
     - `ip_f2_b5_affine_cover_bracket_19_20`: narrows `cover(Q_5⁻¹(0), 𝔽₂)` unconditionally from `[18, 20]` to **`[19, 20]`**.
     - `ip_f2_b5_full_cube_cover_bracket_50_51`: narrows the full 10-bit cube `cover(Q_5, 𝔽₂)` unconditionally from `[49, 51]` to **`[50, 51]`**.
   - **Honest Open Rim:** Determining whether a genuinely non-linear affine 19-sheet cover of `Q_5⁻¹(0)` over `𝔽₂` exists (closing `[19, 20]` and `[50, 51]` for all-affine sheets) remains open.

---

### 3. Front B2 — Closing Track 20's Rectangular `(3, 4)` Fence: Exact `minAvoidCodim(3, 4, K) = 4` Over EVERY Field `K`

1. **Field-Universal Codim-3 Surjectivity (`[ADVANCE B2.1]` `matmul_34_surjective_of_codim_le_3`):**
   - Over **EVERY** field `K` (finite or infinite, arbitrary characteristic, including `𝔽₂` and `𝔽₄`), **EVERY** affine sheet `z₀ + W ⊆ (K^{3 × 4})²` of codimension `≤ 3` (`finrank K W ≥ 21`) maps **surjectively** onto `K^{3 × 3}` under `(X, Y) ↦ X * Yᵀ`!
   - Proof architecture (determinant-free for the `GL_3` steps, uniform across all fields): `gl3_hits_codim1`, `trace_inv_add_trace_surjective_gl3` (via transvection-slope rigidity + characteristic-free unit `C_0 = [[0,1,0],[0,0,1],[1,1,0]]`), `matmul_33_codim1_surjective`, `rank_one_rigidity_general`, `exists_two_avoiding_n_of_dim2`, `codim3_k4_hits_nonzero`, `schur_extend_34`.
2. **Exact Classification & Upgraded `(3, 4)` `𝔽₄`-Sound `Res(⊕)` Lower Bounds:**
   - **`[ADVANCE B2.2]` `matmul_34_exact_min_avoid_codim`:** Exact **`minAvoidCodim(3, 4, K) = 4`** over EVERY field `K`, completely closing Track 20's `[3, 4]` gap!
   - **`[ADVANCE B2.3]` `matmul_34_sheet_cover_lb`:** Finite-field avoiding sheet-cover lower bound **`≥ |K|^4`** (upgrading Track 20's `|K|^3` by a full factor of `|K|`).
   - **`[ADVANCE B2.4]` `res_xor_f4_matmul_34_upgraded_lb`:** Unconditional `(3, 4)` `𝔽₄`-sound `Res(⊕)` upgrade derived from avoiding codimension: width **`≥ 4`** (up from `3`) for every input clause with nonempty falsifier sheet, Boolean refutation input-line-index count **`≥ 16`** (up from `8`; Track 14's monochromatic cube bound gives `≥ 24` on `rectMatmulUnsatPoly`), and `𝔽₄`-domain cover (with clause-dependent avoided targets) **`≥ 4⁴ = 256`** (up from `64`).

---

## Verification Artifacts
- Lean 4 formalization: [`RhoFloor/Frontier/Track31.lean`](../../../RhoFloor/Frontier/Track31.lean)
- Lean status & axiom audit: [`RhoFloor/Frontier/TRACK31_LEAN_STATUS.md`](../../../RhoFloor/Frontier/TRACK31_LEAN_STATUS.md)
- Detailed mathematical proof draft: [`PROOF_DRAFT.md`](./PROOF_DRAFT.md)
- Executable verifier (`python3 -W error -B`): [`verify_track31.py`](./verify_track31.py)
