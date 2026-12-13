# Track 4 Lean 4 Formalization Status (`RhoFloor.Frontier.Track4`)

**Formalized file:** [Track4.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean) (5,657 lines, 98 theorems, Lean `v4.36.0` + Mathlib4 `v4.36.0`)  
**Verification command:**
```bash
cd /home/futurepaul/.t3/projects/rhofloor && lake env lean RhoFloor/Frontier/Track4.lean
```
**Build & Audit Status:**
- **Exit code:** `0` (14s, **0 errors, 0 warnings, 0 info messages**).
- **Hygiene:** **0 `sorry`, 0 custom `axiom`, 0 `native_decide`, 0 banned tokens** (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `opaque`, `extern`, `implemented_by`).
- **Axiom check:** Every single one of the **98** theorems in `RhoFloor.Frontier.Track4` depends strictly on a subset of `[propext, Classical.choice, Quot.sound]` (verified via `#print axioms` on all 98 declarations).

---

## Executive Summary: The Geometric Rim Guarded by Track 4

Track 4's formalization simultaneously **seals five dead-end walls (`[WALL 1]`–`[WALL 5]`)** guarding the rim of Williams-style `THR ∘ THR` / `OV` / `signRank` geometric derandomization, and **establishes the constructive hybrid geometric law (`[ADVANCE 1]`)** explaining why combining `SVD` and `MVEE` collapses the adversary's room to hide:

1. **`[WALL 1]` Centered-Simplex MUB Adaptive Camera Barrier (Lemmas 1, 1B & Theorem 1):** Over any finite field $\mathbb{F}_q$ ($q = 2^m \ge 8$, $d = q^2$), the deleted-row centered-simplex Maiorana–McFarland MUB clouds in $\mathbb{R}^{d+2}$ achieve exact negative fraction $> 50\%$ (explicitly $> 54.67\%$ at $q = 8, M = 72$ and converging to $9/16 = 56.25\%$ as $q \to \infty$), while trapping **every** SVD axis (strictly simple diagonal Gram spectrum), **every** nonzero coordinate–height tilt $(a e_0 + b e_k)$, `MeanCam`, and **all** rounds $T \ge 1$ of fixed-schedule `MWU` strictly inside the safe cone!
2. **`[WALL 2]` Oblivious Camera Bank Exponential Lower Bound (Lemma 2 & Theorem 2):** Using finite Rademacher sub-Gaussian sign-flips $D_\sigma \in O(d)$ on Maiorana–McFarland MUB columns, any oblivious bank of directions in $\mathbb{R}^R$ ($R = d + 3$, $d = q^2$, $q = 2^m \ge 32$) that separates every instance of the MUB decoy family requires at least
   $$B(R) \;\ge\; \frac{\exp\!\left(\frac{9}{32}\sqrt{R - 3}\right)}{8(R - 3)} \;=\; 2^{\Theta(\sqrt{R})}$$
   directions—completely blocking polynomial-size oblivious camera banks.
3. **`[WALL 3]` Fixed-Step Weight/Threshold Rounding Fragility (Proposition 3):** Explicit full-rank $3r$-gate regular `G5` `THR ∘ THR` pairs $(C_{\text{YES}}, C_{\text{NO}})$ with exact $100\%$ vs. $50\%$ gap and positive-definite covariance matrix, together with the exact necessary-and-sufficient weight-only collapse criterion ($\neg(r \tilde M \in [\theta_{\text{YES}}, \theta_{\text{NO}})) \land \neg((r+1)\tilde M \in [\theta_{\text{YES}}, \theta_{\text{NO}}))$), certified on concrete integer-micro-weight witnesses ($r=4, n=14, M=10^6, u=[1,1,1,1]$ at $\eta = 350{,}000, 800{,}000, 250{,}000$).
4. **`[WALL 4]` Breaking Pure MVEE / John's Ellipsoid Alone (Phase 3):** Exact analytical optimality of the basis MVEE $H_0 = (S^{-1})^\top S^{-1}$ (for all enclosing $A \succ 0$, $\det A \le \det H_0$), paired with balanced acute safe shells that strictly enclose guilty clouds inside **both** Origin-MVEE and Affine-MVEE simultaneously (`Mahalanobis norm < 1`), certified at $d = 64$ for both a **$> 59.6\%$ negative** equilateral triangle and a **$> 81.1\%$ negative** rank-1 Hadamard cloud—proving MVEE alone cannot replace SVD.
5. **`[ADVANCE 1]` Combined `SVD ↔ MVEE` Cantelli–Parseval Duality Law (Phase 4):** The finite-dimensional one-sided Cantelli inequality + Parseval peak theorem prove that **no** zero-mean $k$-isotropic guilty block with $> 50\%$ negative mass can evade BOTH `SVD` and `MVEE` simultaneously:
   - Cantelli forces the tilt ceiling $c_g^2 / r_g^2 < 1 / \sqrt{k}$;
   - Evading `SVD` forces $d < k + \sqrt{k}$ (so any block with $k + \sqrt{k} \le d$ is exposed to `SVD`);
   - On any flat safe shell where safe–guilty positivity requires $(c_s/r_s)(c_g/r_g) \ge 1/\sqrt{k}$, Cantelli unconditionally forces $r_s < r_g$, pushing the guilty cloud strictly outside the safe shell's horizontal radius and exposing it to `MVEE`!
6. **`[WALL 5]` Frobenius Sign-Rank Real Wall (OpenAI Act II $\varepsilon < 1/3$ Obstruction):** The explicit $4 \times 4$ upper-triangular $\pm 1$ matrix $Y_4$ ($\|Y_4\|_F = 4$, $\det Y_4 = 8$) has exact sign-rank $\le 2$ (witnessed by $Z_{ij} = j - i + 1/2$), yet **every** rank-$\le 2$ real matrix $Z \in \mathbb{R}^{4 \times 4}$ (regardless of sign matching!) obeys $\|Y_4 - Z\|_F^2 \ge 2$, hence
   $$\varepsilon \;=\; \frac{\|Y_4 - Z\|_F}{\|Y_4\|_F} \;\ge\; \frac{1}{\sqrt{8}} \;>\; \frac{1}{3} \quad\Longrightarrow\quad \theta_{\mathrm{ATG}}(\varepsilon) \;=\; 1 - \log_2(1 + 3\varepsilon) \;<\; 0.$$
   This permanently guards the rim against applying OpenAI's Act II real-Frobenius tensor rigidity directly to `signRank` / `THR`.

---

## Master Theorem Index (`[WALL]` & `[ADVANCE]`)

All declarations live in `namespace RhoFloor.Frontier.Track4` inside [Track4.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean).

### Pillar 1 — `[WALL 1]` Centered-Simplex MUB Adaptive Camera Barrier (Lemmas 1, 1B & Theorem 1)

| Tag | Lean Declaration | Line | Mathematical Summary | Axioms |
| :--- | :--- | :---: | :--- | :--- |
| `[WALL 1]` | `exists_char2_field_and_functional` | [L148](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L148) | Existence of $\mathbb{F}_{2^m}$ (`GaloisField 2 m`) of cardinality $2^m$ with char-2 identity and a surjective additive trace functional $\psi : F \to \mathbb{Z}/2\mathbb{Z}$ | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 1]` | `lemma1_orthonormal_left` / `lemma1_orthonormal_right` | [L235](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L235), [L278](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L278) | Maiorana–McFarland bent-function MUB matrix $M_0$ ($q^2 \times q^2$) is orthogonal: $M_0^\top M_0 = M_0 M_0^\top = I$ | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 1]` | `lemma1_row_zero` / `lemma1_mul_ones` | [L284](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L284), [L290](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L290) | First row of $M_0$ is identically $1/\sqrt{d}$; $M_0 \mathbf{1} = \sqrt{d}\, e_0$ | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 1]` | `lemma1_cross_gram_entry` / `lemma1_cross_gram_values` | [L309](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L309), [L375](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L375) | Exact cross-Gram $H^\top M_0$ entries take values exclusively in $\{+1/\sqrt{d}, -1/\sqrt{d}\}$ | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 1]` | `lemma1_cross_gram_neg_count_row` / `lemma1_cross_gram_row_sum` | [L386](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L386), [L471](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L471) | Every row of $H^\top M_0$ has $(d \pm \sqrt{d})/2$ negative entries and exact row sum $\pm 1$ | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 1]` | `lemma1B_entry_abs_A` / `lemma1B_entry_abs_B` | [L525](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L525), [L537](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L537) | Deleted-row centered-simplex matrices $\tilde A, \tilde B$ have flat entry magnitudes $1/\sqrt{d-1}$ | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 1]` | `lemma1B_col_unit_norm_A` / `lemma1B_col_unit_norm_B` | [L547](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L547), [L580](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L580) | Every column of $\tilde A$ and $\tilde B$ has exact unit $\ell_2$-norm | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 1]` | `lemma1B_zero_mean_A` / `lemma1B_zero_mean_B` | [L589](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L589), [L598](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L598) | Columns of $\tilde A$ and $\tilde B$ are exactly zero-mean (sum to $0$) | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 1]` | `lemma1B_gram_diag_A` / `lemma1B_gram_diag_B` | [L609](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L609), [L647](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L647) | Exact centered-simplex Gram identity $\tilde A \tilde A^\top = \tilde B \tilde B^\top = \frac{d}{d-1} I_{d-1}$ | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 1]` | `lemma1B_cross_gram_shift` / `lemma1B_cross_gram_values` / `lemma1B_cross_gram_row_sum` | [L665](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L665), [L714](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L714), [L740](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L740) | Exact rank-1 deleted-row cross-Gram shift $\langle \tilde a_i, \tilde b_j \rangle = \frac{d}{d-1}\langle a_i, b_j \rangle - \frac{1}{d-1}$, two-valued spectrum $\{-1/(q-1), +1/(q+1)\}$, and zero row sum | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 1]` | `thm1_unit_norm_U` / `thm1_unit_norm_V` | [L1009](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L1009), [L1077](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L1077) | Every vector in the Theorem 1 decoy clouds $U, V \subset \mathbb{R}^{d+2}$ lies on the unit sphere $S^{d+1}$ | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 1]` | `thm1_strict_safety_U` / `thm1_strict_safety_V` | [L1195](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L1195), [L1353](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L1353) | Every safe vector in $U$ (resp. $V$) has strictly positive inner product with ALL vectors in $V$ (resp. $U$) | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 1]` | `thm1_guilty_dot` / `thm1_neg_fraction_exact` | [L1427](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L1427), [L1447](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L1447) | Exact closed-form count of negative pairs $\langle u, v \rangle < 0$ across $U \times V$ | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 1]` | `thm1_neg_fraction_gt_half_formula` | [L1598](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L1598) | Parametric $> 50\%$ negative-fraction barrier for all $q \ge 8$, $M \ge 9q$ | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 1]` | `thm1_q8_M72_gt_5467` / `thm1_q8_limit_nine_sixteenths` | [L1636](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L1636), [L1643](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L1643) | Concrete witness at $q=8, M=72$ achieves $> 54.67\%$ negative fraction; asymptotic limit $\to 9/16 = 56.25\%$ as $q, M \to \infty$ | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 1]` | `thm1_gramU_eq_diagonal` / `thm1_eigU_pos_and_injective` / `thm1_svd_eigenvectors_are_axes` | [L1719](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L1719), [L1879](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L1879), [L2062](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L2062) | Covariance Gram matrix of $U$ is strictly diagonal with strictly simple positive spectrum—forcing all SVD eigenvectors to be exact coordinate axes | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 1]` | `thm1_all_svd_and_tilts_strictly_safe_U` | [L2097](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L2097) | **Full SVD & Tilt Barrier:** For EVERY SVD axis $\pm e_k$ and EVERY nonzero coordinate–height tilt $a e_0 + b e_k$, a strictly safe vector strictly beats every guilty vector | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 1]` | `thm1_classSym_mean_vertical_U` / `thm1_classSym_mean_vertical_V` / `thm1_mwuStep_preserves_classSym_U` / `thm1_mwuStep_preserves_classSym_V` | [L2345](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L2345), [L2428](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L2428), [L2524](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L2524), [L2557](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L2557) | Class-symmetry invariance: any class-symmetric distribution yields a pure vertical mean $\propto e_0$, and every MWU update step preserves class symmetry | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 1]` | `thm1_meancam_and_mwu_trapped` | [L2610](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L2610) | **Full Adaptive Camera Barrier (Theorem 1):** `MeanCam` and fixed-schedule `MWU` are trapped on $\pm e_0$ for all rounds $T \ge 1$, with safe poles strictly dominating all guilty vectors | `[propext, Classical.choice, Quot.sound]` |

*(Plus 18 supporting algebraic/counting lemmas in lines 97–987: `signZ2_add`, `signZ2_sq`, `abs_signZ2`, `signZ2_eq_neg_one_iff`, `signZ2_eq_one_iff`, `char2_add_eq_zero_iff`, `char2_neg_eq_self`, `char2_sum_signZ2`, `char2_card_ker_mul_two`, `card_thm1Coord`, `card_thm1SafeIdx`, `dotR_comm`, `exists_ord_zero`, `thm1_params_sq`, `thm1_csk_bounds`, `sum_thm1Coord`, `thm1_uniform_classSym`.)*

---

### Pillar 2 — `[WALL 2]` Oblivious Camera Bank Exponential Lower Bound (Lemma 2 & Theorem 2)

| Tag | Lean Declaration | Line | Mathematical Summary | Axioms |
| :--- | :--- | :---: | :--- | :--- |
| `[WALL 2]` | `lemma2_spherical_cap_exp_bound` | [L2672](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L2672) | Exact spherical-cap concentration factor $(1 - t^2)^{(d-1)/2} \le \exp(-(d-1)t^2/2)$ | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 2]` | `cosh_le_exp_half_sq` | [L2688](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L2688) | Elementary sub-Gaussian inequality $\cosh x \le \exp(x^2/2)$ for all $x \in \mathbb{R}$ | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 2]` | `rademacher_mgf_eq_prod` / `rademacher_mgf_le` / `rademacher_tail_card_le` | [L2758](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L2758), [L2781](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L2781), [L2809](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L2809) | Exact finite Rademacher sub-Gaussian MGF identity and Chernoff tail bound: $|\{\sigma \in \{\pm 1\}^\iota : |\langle \sigma, a \rangle| \ge \tau\}| \le 2 \cdot 2^{|\iota|} \exp(-\tau^2 / (2\|a\|_2^2))$ | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 2]` | `thm2_exists_good_sign_flip` | [L2904](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L2904) | **Combinatorial Union Bound:** For any oblivious camera bank $W$ of size $|W| < \frac{\exp(\frac{9}{32}\sqrt{R-3})}{8(R-3)}$, there exists a diagonal orthogonal sign-flip $\sigma \in \{\pm 1\}^d$ simultaneously evading all $w \in W$ on all MUB columns | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 2]` | `thm2_strict_safety` / `thm2_neg_fraction_gt_half` | [L3214](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L3214), [L3413](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L3413) | Every sign-flipped Theorem 2 instance is strictly safe and retains negative fraction $> 50\%$ | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 2]` | `thm2_oblivious_tilts_strictly_safe_U` | [L3606](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L3606) | Every horizontal-small camera in the bank (and every tilt with $e_0$) fails to expose any guilty vector | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 2]` | `thm2_oblivious_bank_exp_lower_bound` | [L3789](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L3789) | **Main Theorem 2 (`2^{Θ(√R)}` Lower Bound):** Any oblivious bank separating every MUB decoy instance in $\mathbb{R}^R$ ($R = q^2 + 3$, $q = 2^m \ge 32$) must satisfy $|W| \ge \exp\!\left(\frac{9}{32}\sqrt{R-3}\right) / (8(R-3))$ | `[propext, Classical.choice, Quot.sound]` |

*(Plus 4 helper lemmas: `signFlip_dot` [L2872](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L2872), `mub_hadamard_sq_sum` [L2881](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L2881), `thm2_params_sq` [L3098](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L3098), `card_thm2SafeIdx` [L3146](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L3146).)*

---

### Pillar 3 — `[WALL 3]` Fixed-Step Rounding Fragility on Full-Rank `THR ∘ THR` (Proposition 3)

| Tag | Lean Declaration | Line | Mathematical Summary | Axioms |
| :--- | :--- | :---: | :--- | :--- |
| `[WALL 3]` | `g5_macro_staircase` / `g5_slab_card_eq_half` | [L3990](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L3990), [L4050](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L4050) | Macro-gate staircase equals $r$ on the middle slab ($2^{n-1}$ inputs = exact $50\%$) and $r+1$ elsewhere | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 3]` | `prop3_exact_gap_separation` | [L4129](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L4129) | Exact `G5` YES/NO gap: $C_{\text{YES}}$ accepts $100\%$ of $\{0,1\}^n$ ($2^n$ inputs), while $C_{\text{NO}}$ accepts exactly $50\%$ ($2^{n-1}$ inputs) | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 3]` | `prop3_top_gate_regular` | [L4200](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L4200) | Top threshold gate has uniform $\ell_2$-regularity (every gate weight $w_g$ satisfies $|w_g| / \|w\|_2 \le 1 / \sqrt{2r}$) | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 3]` | `prop3_gates_affine_independent` / `prop3_cov_pos_def` | [L4230](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L4230), [L4379](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L4379) | The $3r$ bottom threshold gates are affinely independent on $\{0,1\}^n$, making their uniform-input covariance matrix strictly positive definite | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 3]` | `roundStep_micro_eq_zero` / `prop3_weight_rounding_collapse_iff` | [L4403](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L4403), [L4419](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L4419) | **Exact Rounding Collapse Criterion:** Whenever $\eta > 2 u_{\max}$, micro weights round to $0$, and weight-only rounding collapses $\tilde C_{\text{YES}} \equiv \tilde C_{\text{NO}}$ pointwise **if and only if** neither $r \tilde M$ nor $(r+1)\tilde M$ lies in $[\theta_{\text{YES}}, \theta_{\text{NO}})$ | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 3]` | `prop3_concrete_g5_witnesses` | [L4508](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L4508) | **Concrete Integer-Micro-Weight Witnesses** ($r=4, n=14, M=10^6, u=[1,1,1,1]$): certifies simultaneous weight-only AND joint collapse at $\eta = 350{,}000$, and preservation at $\eta = 800{,}000$ (upper-plateau witness) and $\eta = 250{,}000 = M/4$ | `[propext, Classical.choice, Quot.sound]` |

*(Plus 5 bit-encoding & cut-ordering helpers: `binVal_lt` [L3819](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L3819), `binVal_natToBits` [L3833](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L3833), `natToBits_binVal` [L3871](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L3871), `g5_cut_bounds` [L3921](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L3921), `g5_cut_strictMono` [L3934](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L3934).)*

---

### Pillar 4 — `[WALL 4]` Breaking Pure MVEE & `[ADVANCE 1]` Combined `SVD ↔ MVEE` Duality

| Tag | Lean Declaration | Line | Mathematical Summary | Axioms |
| :--- | :--- | :---: | :--- | :--- |
| `[WALL 4]` | `mvee_basis_exact_optimality` | [L4573](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L4573) | **Exact John/MVEE Optimality Theorem:** For any basis $S$ of $\mathbb{R}^\iota$, $H_0 = (S^{-1})^\top S^{-1} \succ 0$ encloses every basis column with equality $s_j^\top H_0 s_j = 1$ and maximizes $\det A$ over ALL enclosing ellipsoids $A \succ 0$ ($\det A \le \det H_0$) | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 4]` | `wall4_origin_mvee_exact` | [L4723](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L4723) | Exact closed-form Origin-MVEE of the balanced acute safe shell in $\mathbb{R}^{m+1}$ and exact Mahalanobis norm $(r_g/r_s)^2 + \frac{2 c_g^2}{c_s^2 (m+1)^2}$ for any guilty cloud vector | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 4]` | `wall4_affine_mvee_exact` | [L4848](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L4848) | Exact closed-form Affine-MVEE (via homogeneous lifting into $\mathbb{R}^{m+2}$) of the balanced acute safe shell + pole, with exact Mahalanobis norm $\left(\frac{c_g - c_s}{1 - c_s}\right)^2 + \left(\frac{r_g}{r_s}\right)^2 + \frac{2}{(m+1)^2}\left(\frac{1 - c_g}{1 - c_s}\right)^2$ | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 4]` | `wall4_concrete_d64_mvee_barriers` | [L4993](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L4993) | **Breaking Pure MVEE at $d = 64$ ($m = 8$, $c_s = 0.36$):** Both equilateral triangle (**$> 59.6\%$ negative**, $c_g = 0.54$) and rank-1 Hadamard (**$> 81.1\%$ negative**, $c_g = 0.68$) clouds sit strictly inside **BOTH** Origin-MVEE and Affine-MVEE (`< 1`)! | `[propext, Classical.choice, Quot.sound]` |
| `[ADVANCE 1]` | `finite_cantelli_ineq` | [L5035](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L5035) | **Finite One-Sided Cantelli Inequality:** For any zero-mean $Z : \iota \to \mathbb{R}$ and $t > 0$, $\mathbb{P}[Z \le -t] \le \sigma^2 / (\sigma^2 + t^2)$ | `[propext, Classical.choice, Quot.sound]` |
| `[ADVANCE 1]` | `finite_cantelli_gt_half_lt_var` | [L5111](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L5111) | **$> 50\%$ Negative Mass Ceiling:** $\mathbb{P}[Z < -t] > 1/2 \implies t^2 < \sigma^2$ | `[propext, Classical.choice, Quot.sound]` |
| `[ADVANCE 1]` | `isotropic_cross_second_moment` | [L5137](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L5137) | Exact cross-second-moment identity for two $k$-isotropic clouds on an orthogonal projection $P$ ($\operatorname{tr} P = k$): $\mathbb{E}[\langle A_i, B_j \rangle] = 0$ and $\mathbb{E}[\langle A_i, B_j \rangle^2] = 1/k$ | `[propext, Classical.choice, Quot.sound]` |
| `[ADVANCE 1]` | `isotropic_parseval_peak` | [L5202](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L5202) | **Parseval Peak Lemma:** For any unit $w \in \operatorname{im}(P)$, $\exists i$ with $\langle w, A_i \rangle^2 \ge 1/k$ | `[propext, Classical.choice, Quot.sound]` |
| `[ADVANCE 1]` | `svd_mvee_parseval_cantelli_duality` | [L5255](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L5255) | **Main Hybrid Geometric Advance (`SVD ↔ MVEE` Duality):** For ANY zero-mean $k$-isotropic guilty block with $> 50\%$ negative mass: (1) $c_g^2 / r_g^2 < 1/\sqrt{k}$; (2) `SVD` stealth forces $d < k + \sqrt{k}$; (3) on any flat safe shell with $(c_s/r_s)(c_g/r_g) \ge 1/\sqrt{k}$, unconditionally $r_s < r_g$ (exposed to `MVEE`)! | `[propext, Classical.choice, Quot.sound]` |

---

### Pillar 5 — `[WALL 5]` Frobenius Sign-Rank Real Wall (OpenAI Act II $\varepsilon < 1/3$ Obstruction)

| Tag | Lean Declaration | Line | Mathematical Summary | Axioms |
| :--- | :--- | :---: | :--- | :--- |
| `[WALL 5]` | `wall5_tri4_frob_and_det` | [L5406](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L5406) | The $4 \times 4$ upper-triangular $\pm 1$ matrix $Y_4$ satisfies $\|Y_4\|_F^2 = 16$, $\|Y_4\|_F = 4$, and $\det Y_4 = 8$ (full real rank 4) | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 5]` | `wall5_tri4_sign_rank_le_two_and_witness_error` | [L5421](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L5421) | $Y_4$ has exact sign-rank $\le 2$ via $Z_{ij} = j - i + 1/2$, yet every scalar multiple $\alpha Z$ has relative squared Frobenius error $\ge 5/16$ ($\varepsilon \ge \sqrt{5}/4 > 1/3$) | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 5]` | `wall5_tri4_gram_ge_identity` | [L5442](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L5442) | Exact 4-square rational $LDL^\top$ Cholesky identity proving $\|Y_4 w\|_2^2 \ge \|w\|_2^2$ for all $w \in \mathbb{R}^4$ (singular value floor $\sigma_{\min}(Y_4) \ge 1$) | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 5]` | `wall5_bessel_frob_lower_bound` | [L5460](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L5460) | Finite Bessel inequality on $\mathbb{R}^4$: for any two orthonormal vectors $w_1, w_2$ and any $4 \times 4$ matrix $A$, $\|A w_1\|_2^2 + \|A w_2\|_2^2 \le \|A\|_F^2$ | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 5]` | `wall5_exists_two_orthonormal_perp` | [L5492](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L5492) | Explicit constructive Gram–Schmidt proof that any two vectors $v_1, v_2 \in \mathbb{R}^4$ admit two orthonormal vectors $w_1, w_2 \in \{v_1, v_2\}^\perp$ | `[propext, Classical.choice, Quot.sound]` |
| `[WALL 5]` | `wall5_frobenius_sign_rank_real_wall` | [L5603](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track4.lean#L5603) | **Main Wall 5 (Universal Frobenius Sign-Rank Obstruction):** For EVERY rank-$\le 2$ real matrix $Z \in \mathbb{R}^{4 \times 4}$, $\|Y_4 - Z\|_F^2 \ge 2$, relative Frobenius error $\varepsilon = \|Y_4 - Z\|_F / \|Y_4\|_F > 1/3$, and OpenAI's Act II rigidity exponent $\theta_{\mathrm{ATG}}(\varepsilon) = 1 - \log_2(1 + 3\varepsilon) < 0$! | `[propext, Classical.choice, Quot.sound]` |

---

## Complete `#print axioms` Verification Log

Executed on the full file via `lake env lean --stdin` (appending `#print axioms RhoFloor.Frontier.Track4.<thm>` for all 98 `theorem` declarations):

```text
VERIFIED ALL 98 THEOREMS! all_ok=True
Exit code: 0
```

Selected principal theorem axiom outputs:
```text
'RhoFloor.Frontier.Track4.lemma1_cross_gram_neg_count_row' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track4.lemma1B_cross_gram_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track4.thm1_neg_fraction_gt_half_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track4.thm1_q8_M72_gt_5467' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track4.thm1_q8_limit_nine_sixteenths' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track4.thm1_all_svd_and_tilts_strictly_safe_U' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track4.thm1_meancam_and_mwu_trapped' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track4.lemma2_spherical_cap_exp_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track4.thm2_oblivious_bank_exp_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track4.prop3_exact_gap_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track4.prop3_cov_pos_def' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track4.prop3_weight_rounding_collapse_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track4.prop3_concrete_g5_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track4.mvee_basis_exact_optimality' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track4.wall4_origin_mvee_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track4.wall4_affine_mvee_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track4.wall4_concrete_d64_mvee_barriers' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track4.finite_cantelli_ineq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track4.svd_mvee_parseval_cantelli_duality' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track4.wall5_tri4_sign_rank_le_two_and_witness_error' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track4.wall5_frobenius_sign_rank_real_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
```
*(All other 77 theorems in `Track4.lean` were checked in the same run; 75 depend on `[propext, Classical.choice, Quot.sound]` and 2 pure char-2 field helpers `char2_add_eq_zero_iff`, `char2_neg_eq_self` depend only on `[propext, Quot.sound]`.)*
