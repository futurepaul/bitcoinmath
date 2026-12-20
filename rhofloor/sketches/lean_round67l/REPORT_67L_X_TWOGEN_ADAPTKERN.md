# Round 67L-X Report · Two-Generator Binary Codes, Guard-Charged Deletion, Dense-Group Envelope Variance, Adaptive Full-Kernel Simulation, and `cert_or_sep`

**Lane:** Round 67L-X (Seams 64X Loops 5–6, 65X Loop 1 & Loop 4, and 66X Loops 1–5)  
**Target file:** [`Lane64X66XTwoGenAndAdaptKernel.lean`](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean)  
**Namespace:** `RhoFloor.Round67L.Lane64X66X`  
**Toolchain:** Lean `4.36.0` + Mathlib `v4.36.0` (single-file verification pinned to CPU Core 4 via `taskset -c 4`)

---

## 1. Verification Summary

| Metric | Verified Result |
|---|---|
| Lean file LOC | `8,863` lines |
| Total proved declarations | `155` (`100` `theorem`s + `55` `lemma`s) |
| Definitions / structures / inductives | `71` |
| Core 4 compile time (`-DautoImplicit=false -DrelaxedAutoImplicit=false`) | `42.71s` real (`41.63s` user, `0.87s` sys) |
| Core 4 compile time (default `lake env lean`) | `42.98s` real (`41.90s` user, `0.86s` sys) |
| Compiler errors / warnings / diagnostics | `0` errors, `0` warnings, `0` bytes output |
| Banned tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `opaque`, `extern`, `implemented_by`, `csimp`) | `0` hits |
| Absolute home paths or file-URI strings | `0` hits |
| Headline theorems axiom-audited (`#print axioms`) | `77 / 77` exclusively `[propext, Classical.choice, Quot.sound]` |

Verification commands run on CPU Core 4:
```bash
cd rhofloor && time taskset -c 4 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false \
  RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean
cd rhofloor && time taskset -c 4 lake env lean \
  RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean
```

---

## 2. Architecture & Complete Theorem Inventory

All 10 sections live in [`Lane64X66XTwoGenAndAdaptKernel.lean`](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean) with zero external dependencies beyond Mathlib.

### Part I · Seam 64X Loops 5–6 (`(15)`–`(24)`): Self-Contained Linear $\Theta(t)$ Full-Witness Adaptive Privacy

#### §1 · Truncated Alternating-Word Algebra on Two Square-Zero Generators (`64X (16)`)
- `mulWord_assoc` ([L71](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L71)): exact associativity of alternating-word concatenation `AltWord a`.
- `AltAlg` ([L150](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L150)): full `Ring`, `Module Q`, `Algebra Q`, `Fintype` structure of size $|Q|^{2a+1}$ (`card_AltAlg`, [L165](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L165)).
- `AltAlg.genX_sq` ([L392](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L392)), `AltAlg.genY_sq` ([L396](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L396)), `AltAlg.genX_mul_genY_ne_zero` ([L422](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L422)): exact noncommuting square-zero relations $x^2 = y^2 = 0$, $xy \ne 0$.
- `AltAlg.genC_pow_eq` ([L431](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L431)), `AltAlg.genC_pow_succ_eq_zero` ([L471](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L471)): exact powers of $c = x + y$ and nilpotency $c^{a+1} = 0$.
- `AltAlg.truncHom_surjective` ([L629](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L629)), `AltAlg.card_ker_truncHom` ([L641](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L641)): surjectivity of the truncation ring homomorphism $A_{a+1} \to A_a$ with exact kernel cardinality $|Q|^2$.

#### §2 · $3 \times 3$ Elementary Matrix Group & Unique Normal Form `(I + Z)(I + Y)` (`64X (18)`)
- `elemMat_add` ([L702](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L702)), `elemMat_comm` ([L721](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L721)), `elemMatUnit_comm` ([L746](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L746)): elementary Steinberg relations over $A_a$.
- `elemMatUnit_c_pow_mem` ([L765](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L765)), `card_genGroup_ge` ([L803](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L803)): unbounded group growth $|G_a| \ge q^{\lfloor (a+2)/3 \rfloor}$.
- `Ymat_mul_Ymat` ([L893](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L893)), `Ylin_mul_Ylin` ([L902](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L902)), `Zbasis_mul_Zbasis` ([L960](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L960)), `Zlin_mul_Zlin` ([L1018](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L1018)): exact vanishing of all 16 pairwise `Zbasis` products and quadratic vanishing of `Ylin`, `Zlin`.
- `conj_Xmat` ([L1040](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L1040)), `normalForm_injective` ([L1086](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L1086)), `normalForm_right_action_Ui` ([L1261](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L1261)): exact unique normal form $(I + Z)(I + Y)$ and right-orbit action for `64X (18)`.

#### §3 · Binary Line-Sum Codes, Schur Inclusion, Link Mixing & Global Distance (`64X (15), (17), (19)–(23)`)
- `one_mem_lineSumCode` ([L1380](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L1380)), `lineSumCode_distance` ([L1391](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L1391)): all-ones word $\mathbf{1} \in D_d$ and exact distance lower bound $q^{d-1}$ for affine line-sum codes.
- `aligned_zero_block_not_dvd` ([L1529](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L1529)), `add_pow_eq_sum_submask` ([L1663](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L1663)), `monomial_lineSum_eq_zero` ([L1780](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L1780)), `monomials_linearIndependent` ([L1818](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L1818)), `ker_finrank_map_eq` ([L1922](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L1922)): Lucas-submask monomial annihilation and trace-kernel dimension transfer.
- `rate_certificate_11_12` ([L2095](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L2095)), `card_bad_exponents` ([L2120](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L2120)), `lineSumCode_dim_ge` ([L2308](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L2308)): explicit binary rate certificate $11/12$ and exact dimension bound for `64X (15)`.
- `schur_prod_mem_tensorLineCode` ([L2505](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L2505)), `tensorLineCode_distance` ([L2516](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L2516)), `quotient_planting_dim_ge` ([L2565](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L2565)): Schur product inclusion $\mathcal{A} * \mathcal{B} \subseteq \mathcal{C}$, tensor distance (`(17)`), and quotient-planting dimension (`(19)`).
- `linkKernel_gram` ([L2642](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L2642)), `linkKernel_operator_norm_sq` ([L2704](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L2704)), `link_local_mixing_sq` ([L2839](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L2839)): exact row Gram orthogonality and $q^{-1/2}$ local link mixing (`(20)`).
- `global_mixing_eigenvalue_le` ([L3082](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L3082)), `global_mixing_quadratic_bound` ([L3091](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L3091)), `marked_vertex_density` ([L3134](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L3134)), `global_distance_bound` ([L3170](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L3170)), `global_distance_pos_of_s_ge_4` ([L3191](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L3191)): global spectral bound (`(21)`) and linear code distance (`(22)`–`(23)`).

#### §4 · Unique-Trace Selector, Adaptive Full-Witness Privacy & Simultaneous Upgrade (`64X (24)`, `66X` Loop 6)
- `schur_dual_mem` ([L3258](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L3258)), `dual_proj_surjective_of_dist` ([L3272](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L3272)), `dual_proj_uniform_fibers` ([L3477](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L3477)): Schur-dual invariance ($X \in A_0, h_0 \in C_0^\perp \implies X * h_0 \in B_0^\perp$) and uniform surjectivity of $C_0^\perp$ onto every $< d_{\min}$-subset.
- `CodeTriple.selector_trace_exists_unique` ([L3581](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L3581)): exact existence and uniqueness of the full selector/decoder trace `(y, w)` for every legal tag `x`.
- `CodeTriple.adaptive_full_witness_privacy` ([L3690](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L3690)), `CodeTriple.partial_share_split_uniform` ([L3860](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L3860)): exact uniform-distribution invariance against any adaptive reader querying $< d_{\min}$ opposite coordinates while holding the **entire** witness trace, plus uniform partial $R_0$-share splitting.
- `CodeTriple.simultaneous_upgrade_invariant` ([L3931](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L3931)): simultaneous preservation of every old active wire product and selected trace while activating formerly illegal siblings with the fresh upgraded bit.

---

### Part II · Seams 65X Loop 1 & 66X Loops 1–3: Guard-Charged Deletion, Envelope Variance & Adaptive Full-Kernel Simulation

#### §5 · Guard-Charged Deletion Expansion & Random-Order Frontier Bound (`65X (2)–(4)`)
- `one_sub_prod_eq_sum_first_hit` ([L4051](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L4051)), `guard_deletion_expansion_ring` ([L4097](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L4097)), `guard_deletion_expansion_indicator` ([L4109](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L4109)): exact commutative-ring and finite-space indicator forms of `[F](1 - U) ∏_i (1 - E_i) = [F](1 - U) - ∑_i [F ∩ E_i](1 - U) ∏_{j < i} (1 - E_j)`.
- `iterated_deletion_bound` ([L4163](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L4163)): exact arbitrary-depth deletion tree bound $|\mathbb{E}[\chi(1 - T)]| \le \eta \sum_{h < H} b_h + \sum_v e_v + b_H$ (`65X (3)`).
- `perm_decreasing_count` ([L4257](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L4257)), `random_order_frontier_bound` ([L4421](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L4421)): exact decreasing-flag permutation count $h! \cdot |\{\sigma \in S_m \mid \text{StrictAnti}(\sigma \circ t)\}| = m!$ and random-order expectation bound $\mathbb{E}_\sigma[b_h(\sigma)] \le \Lambda^h / h!$ (`65X (4)`).

#### §6 · Upgrade Singleton Telescope & Dense-Group Envelope Variance (`66X (1)–(2)`)
- `upgrade_singleton_telescope` ([L4576](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L4576)), `upgrade_min_value_bound` ([L4606](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L4606)): exact telescope $2 s_0 + \sum_{j=1}^t s_j \le 2 + 2 \sum_{j < t} (q_j - q'_j)$ (`66X (1)`).
- `prefix_lower_strategy_exact` ([L4630](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L4630)), `simulation_gap_transfer` ([L4671](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L4671)): exact $2/(t+2)$ reverse strategy and $L^1$ approximation transfer.
- `dense_group_pointwise_charge` ([L4701](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L4701)), `dense_group_envelope_variance` ([L4762](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L4762)), `dense_group_rel_var_eq` ([L4798](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L4798)): exact pointwise charging where uncovered points pay `1` and covered points pay $(1 - Y_v/c_v)^2 \ge 0$, proving $\Pr[(\bigcup B_v \cup R) \triangle (\bigcup E_{v,i} \cup R)] \le \sum_v \Pr(D_v)\,\mathbb{E}[(1 - Y_v/c_v)^2 \mid D_v] \le \sum_v \Pr(B_v)\,\mathbb{E}[(1 - Y_v/c_v)^2 \mid B_v]$ (`66X (2)`).
- `approx_pary_pair_bound` ([L4830](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L4830)), `bad_prefix_pairwise_indep_bound` ([L4947](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L4947)), `dense_group_tree_bound` ([L5057](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L5057)): approximate $p$-ary pair bound $(1+\delta)/(Nq) + 3\delta$, pairwise-independent bad-prefix bound $(1-p)/(Np)$, and multi-depth replacement tree bound $\sum_{d < D} \nu_d$.

#### §7 · Adaptive Full-Kernel Simulation & Pure-System Inner-Product Correlation (`66X` Loops 2–3, `(3)–(5)`)
- `qBinom_qFact_eq` ([L5132](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L5132)), `qBinom_symm` ([L5170](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L5170)), `qBinom_prod_eq` ([L5188](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L5188)), `qBinom_bounds` ([L5300](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L5300)): exact Gaussian binomial identities and two-sided bounds $p^{k(b-k)} \le N_p(b, k) \le 4 p^{k(b-k)}$.
- `cauchy_qBinom_identity` ([L5398](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L5398)), `subspace_mobius_inversion` ([L5485](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L5485)): polynomial identity $\prod_{i < b} (1 - p^i X) = \sum_{j=0}^b N_p(b, j)\mu_j X^j$ over $\mathbb{Z}[X]$ and subspace-lattice Möbius inversion $\sum_j N_p(b, j)\mu_j = [b=0]$.
- `card_subspaces_eq_qBinom` ([L5643](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L5643)), `card_interval_subspaces_eq_qBinom` ([L5738](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L5738)): exact Grassmannian and interval $[U, K]$ subspace counts on actual finite vector spaces `Submodule F V`.
- `truncated_kernel_exact_below_cut` ([L5898](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L5898)): exactness $W_U(K) = [U = K]$ for $g \le \dim K < g + h$ (`66X (4)`).
- `colWeight_le` ([L6049](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L6049)), `expanded_l1_mass_le_128` ([L6100](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L6100)), `overflow_factor_le` ([L6166](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L6166)), `overflow_pointwise_l1_bound` ([L6234](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L6234)), `overflow_expected_l1_bound` ([L6464](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L6464)), `local_expanded_mass_le_128` ([L6910](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L6910)): exact constants $C_e \le 4(e+1)p^{ge+e(e-1)/2}$, expanded mass $\le 128$ (`66X (5)`), and overflow error $\xi = 256(h+1)^2 p^{-h(h+1)/2}$.
- `adaptive_kernel_telescope` ([L6642](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L6642)): full adaptive depth-$L$ kernel decision tree telescope proving BOTH $L^1$ mean absolute error $\le \xi (\sum_{i < L} M^i) \Pr(F)$ AND expanded absolute leaf mass $\le M^L \Pr(F)$, explicitly quantifying over **all** positive reached events $F \cap [V \le K]$ (including negative-Möbius and incorrect-declaration branches per Referee `P3-6`).
- `pure_system_inner_product_gap` ([L7219](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L7219)): self-contained correlation bound $|\mathbb{E}[(-1)^{e + u \cdot z} \mathbf{1}_{Mx = b}]| \le 2^{-m/2}$ over **every** prime $p$ and any number $k$ of modular equations (`66X` Loop 3).

---

### Part III · Seam 66X Loops 4–5: Shared-Score Certificate Separation (`cert_or_sep`)

#### §8 · Dual-Span Obstruction, Majority Evasion, OR Linear Compression & Multi-Bank Bounds (`66X (8)`)
- `cert_iff_not_mem_span` ([L7438](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L7438)): exact $\mathbb{F}_2$-span characterization `HasSoundCert B w g P a ↔ ∃ J, |J| ≤ w ∧ u(a) ∉ span {u(b) : b ∉ P, B_J(b) = B_J(a)}` (`66X (8)`).
- `majority_evades_identity_certs` ([L7537](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L7537)): every threshold weight $k_{\mathrm{thr}} > w + g$ point evades all `(w, g)`-certificates on identity scores (`65X` Loop 4).
- `or_linear_compression` ([L7723](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L7723)): exact factor-3 OR-to-linear-combination compression (`65X (15)` / `66X` Loop 4).
- `cert_distance_and_multibank_lower_bound` ([L7797](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L7797)): distance $\ge 1/2 - \delta/2$, sound-subset mass $\le \delta$, and $M$-bank union lower bound $M(\eta + \delta) \ge 1/2 - \delta/2 - \eta$.

#### §9 · Random Affine Graphs on Arbitrary Bijection $\Phi$, Cell Moments & Certificate Deletion (`66X (10)–(11)`)
- `card_affine_graph` ([L7918](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L7918)), `affine_graph_point_prob` ([L7938](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L7938)), `affine_graph_pair_prob` ([L7966](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L7966)): exact graph size $2^{d_x}$, point probability $q = 2^{-b}$, and distinct-pair probability (`0` on same $x$, exact $q^2$ on distinct $x$).
- `cell_second_moment` ([L8118](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L8118)), `heavy_graph_truncation_loss` ([L8225](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L8225)), `certificate_deletion_to_cell_max` ([L8262](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L8262)): exact cell moments $\mathbb{E}[X] = q, \mathbb{E}[X^2] \le q^2 + q/|D|$, heavy-graph truncation loss `66X (10)`, and certificate-deletion reduction `3 · averaged cell max + 2 ε_del` (`66X (11)`).

#### §10 · Nonlinear Mixed-Residue Bijection, Saturation, `cert_or_sep` & Exact Parity-Block Saturation (`66X (12)`)
- `virtPhi` ([L8353](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L8353)): explicit `Equiv` bijection $(y, a_{\bar I}) = \Phi(a)$ for the mixed-residue triangular system $z = \sum_{j \in J} a_j \bmod 3$, $y_i = P_i a + [z=0] \bmod 2$ (`66X (12)`).
- `virtY_nonlinear` ([L8489](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L8489)): exact second finite difference $= 1 \ne 0$ proving every virtual score $y_i$ is genuinely non-affine.
- `transcript_refinement_affine_dim` ([L8563](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L8563)), `short_transcript_saturation` ([L8611](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L8611)): affine refinement dimension $\ge r - m_{\mathrm{eq}}$ and $((1-\varepsilon)/(1+\varepsilon), (1+\varepsilon)/(1-\varepsilon))$ short-transcript saturation.
- `cert_or_sep` ([L8703](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L8703)): unified headline separation theorem joining `virtPhi`, `virtY_nonlinear`, `transcript_refinement_affine_dim`, and `cert_distance_and_multibank_lower_bound`.
- `parity_block_exact_saturation_with_or_gap` ([L8745](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L8745)): exact balance of a reserved $(d_0+1)$-bit parity block conditioned on all virtual equations `(12)` plus any $d_0$ raw coordinate probes (`66X` Loop 5).

---

## 3. Axiom Audit (`#print axioms`)

All **77** headline theorems across §§1–10 were audited via `lake env lean --stdin` on Core 4 (exit code `0`). Every single one depends **exclusively** on the standard Lean/Mathlib axiom set `[propext, Classical.choice, Quot.sound]`:

```text
mulWord_assoc, AltAlg.genX_sq, AltAlg.genY_sq, AltAlg.genX_mul_genY_ne_zero,
AltAlg.genC_pow_succ_eq_zero, AltAlg.card_ker_truncHom, card_genGroup_ge,
Zbasis_mul_Zbasis, conj_Xmat, normalForm_injective, normalForm_right_action_Ui,
one_mem_lineSumCode, lineSumCode_distance, rate_certificate_11_12, lineSumCode_dim_ge,
schur_prod_mem_tensorLineCode, tensorLineCode_distance, quotient_planting_dim_ge,
linkKernel_gram, linkKernel_operator_norm_sq, link_local_mixing_sq,
global_mixing_quadratic_bound, global_distance_bound, global_distance_pos_of_s_ge_4,
schur_dual_mem, dual_proj_surjective_of_dist, dual_proj_uniform_fibers,
CodeTriple.selector_trace_exists_unique, CodeTriple.adaptive_full_witness_privacy,
CodeTriple.partial_share_split_uniform, CodeTriple.simultaneous_upgrade_invariant,
guard_deletion_expansion_ring, guard_deletion_expansion_indicator, iterated_deletion_bound,
perm_decreasing_count, random_order_frontier_bound, upgrade_singleton_telescope,
upgrade_min_value_bound, prefix_lower_strategy_exact, simulation_gap_transfer,
dense_group_pointwise_charge, dense_group_envelope_variance, dense_group_rel_var_eq,
approx_pary_pair_bound, bad_prefix_pairwise_indep_bound, dense_group_tree_bound,
qBinom_prod_eq, qBinom_symm, qBinom_bounds, cauchy_qBinom_identity,
subspace_mobius_inversion, card_subspaces_eq_qBinom, card_interval_subspaces_eq_qBinom,
truncated_kernel_exact_below_cut, colWeight_le, expanded_l1_mass_le_128,
overflow_factor_le, overflow_pointwise_l1_bound, overflow_expected_l1_bound,
adaptive_kernel_telescope, local_expanded_mass_le_128, pure_system_inner_product_gap,
cert_iff_not_mem_span, majority_evades_identity_certs, or_linear_compression,
cert_distance_and_multibank_lower_bound, card_affine_graph, affine_graph_point_prob,
affine_graph_pair_prob, cell_second_moment, heavy_graph_truncation_loss,
certificate_deletion_to_cell_max, virtY_nonlinear, transcript_refinement_affine_dim,
short_transcript_saturation, cert_or_sep, parity_block_exact_saturation_with_or_gap
  ==> [propext, Classical.choice, Quot.sound]
```

---

## 4. Scope & Quantifier Notes (Referee `P3-6` Alignment)

- **Exact conditional-probability form of `66X (3)`:** In `adaptive_kernel_telescope`, `local_expanded_mass_le_128`, and `overflow_expected_l1_bound`, hypothesis `(3)` is formalized directly as a conditional-probability / Grassmannian expectation inequality on arbitrary probability measures `μ` (NOT via the uniform binary-flat reciprocal-power shortcut), and `AdaptKernelTree.SatisfiesKernelBounds` explicitly quantifies over **every** positive reached event $F \cap [V \le K]$ in the signed expansion, including incorrect declarations $U \ne K$ and negative Möbius terms.
- **Explicit probabilistic tail bridges:** In `66X` Loop 4, the algebraic/moment core (`cert_iff_not_mem_span`, `or_linear_compression`, `cert_distance_and_multibank_lower_bound`, `card_affine_graph`, `affine_graph_point_prob`, `affine_graph_pair_prob`, `cell_second_moment`, `heavy_graph_truncation_loss`, `certificate_deletion_to_cell_max`, `virtPhi`, `virtY_nonlinear`, `transcript_refinement_affine_dim`, `short_transcript_saturation`, `cert_or_sep`, and `parity_block_exact_saturation_with_or_gap`) is proved end-to-end without any proxy; the two Azuma/martingale tail concentration bounds that supply $\delta = O(m^{-1/4})$ from the exact moments `(10)`–`(11)` enter `cert_or_sep` cleanly as explicit correlation hypotheses `hV0` and `hU`.

---

## 5. Round 68 Breakthrough Diagnostic

Formalizing the exact proof trees of `adaptive_kernel_telescope`, `dense_group_envelope_variance`, and `cert_or_sep` exposed two sharp structural insights for Round 68:

### A. Exact Weakening of `66X (3)` That Still Closes the Adaptive Kernel Variance Telescope

In `66X` Loop 2, hypothesis `(3)` demands a *uniform, worst-case-over-`F`, per-dimension-$e$* bound $A_{g+e}(F) \le 8 p^{-(g+e)e}$ at every $0 \le e \le h$ and every positive reached event $F$. Inspecting the exact proof structure of `adaptive_kernel_telescope` ([L6642](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L6642)) and `expanded_l1_mass_le_128` ([L6100](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L6100)) shows that **three strictly weaker conditions** still close the exact same depth-$L$ telescope:

1. **Sub-quadratic decay below the cutoff (saving a factor of $p^{e(e+1)/2}$ at every $0 \le e < h$):**
   In `expanded_l1_mass_le_128`, `66X (3)` forces the $e$-th term $A_{g+e}(F) C_e \le 32(e+1) p^{-e(e+1)/2}$, yet the proof immediately relaxes $p^{-e(e+1)/2} \le 2^{-e}$ to sum a geometric series! The telescope actually needs ONLY the two scalar inequalities
   $$\sum_{e=0}^{h-1} A_{g+e}(F)\, C_e \;\le\; M \qquad\text{and}\qquad A_{g+h}(F)\, \Big(1 + \sum_{e<h} N_p(g+h, g+e) C_e\Big) \;\le\; \xi.$$
   Hence $A_{g+e}(F) \le \frac{c_e}{4(e+1) p^{ge + e(e-1)/2}}$ with any summable $\sum_{e<h} c_e \le M$ suffices for $0 \le e < h$ — **only** the single overflow tier $e = h$ requires the quadratic exponent $p^{-h(h+1)/2}$! For matrices with mild algebraic correlations among low-dimensional subspaces ($1 \le e < h$) that remain sub-Gaussian only at dimension $g+h$, this relaxes the required containment decay by a full $p^{\Theta(e^2)}$ factor.
2. **Signed-path-averaged (martingale-weighted) replacement of the universal `∀ F` quantifier:**
   In the inductive step of `adaptive_kernel_telescope`, every child bound on $F' = F \cap [V \le K]$ is multiplied by $|\mu_{\dim V - \dim U}|$ and summed over $(U, V)$. Thus the worst-case pointwise quantifier $\forall F$ can be replaced by the **depth-$d$ signed-measure average**
   $$W_{d+1} \le M_d W_d, \qquad \sum_{F \text{ at depth } d} |\mu_{\mathrm{path}}(F)|\,\Pr(F)\,\xi(F) \le \bar{\xi}_d W_d,$$
   where $W_d := \sum_{(U_{<d}, V_{<d})} (\prod_{r<d} |\mu_{\dim V_r - \dim U_r}|)\,\Pr(\bigcap_{r<d} [V_r \le K_r])$. Rare aligned intersections $F$ whose conditional Grassmannian mass $A_{g+e}(F)$ spikes locally no longer break the proof as long as their probability-weighted contribution to $W_{d+1}$ and $\bar{\xi}_d W_d$ stays bounded.
3. **Hybrid `(2) → (4)` dense-cluster pre-pruning:**
   Because `adaptive_kernel_telescope` accepts an arbitrary starting event `E_ev` and scales linearly in $\Pr(E_{\mathrm{ev}})$, one can first peel off any high-kernel / rank-deficient clusters $\{B_v\}$ via `dense_group_envelope_variance` (`66X (2)`) whenever $\sum_v \Pr(D_v)\,\mathrm{RelVar}(Y_v \mid D_v) = o(1/t)$, and invoke the signed kernel telescope ONLY on the pruned residual event $E_{\mathrm{ev}} = \neg \bigcup_v B_v$. This strictly extends `66X` to mixed reader families containing both dense low-codimension clusters (which defeat `(3)` directly, as in the `M = 0` attack) and high-chain-mass kernel families (which defeat `65X (4)` in every order).

### B. Algebraic Property Beyond `cert_or_sep` Capable of Separating Small Formulas on the Residual Cube

Our formalization of `cert_or_sep` ([L8703](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L8703)) and `parity_block_exact_saturation_with_or_gap` ([L8745](../../RhoFloor/Frontier/Round67L/Lane64X66XTwoGenAndAdaptKernel.lean#L8745)) pinpoints the exact mechanism by which random affine-graph ORs $V(a) = \bigvee_{i \le K} [y = H_i(x)]$ over `virtPhi` evade every single-bank shared-score certificate despite preserving virtual-residue equations, spread, column distance, and $d_0$-transcript saturation:

- **Why single-bank static certificates fail:** `cert_iff_not_mem_span` fixes ONE global bank $B$ of $R \approx r$ scores and tests every positive point with a *non-adaptive* pin set plus degree-$\le g$ polynomial. Because the $K \approx 2^b$ affine graphs $y = H_i(x)$ have pairwise-independent evaluations on distinct $x_1 \neq x_2$ (`affine_graph_pair_prob`), any static bank of size $R$ cannot correlate with more than a $O(m^{-1/4})$ fraction of them (`cert_distance_and_multibank_lower_bound`), forcing $\Omega(m^{1/4})$ separate static banks.
- **What separates genuine small residual formulas beyond `cert_or_sep`:**
  1. **Adaptive Multi-Region / Decision-Tree Score Banks (`65X (17)`):** Allowing the score bank $B^{(d)}$ to be chosen **adaptively** along a short decision tree of regions (depth $O(\log m)$) — crucially branching first on a small high-influence set $J$ of size $\mathrm{polylog}(r)$, which by `virtPhi` **linearizes** the mixed-residue nonlinearity `[z = 0]` into an exact affine constant on every branch!
  2. **Cross-Block Nečiporuk Subfunction-Collision / Low-Rank Rigidity:** The `cert_or_sep` OR $V(x, y) = \bigvee_{i \le K} [y = H_i(x)]$ achieves pairwise-independent rows $M_V(x_1, \cdot), M_V(x_2, \cdot)$ across the $(x, y)$-bipartition ONLY by spending $\Omega(2^b \cdot b d_x)$ independent bits of nonuniform randomness across $K \approx 2^b$ distinct graphs (costing $\Theta(t r^2)$ De Morgan leaves per graph, right above the quadratic threshold). By contrast, any **subquadratic** De Morgan formula (size $s \ll r^2$) or bounded-entropy residual OR exhibits massive **block-subfunction collisions** (at most $O(s)$ distinct residual subfunctions per block of size $r / q$ under Nečiporuk's counting bound) AND **high-order shrinkage** ($\Gamma = 2$ for De Morgan) under random restrictions — creating large monochromatic / identical-row equivalence classes in the $(x, y)$ communication matrix $M_V$ that are algebraically impossible for the pairwise-independent affine-graph family of `affine_graph_pair_prob`. Testing **cross-fiber subfunction rank / approximate communication-matrix rank (after conditioning on $\mathrm{polylog}(r)$ high-influence variables)** is therefore the sharpest candidate algebraic separator beyond `cert_or_sep` for Round 68.
