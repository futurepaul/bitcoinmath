# Complete Mathematical Exposition & Theorem Concordance (`hyperbolic-covers-matmul34-res-xor`)

All theorems below are **100% formalized and machine-checked** in [`HyperbolicResXor/`](./HyperbolicResXor/) and exported through [`Solution.lean`](./Solution.lean) (zero `sorry` in `Solution.lean`, `HyperbolicResXor.lean`, and `HyperbolicResXor/`, zero warnings under `--wfail`, 100% pure Mathlib4, axioms strictly in `[propext, Classical.choice, Quot.sound]`; [`Challenge.lean`](./Challenge.lean) provides the corresponding 34 headline theorem signatures with intentional `sorry` stubs verified against `Solution.lean` by [`Audit.lean`](./Audit.lean), with zero `sorry` in definitions and zero witness leaks). Independent executable verification is provided in [`verify_track31.py`](./verify_track31.py).

---

## Section 1. Self-Contained `𝔽₄` & Universal `K`-Sound `Res(⊕)` First-Capture Seam Conservation

Implemented in [`HyperbolicResXor/Defs.lean`](./HyperbolicResXor/Defs.lean) and [`HyperbolicResXor/F4ResXorSeam.lean`](./HyperbolicResXor/F4ResXorSeam.lean):

1. **Concrete Field `𝔽₄`:** `F4 = {zero, one, omega, omega1}` with explicit addition/multiplication/inversion tables (`ω² + ω + 1 = 0`, `ω₁² + ω₁ + 1 = 0`, `Fintype.card F4 = 4`) and canonical `Algebra (ZMod 2) F4` via `F4.ofZMod2 : ZMod 2 →+* F4`.
2. **Linear Clauses, Sheets, and Varieties:** A linear literal `l = (l.coeff, l.rhs)` over `𝔽₂^n` evaluates its homogeneous linear form on any `𝔽₂`-algebra field `K` via `evalLin K l.coeff z = ∑_i toK(l.coeff_i) z_i` (keeping `l.rhs` separate), and is falsified (`isFalsified K l z`) iff `evalLin K l.coeff z = toK(l.rhs + 1)`. A clause `C = [l_1, …, l_k]` defines the falsifier sheet `sheet K C = {z ∈ K^n | ∀ l ∈ C, isFalsified K l z}`. For `F ⊆ 𝔽₂[X_0, …, X_{n-1}]`, `variety K F = {z ∈ K^n | ∀ f ∈ F, aeval z f = 0}`, and `KSoundEncoding K F Clauses` asserts `sheet K C ∩ variety K F = ∅` for every `C ∈ Clauses`.
3. **Scalar Extension, Binary Leakage, & First-Capture Seam Conservation (`sheet_mono_of_bool_sheet_mono`, `leak_res_eq`, `leak_lin_eq`, `leak_sem2_eq`, `seam_conservation_cover`):**
   Over any field extension `K / 𝔽₂`, Boolean sheet inclusion `sheet (ZMod 2) D ⊆ sheet (ZMod 2) C` transfers faithfully to `sheet K D ⊆ sheet K C` (`sheet_mono_of_bool_sheet_mono`). In the unified `GhostRefStep` calculus covering input clauses, excluded middle (`em`), `dropFalse`, Itsykson–Sokolov semantic weakening (`semWeak`, Itsykson–Sokolov 2020 §6), resolution (`res`), linear combination (`lin`), and binary semantic-linear inference (`sem2`), every ghost point `z ∈ variety K F` in any `K`-sound `GhostRefutation` is captured by the final empty clause `[]` (`sheet K [] = Set.univ`). Let `u` be the **earliest** line index in `pf.lines` with `z ∈ sheet K pf.lines[u]` (`∀ j < u, z ∉ sheet K pf.lines[j]`):
   - `u` cannot be `inputClause` (by `KSoundEncoding`), `em` (contradicting `0 ≠ 1`), `dropFalse`, or `semWeak` (excluded by `sheet_mono_of_bool_sheet_mono`).
   - Therefore `u` MUST be a **binary inference step** (`res`, `lin`, or `sem2` with parents `p, q < u`), with `z ∈ (variety K F ∩ sheet K pf.lines[u]) \ (sheet K pf.lines[p] ∪ sheet K pf.lines[q])` and some `L : Fin n → ZMod 2` satisfying `¬ isBooleanVal K (evalLin K L z)` (by `leak_res_eq`, `leak_lin_eq`, `leak_sem2_eq`).
   We formalize this exact first-capture condition as `IsFirstCaptureSeamStep K F pf.lines idx`.
4. **Boolean Input Cover & Base-Change Codimension Invariance (`refutation_inputClauses_cover_bool`, `sheet_eq_affine_and_codim_invariance`):**
   Independently on the Boolean cube `𝔽₂^n`, every `x ∈ 𝔽₂^n` is falsified by at least one input-clause line `pf.lines[u] ∈ Clauses` (`refutation_inputClauses_cover_bool`). For any linear clause `C`, whenever `z₀ ∈ sheet K C`, `sheet K C = {z | z - z₀ ∈ clauseDir K C}`, with `n - finrank K (clauseDir K C) ≤ C.length` and base-change rank invariance `finrank K (clauseDir K C) = finrank (ZMod 2) (clauseDir (ZMod 2) C)`. $\square$

---

## Section 2. Front A: `𝔽₄`-Sound `Res(⊕)` Lower Bounds via Hyperbolic & Rectangular Sheet Covers

### 2.1 Exact `b = 3` Hyperbolic `𝔽₄` Cover (`= 20`), Non-Vacuous First-Capture Seam Bound, & Unconfined Wall
- **Exact `b = 3` Classification (`f4_hyperbolic_b3_exact_cover_20`, `res_xor_f4_q3_seam_cover_ge_20`):**
  Instantiating the embedded arbitrary-field theorem `HyperbolicResXor.Proofs.hyperbolic_b3_exact_cover_general` (`HyperbolicResXor/Track20Hyperbolic.lean`, reproving the projective generator-cover theorem of **Eisfeld–Storme–Sziklai 2001**, *Minimal Covers of the Klein Quadric*, *J. Combin. Theory Ser. A* **95**(1), pp. 145–157, Thm 2.3 / Cor. 2.4, DOI `10.1006/jcta.2000.3157`, UGent record `https://biblio.ugent.be/publication/169241`) at `K = F4` (`q = 4`) gives
  $$\operatorname{cover}\!\bigl(Q_3^{-1}(0), \mathbb{F}_4\bigr) = 4^2 + 4 = 20,$$
  matched by an explicit 20-sheet linear 3-subspace cover. By `seam_conservation_cover` and `sheet_eq_affine_and_codim_invariance`, any `𝔽₄`-sound `Res(⊕)` refutation whose projected variety under an `𝔽₄`-linear map `π` surjects onto `Q_3⁻¹(0)` and whose **first-capture variety seam steps** (`IsFirstCaptureSeamStep F4 F pf.lines u`) project wholly inside `Q_3⁻¹(0)` must contain **at least `20`** distinct first-capture seam steps. Restricting confinement to first-capture seam steps is essential: once every point of `variety F4 F` has been captured by earlier lines, later derivation steps (including the final empty clause `[]` whose sheet is `Set.univ`) are not first-capture seam steps.
- **Kernel-Certified Non-Vacuity (`exists_satisfiable_confined_tblock_seam_refutation`, `exists_satisfiable_confined_q3_seam_refutation`):**
  For EVERY `t ≥ 1, b ≥ 1`, let `M = 4(tb)`, `n = M + 1`, split coordinates into real and `ω`-parts `(u_0, u_1) ∈ (𝔽₄^{2tb})²` plus a ghost variable `g`, and set
  $$F := \{ g^2 + g + 1 \} \cup \{ u_k^2 + u_k \mid k < M \} \cup \Bigl\{ \sum_{j=0}^{b-1} (x_{0,i,j} + g x_{1,i,j})(y_{0,i,j} + g y_{1,i,j}) \;\Big|\; i \in \operatorname{Fin} t \Bigr\},$$
  with `𝔽₄`-linear projection `π(u_0, u_1, g) := u_0 + ω u_1`. Over `𝔽₂`, `g² + g + 1 = 0` has no roots (`variety (ZMod 2) F = ∅`). Over `𝔽₄`, `u_k ∈ 𝔽₂` and `g ∈ {ω, ω₁}`; Frobenius `a ↦ a²` fixes `𝔽₂` and maps `ω ↦ ω₁`, so `Q_b(u_0 + g u_1) = 0 ⟺ Q_b(u_0 + ω u_1) = 0`, making `π` surject `variety F4 F` onto `(Q_b⁻¹(0))^t`. Taking `Clauses = { [g = b_0] :: pin(a) | a ∈ 𝔽₂^M, b_0 ∈ 𝔽₂ }` is `𝔽₄`-sound (since `g ∉ {0, 1}` on `variety F4 F`). Stage 1 derives every full-width Boolean-point clause `pin(a)` via a single `sem2` step from `[g = 0] :: pin(a)` and `[g = 1] :: pin(a)`, capturing EVERY point of `variety F4 F`; Stage 2 then resolves all `pin(a)` down to `[]`. Every `IsFirstCaptureSeamStep` therefore lies in Stage 1, pins all coordinates `0..M-1`, and maps under `π` to a single point of `(Q_b⁻¹(0))^t`, satisfying `hconf` identically! Specializing to `t = 1, b = 3` (`n = 13`) directly invokes `res_xor_f4_q3_seam_cover_ge_20` to yield `20 ≤ first-capture seam steps`, certifying 100% non-vacuity inside the Lean kernel.
- **Unconfined 1-Step Rim-Sealing Wall (`res_xor_f4_q3_unconfined_wall`):**
  For the Boolean-UNSAT 7-variable system `F = { Q_3(X_0..X_5), X_6² + X_6 + 1 }` with coordinate projection `π` surjecting `variety F4 F = Q_3⁻¹(0) × {ω, ω₁}` onto `Q_3⁻¹(0)`, omitting first-capture confinement permits a 3-line `𝔽₄`-sound `Res(⊕)` refutation (`[x_6 = 0]`, `[x_6 = 1]`, `[]`) with ONLY **1** first-capture seam step (`≤ 1` binary step total), whose single resolution step `[]` genuinely violates `hconf` (its projected sheet is all of `𝔽₄^6`, hitting `((1,0,0), (1,0,0))` where `Q_3 = 1 ≠ 0`). *(Stated with existential `Clauses` and `pf` in `Challenge.lean`/`Solution.lean` so `Challenge.lean` leaks zero witness; the concrete witness theorem is `HyperbolicResXor.Proofs.res_xor_f4_q3_unconfined_wall`.)* $\square$

### 2.2 Rectangular `X * Yᵀ` `𝔽₄`-Sound `Res(⊕)` Lower Bounds & `m = 2` Specialization
- **Polynomial Encoding (`rectMatmulUnsatPoly`):** Under `e := vecToMatPairEquiv F4 m b : (Fin (2mb) → F4) ≃ₗ Mat_{m×b}(F4) × Mat_{m×b}(F4)`, define `P(X, Y) := (X * Yᵀ)_{0,0}² + (X * Yᵀ)_{0,0} + 1` over `𝔽₂`. Over `𝔽₂`, `variety (ZMod 2) {P} = ∅` (`rectMatmulUnsatPoly_bool_unsat`); over `𝔽₄`, `variety F4 {P}` contains every fiber with `(X * Yᵀ)_{0,0} = ω` (`rectMatmulUnsatPoly_f4_contains_fiber`), in particular `T₀ = ω · E_{0,0}`.
- **Unconditional Width & Input-Line-Index Bounds (`res_xor_f4_rect_matmul_unconditional_width_and_count`):**
  By the embedded rectangular surjectivity theorem `HyperbolicResXor.Proofs.matmul_surjective_of_codim_le_b_sub_m_add_one` (`2 ≤ m < b`, handling strictly coupled sheets), every affine sheet of codimension `≤ b - m + 1` over `𝔽₄` hits `T₀`, intersecting `variety F4 {P}` and contradicting `KSoundEncoding`. Therefore:
  1. Every `𝔽₄`-sound input clause `C ∈ Clauses` with **nonempty falsifier sheet** `(sheet F4 C).Nonempty` satisfies `codim_{𝔽₄}(C) ≥ b - m + 2` and literal width `C.length ≥ b - m + 2`. *(Qualification: the nonempty-sheet hypothesis is essential because the singleton tautology `[0 = 0]` has empty falsifier sheet, is trivially `𝔽₄`-sound, and has width 1.)*
  2. By `sheet_eq_affine_and_codim_invariance`, `codim_{𝔽₂}(C) = codim_{𝔽₄}(C) ≥ b - m + 2`, so each nonempty Boolean sheet covers at most `2^{2mb - (b - m + 2)}` points of `𝔽₂^{2mb}`. By `refutation_inputClauses_cover_bool`, every `GhostRefutation` contains **at least `2^{b - m + 2}` input-clause line indices** in `pf.lines` (not deduplicated distinct clauses). *(Qualification: this general bound is derived purely from rectangular avoiding codimension; because `rectMatmulUnsatPoly` depends only on the zeroth rows `(X * Yᵀ)_{0,0}`, `𝔽₄`-soundness forces every Boolean input sheet to be monochromatic for the `2b`-bit inner product, where the monochromatic cube-cover bound of Track 14 gives the stronger `≥ 3 · 2^{b - 1}`, e.g. `24` at `(3, 4)`.)*
- **`𝔽₄`-Domain Clause-Cover Bound & `m = 2` Specialization (`res_xor_f4_rect_matmul_f4_cover_ge_four_pow`, `f4_matmul_m2_exact_threshold`):**
  By `HyperbolicResXor.Proofs.matmul_rect_sheet_cover_lb` and `matmul_m2_rect_exact_min_avoid_codim`, covering `(𝔽₄^{m×b})²` by `𝔽₂`-defined linear clauses where each clause `C_α` avoids at least one (possibly **clause-dependent**) target matrix `T_α` of `X * Yᵀ` requires `≥ 4^{b - m + 2}` clauses (`2 ≤ m < b`), and `≥ 4^b` at `m = 2, b ≥ 3`, paired with an exact codimension-`b` avoiding affine sheet witness (`minAvoidCodim(2, b, 𝔽₄) = b`). *(Qualification: equality `= 4^b` is unattainable for `𝔽₂`-defined linear clauses covering `(𝔽₄^{2×b})²`, since `4^b` disjoint codim-`b` `𝔽₂`-defined sheets would require `4^b · 2^{3b} = 2^{5b} > 2^{4b}` Boolean points.)* $\square$

### 2.3 Tensorized `t`-Block `[ADVANCE]` & `33 < 36` Strict Submultiplicativity Wall
- **Coupled-Product Decoupling (`affine_sheet_in_prod_decouples`):** Over every field `K`, any arbitrarily coupled affine sheet `z₀ + W ⊆ ∏_i S_i` sits inside the product box `∏_i (z₀ i + W_i) ⊆ ∏_i S_i` of its coordinate projections.
- **Exponential `t`-Block Lower Bound (`hyperbolic_prod_cover_lb_general`, `res_xor_f4_tblock_q3_seam_cover_ge`):**
  Over any finite field `𝔽_q` with `q ≥ 3`, given single-block lower bound `L` for `Q_b⁻¹(0)`, induct on `t ≥ 1`. At step `t → t + 1`, decouple block `0` and lift via `HyperbolicResXor.Proofs.hyperbolic_affine_sheet_lifts_to_linear` to a linear `b`-subspace `W₀(α) ⊆ Q_b⁻¹(0)` (`|W₀(α) \ {0}| = q^b - 1`). Each of the `(q^{b-1} + 1)(q^b - 1)` nonzero points `p ∈ Q_b⁻¹(0) \ {0}` (by `hyperbolic_fiber0_card_general`) induces a slice `I_p = {α ∈ I | p ∈ W₀(α)}` covering `(Q_b⁻¹(0))^t`, so `|I_p| ≥ L · (q^{b-1} + 1)^{t-1}`. Double-counting `(p, α)` with `p ∈ W₀(α) \ {0}` gives
  $$|I| \cdot (q^b - 1) \;=\; \sum_{p \in Q_b^{-1}(0) \setminus \{0\}} |I_p| \;\ge\; (q^{b-1} + 1)(q^b - 1) \cdot L (q^{b-1} + 1)^{t-1},$$
  and dividing by `q^b - 1 > 0` yields **`|I| ≥ L · (q^{b-1} + 1)^t`**. Instantiating at `K = F4, b = 3` (`L = 20`, `q² + 1 = 17`) gives **`≥ 20 · 17^{t - 1}`** first-capture seam steps (`res_xor_f4_tblock_q3_seam_cover_ge`).
- **Strict Submultiplicativity Wall (`hyperbolic_b3_prod_submultiplicative_wall_f2`):**
  Over `𝔽₂`, `cover(Q_3⁻¹(0), 𝔽₂) = 6`, yet naive exact multiplicativity `cover(Q_3⁻¹(0)²) ≥ 6² = 36` is **FALSE**: the explicit **33-sheet** product cover `pg32SqCover33` (private in `HyperbolicResXor/F4ResXorSeam.lean`, verified purely by kernel reflection with zero `native_decide`) of pairs of projective lines of `PG(3, 2) × PG(3, 2)` (with `0` adjoined, giving 6-dimensional totally singular product subspaces covering `8 × 8 = 64` vector pairs each) covers ALL `36² = 1,296` vector pairs of `Q_3⁻¹(0)²`, proving **`33 < 36 = 6²`**. $\square$

---

## Section 3. Front B1: Odd-`b` Hyperbolic Zero-Fiber & Full-Cube Cover Breakthroughs

Implemented in [`HyperbolicResXor/OddHyperbolicCovers.lean`](./HyperbolicResXor/OddHyperbolicCovers.lean) (building on [`HyperbolicResXor/Track20Hyperbolic.lean`](./HyperbolicResXor/Track20Hyperbolic.lean) and [`HyperbolicResXor/Track20OddCovers.lean`](./HyperbolicResXor/Track20OddCovers.lean)):

### 3.1 Hyperbolic Two-Family Intersection Parity (`hyperbolic_max_ts_inter_parity`)
Over **every** field `K` (including characteristic 2), for any two maximal totally singular subspaces `W₁, W₂ ≤ K^b × K^b` (`dim = b`, `Q_b|_{W_i} = 0`),
$$\dim(W_1 \cap W_2) \;\equiv\; b + \dim(W_1 \cap W_0) + \dim(W_2 \cap W_0) \pmod 2,$$
where `W₀ = stdW0 K b = K^b × {0}`. Proved uniformly in all characteristics without Witt's theorem via even rank of alternating bilinear forms (`alternating_bilin_rank_even`, proved by hyperbolic pair induction `dim V → dim V - 2`). $\square$

### 3.2 Universal `𝔽_q` Odd-`b` Quadratic Lower Bound (`hyperbolic_odd_fq_linear_cover_ineq`, `hyperbolic_odd_fq_affine_cover_ineq`, `hyperbolic_b5_f3_cover_ge_88`, `hyperbolic_b5_f4_cover_ge_267`, `res_xor_f4_tblock_q5_seam_cover_ge`)
For any linear cover `W_α` (`α ∈ I`, `N = |I|`) of `Q_{2k+1}⁻¹(0)` over `𝔽_q` (`k ≥ 1`), first extend each totally singular subspace `W_α` to a **maximal** (`b`-dimensional, `b = 2k + 1`) totally singular subspace `W'_α ⊇ W_α` inside `Q_b⁻¹(0)` (formalized in `HyperbolicResXor/OddHyperbolicCovers.lean`, lines 545 and 1118), preserving the cover of `Q_b⁻¹(0)` without changing `N`, before defining point multiplicities `m(p)` and partitioning `I`:
1. **Orthogonality multiplicity ceiling:** Counting points in `Q_b⁻¹(0) \ p⊥` (size `q^{2b-2}(q - 1)`) for the maximal cover `{W'_α}` shows `q^{b-1} + m(p) ≤ N` for every nonzero `p ∈ Q_b⁻¹(0)`.
2. **Parity double-counting:** Partitioning the maximal cover `I` into `g` Greeks and `ℓ` Latins (`g + ℓ = N`) via `hyperbolic_max_ts_inter_parity`, every same-parity pair `(α, β)` has odd intersection dimension `≥ 1` (`≥ q - 1` nonzero points), so
   $$(q - 1) \cdot \frac{N(N - 2)}{2} \;\le\; (q - 1)\bigl(g(g - 1) + \ell(\ell - 1)\bigr) \;\le\; \sum_{p \ne 0} m(p)(m(p) - 1) \;\le\; (N - q^{2k})(N - q^{2k} - 1)(q^{2k + 1} - 1),$$
   yielding **`N(N - 2)(q - 1) ≤ 2(N - q^{2k})(N - q^{2k} - 1)(q^{2k + 1} - 1)`** (`N ≥ q^{2k} + Ω(q^k)`).
3. For `q ≥ 3`, `HyperbolicResXor.Proofs.hyperbolic_affine_sheet_lifts_to_linear` lifts this unconditionally to all affine covers (`hyperbolic_odd_fq_affine_cover_ineq`), yielding at `b = 5`:
   - Over `𝔽₃`: **`≥ 88`** (`hyperbolic_b5_f3_cover_ge_88`, narrowing `[83, 91] → [88, 91]` against `hyperbolic_b5_fiber0_cover_ub_fq`'s `91`).
   - Over `𝔽₄`: **`≥ 267`** (`hyperbolic_b5_f4_cover_ge_267`, narrowing `[258, 274] → [267, 274]` against `274`).
   - Tensorized `t`-block `Q_5` over `𝔽₄`: **`≥ 267 · 257^{t - 1}`** first-capture seam steps (`res_xor_f4_tblock_q5_seam_cover_ge`). $\square$

### 3.3 Exact `cover_linear(Q_5⁻¹(0), 𝔽₂) = 20` (`ip_f2_b5_linear_cover_exact_20`)
At `b = 5, q = 2`, the quadratic bound gives `N ≥ 19`. Eliminating `N = 19` (after first extending each totally singular linear sheet to a maximal `5`-dimensional totally singular subspace, `HyperbolicResXor/OddHyperbolicCovers.lean:1118`) proceeds in three stages:
1. **Concentration subspace extraction (`ip_f2_b5_linear19_extract_Wstar`):** Every nonzero `p ∈ Q_5⁻¹(0)` (`527` points) has `1 ≤ m(p) ≤ 3` and `∑(m(p) - 1) = 62`. The parity bound forces `n_2 = 0, n_3 = 31` and extracts a unique 5-dimensional totally singular concentration subspace `W*` on which `m(p) = 3` (all 31 nonzero points) and outside which `m(p) = 1`.
2. **Exact 4-case Diophantine classification (`q5_f2_linear19_arith_cases`):** Splitting the 19 sheets into `G` (same parity as `W*`) and `L` (opposite parity) reduces all integer solutions `(g, ℓ, eG, eL, e2, IG, IL)` to exactly 4 tuples; three collapse immediately by intersection-count inequalities (`|G_3|·|L_4| ≤ e2` and `IL ≤ 3ℓ + 12|L_4|`).
3. **Fano-plane closure elimination (`ip_f2_b5_linear19_case2_fano_contra`):** In the surviving case `(12, 7, 1, 0, 0, 72, 21)` with `c_0 = 7, c_1 = c_2 = 0`, the 7 points `S_0 = {p ∈ W* \ {0} | m_G(p) = 0}` are covered 3 times each by the 7 sheets of `L`, each meeting `W* \ {0}` in a 3-point projective line inside `S_0` with no two meeting in a plane (`eL = 0`). Thus `x + y ∈ S_0` for all distinct `x, y ∈ S_0`, making `V_0 = {0} ∪ S_0` a **3-dimensional subspace of `W*`**. Picking `α ∈ G_3` (`dim(W_α ∩ W*) = 3`), `dim((W_α ∩ W*) ∩ V_0) ≥ 3 + 3 - 5 = 1` gives a nonzero `p ∈ S_0 ∩ W_α`, contradicting `m_G(p) = 0`.
Combined with `HyperbolicResXor.Proofs.ip_f2_b5_cover_le_20`, this proves **`cover_linear(Q_5⁻¹(0), 𝔽₂) = 20`**. $\square$

### 3.4 Unconditional All-Affine `𝔽₂` Odd-`b` Upgrade (`≥ 2^{2k} + 3`, `Q_5 ∈ [19, 20]`, Full Cube `∈ [50, 51]`)
Because affine-to-linear lifting fails at `q = 2`, ruling out `N = 2^{2k} + 2` for ALL affine covers (`k ≥ 2`, `ip_f2_odd_affine_cover_ge_2pow2k_add_3`) requires four new ingredients:
1. **Sharp nonzero-fiber dimension bound (`hyperbolic_no_dim_b_sheet_in_nonzero_fiber`):** Over every field `K` and every `c ≠ 0`, every affine sheet `z₀ + W ⊆ Q_b⁻¹(c)` satisfies `finrank K W < b`.
2. **Shift-isometry parity transfer (`exists_shift_parity_f2`):** Every `b`-dimensional affine sheet `p + W_ref ⊆ Q_b⁻¹(0)` induces a symplectic-quadratic isomorphism `Φ : V ≃ₗ V` with `Q_b(p + Φ w) = Q_b(w)`, transferring the 2-family intersection-parity law to EVERY point `p ∈ Q_b⁻¹(0)`.
3. **All-affine directional multiplicity ceiling (`hyperbolic_f2_dir_mult_le`):** For every nonzero direction `v ∈ 𝔽₂^{2b}`, counting points in `E_v = {x ∈ Q_b⁻¹(0) | B(v, x) = Q_b(v) + 1}` (size `2^{2b-2}`) via `hyperbolic_no_dim_b_sheet_in_nonzero_fiber` gives **`2^{b - 1} + c(v) ≤ |I|`** (forcing `c(v) ≤ 2` at `N = 2^{2k} + 2`).
4. **Weighted-incidence `phiWeight` double-counting & convex slope bounds:**
   Let `Ib` be the `r ≤ N` full-dimension (`dim = b`) affine sheets in the cover, and for each ordered pair `(α, β)` of distinct sheets in `Ib`, assign weight `wt(α, β) = 1` if `dim(W_α ∩ W_β)` is odd and `wt(α, β) = 2` if even. By the embedded Track 17 / Track 20 theorem **`HyperbolicResXor.Proofs.hyperbolic_dim_b_sheets_nonempty_inter_general`** (`HyperbolicResXor/Track20Hyperbolic.lean`), ANY two `b`-dimensional affine sheets contained in `Q_b⁻¹(0)` have **nonempty intersection** `p₀ + (W_α ∩ W_β) ⊆ F_cov`, which therefore has exact cardinality **`2^{dim(W_α ∩ W_β)}`**. Consequently, EVERY ordered pair `(α, β)` of distinct sheets in `Ib` satisfies
   $$\mathrm{wt}(\alpha, \beta) \cdot \bigl|(z_\alpha + W_\alpha) \cap (z_\beta + W_\beta)\bigr| \;=\; \mathrm{wt}(\alpha, \beta) \cdot 2^{\dim(W_\alpha \cap W_\beta)} \;\ge\; 2$$
   (`1 · 2^{≥ 1} ≥ 2` when `dim(W_α ∩ W_β)` is odd, and `2 · 2^{≥ 0} ≥ 2` when even), yielding the unconditional global lower bound `2 r (r - 1) ≤ ∑_{p ∈ F_cov} ∑_{α ≠ β ∈ I_p} wt(α, β)`. Conversely, at every `p ∈ F_cov` with local shift-parity split `m(p) = g_p + ℓ_p`, the local weighted sum equals `g_p(g_p - 1) + ℓ_p(ℓ_p - 1) + 4 g_p ℓ_p ≤ phiWeight(m(p)) := 2 m(p)(m(p) - 1) - 2 epMin(m(p))`, giving
   $$2 r (r - 1) \;\le\; \sum_{p \in F_{\mathrm{cov}}} \mathrm{phiWeight}\bigl(m(p)\bigr).$$
   Combining this with the secondary ceiling `M_2 := min(M, r - M + 2)` (from `c(p - p₀) ≤ 2`) and the convex slope inequality `phiWeight_convex_slope` eliminates all 27 admissible `(r, M)` pairs at `k = 2`, all cases at `k = 3`, and uniformly all `k ≥ 4` (`ip_f2_kge4_arith_contra`).
5. **Corollaries (`ip_f2_b5_affine_cover_bracket_19_20`, `ip_f2_b5_full_cube_cover_bracket_50_51`):** Narrows `cover(Q_5⁻¹(0), 𝔽₂)` unconditionally to **`[19, 20]`** and — since `|Q_5⁻¹(1)| = 496` and every sheet in `Q_5⁻¹(1)` has size `≤ 16` by `hyperbolic_no_dim_b_sheet_in_nonzero_fiber`, forcing `|I_1| ≥ ⌈496 / 16⌉ = 31` — narrows the full 10-bit cube `cover(Q_5, 𝔽₂)` unconditionally to **`[50, 51]`** (against `ip_f2_b5_full_cube_cover_le_51`). $\square$

---

## Section 4. Front B2: Exact Field-Universal `minAvoidCodim(3, 4, K) = 4`

Implemented in [`HyperbolicResXor/Matmul34Exact.lean`](./HyperbolicResXor/Matmul34Exact.lean):

### 4.1 `GL_3(K)` Surjectivity Engines (Zero Determinants, Arbitrary Characteristic)
1. **`gl3_hits_codim1`:** For every nonzero `A ∈ Mat_{3×3}(K)` and `c ∈ K`, there exists `P ∈ GL_3(K)` with `matDot(A, P) = c` (via transvections `I + t E_{ij}` for off-diagonal entries and `(I + t E_{ik}) S` for diagonal entries).
2. **`trace_inv_add_trace_surjective_gl3`:** For every `(A, B) ≠ (0, 0)` in `Mat_{3×3}(K)²` and `c ∈ K`, there exists `P ∈ GL_3(K)` with `matDot(A, P) + matDot(B, P⁻¹) = c`:
   - Varying `P(t) = P₀ (I + t E_{ij})` (`i ≠ j`) yields linear `t`-slope `(Aᵀ P₀ - P₀⁻¹ Bᵀ)_{j, i}`.
   - If every slope vanishes for all `P₀ ∈ GL_3(K)`, then `D(P₀) := Aᵀ P₀ - P₀⁻¹ Bᵀ` is diagonal for all `P₀ ∈ GL_3(K)`. Plugging `P₀ = I` and `P₀ = I + E_{ab}` forces `A = λ I, B = -λ I`.
   - Plugging the characteristic-free unit matrix
     $$C_0 = \begin{pmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \\ 1 & 1 & 0 \end{pmatrix}, \qquad C_0^{-1} = \begin{pmatrix} -1 & 0 & 1 \\ 1 & 0 & 0 \\ 0 & 1 & 0 \end{pmatrix}$$
     gives `(D(C_0))_{0, 1} = λ (C_0 + C_0⁻¹)_{0, 1} = λ = 0`, contradicting `(A, B) ≠ (0, 0)`.
3. **`matmul_33_codim1_surjective`:** Every codim-1 equation `matDot(A, X) + matDot(B, Y) = c` (`(A, B) ≠ (0, 0)`) hits every `T ∈ Mat_{3×3}(K)` under `(X, Y) ↦ X * Yᵀ`.

### 4.2 Rank-1 Rigidity & Avoiding-Direction Lemma (`3 × 4` Pencils, Every Field `K`)
- **`rank_one_rigidity_general`:** If `S ≤ Mat_{3×b}(K)` has `dim S ≥ 2` and `∀ n ∈ K^b, dim(S *ᵥ n) ≤ 1`, then `∃ u ≠ 0, ∀ M ∈ S, ∃ w, M = u ⊗ wᵀ` (valid over `𝔽₂` as well as infinite fields).
- **`exists_two_avoiding_n_of_dim2`:** If `U₀, U₁ ∈ Mat_{3×4}(K)` have `U₀ n₁, U₁ n₁` linearly independent for some `n₁`, then there exists `n₂ ∉ K · n₁` with `U₀ n₂, U₁ n₂` linearly independent.

### 4.3 Master Classification (`matmul_34_surjective_of_codim_le_3`, `matmul_34_exact_min_avoid_codim`, `matmul_34_sheet_cover_lb`, `res_xor_f4_matmul_34_upgraded_lb`)
Representing any codim-3 affine sheet `z₀ + W ⊆ Mat_{3×4}(K)²` (`finrank K W ≥ 21`) by 3 linearly independent equations `L_r(X, Y) = matDot(U_r, X) + matDot(V_r, Y) = c_r` (`r ∈ Fin 3`):
- **Case 1 (`∃ n, dim(span U *ᵥ n) = 3`):** Column basis change sends `n` to row 0; setting `Y = [0 | I₃](P⁻¹)ᵀ`, `X₀ = [0 | T] P`, and adding `x₀ ⊗ nᵀ` solves all 3 equations directly.
- **Case 2 (`∃ n, dim(span U *ᵥ n) = 2`):** Row-reduce so `U'_0 n, U'_1 n` are independent and `U'_2 n = 0`. If `¬(U'_2 = 0 ∧ V'_2 = v₂ ⊗ nᵀ)`, `matmul_33_codim1_surjective` solves `X₃ Y₃ᵀ = T` and `L'_2 = c'_2`, then col 0 of `X̃` solves `L'_0, L'_1`. Otherwise `exists_two_avoiding_n_of_dim2` produces `n' ∉ K · n` reducing immediately to the first subcase.
- **Case 3 (`∃ n, dim(span V *ᵥ n) ≥ 2`):** Swap `(X, Y, T) ↔ (Y, X, Tᵀ)` and invoke Cases 1–2.
- **Case 4 (`∀ n, dim(span U *ᵥ n) ≤ 1 ∧ dim(span V *ᵥ n) ≤ 1`):** Either both have `dim ≥ 2` (1-row rigidity reduces to `K^4 × K^4`, solved by `codim3_k4_hits_nonzero` + `schur_extend_34`), or one has `dim ≤ 1` and the other `dim ≥ 2` (2-dim affine solution space `S_y` contains a vector `y` avoiding rank-1 alignment with `M₁`, solved via `gl3_hits_codim1` and `P₃⁻¹`).

Combining `matmul_34_surjective_of_codim_le_3` with `HyperbolicResXor.Proofs.matmul_rect_zero_row_avoiding_witness` establishes:
- **Exact `minAvoidCodim(3, 4, K) = 4`** over EVERY field `K` (`matmul_34_exact_min_avoid_codim`),
- **Sheet-cover lower bound `≥ |K|⁴`** over every finite field `K` (`matmul_34_sheet_cover_lb`), and
- **Upgraded `(3, 4)` `𝔽₄`-sound `Res(⊕)` bounds (`res_xor_f4_matmul_34_upgraded_lb`):** width `≥ 4` for every input clause with nonempty falsifier sheet `(sheet F4 C).Nonempty`, Boolean input-line-index count `≥ 16` (from avoiding codimension; Track 14's monochromatic cube bound gives `≥ 24` on `rectMatmulUnsatPoly`), and `𝔽₄`-domain cover `≥ 256` (allowing clause-dependent avoided targets `T_α`). $\square$
