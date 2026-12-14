# Track 31 Mathematical Proof Draft: `𝔽₄`-Sound `Res(⊕)` Seam Conservation, Odd-`b` Hyperbolic Cover Obstructions, & Exact `minAvoidCodim(3, 4, K) = 4`

This document gives the complete mathematical proof architecture corresponding line-by-line to the Lean 4 formalization in [`RhoFloor/Frontier/Track31.lean`](../../../RhoFloor/Frontier/Track31.lean).

---

## Section 1 — Self-Contained `𝔽₄` & `K`-Sound `Res(⊕)` Seam Conservation (Zero-Shard Architecture)

To keep compilation lightweight (importing **only** `RhoFloor.Frontier.Track20` + `Mathlib.Algebra.MvPolynomial.Basic`, avoiding Track 5's 63-module Era-1 transitive cone), Section 1 constructs:
1. **`F4`:** Concrete 4-element field `{zero, one, omega, omega1}` with `ω² + ω + 1 = 0`, `char(F4) = 2`, `Fintype.card F4 = 4`, and canonical `Algebra (ZMod 2) F4` (`F4.ofZMod2 : ZMod 2 →+* F4`).
2. **Linear Clauses & Varieties:** A linear literal `l = (l.coeff, l.rhs)` over `𝔽₂^n` evaluates its homogeneous linear form on any `𝔽₂`-algebra field `K` via `evalLin K l.coeff x = ∑_i toK(l.coeff_i) x_i` (with the constant term `l.rhs` kept separate), and is falsified (`isFalsified K l x`) iff `evalLin K l.coeff x = toK(l.rhs + 1)`. A clause `C = [l_1, …, l_k]` defines the falsifying affine sheet `sheet K C = {x ∈ K^n | ∀ l ∈ C, isFalsified K l x}`.
3. **Seam Conservation Law (`seam_conservation_cover`) & First-Capture Seam Steps (`IsFirstCaptureSeamStep`):**
   Over any field `K` extending `𝔽₂`, a `GhostRefutation n Clauses` using the 5-rule + semantic weakening (`semWeak`) + `Sem-Lin` (`sem2`) calculus satisfies: for every ghost point `z ∈ variety K F`, the **earliest** line index `u` in `pf.lines` whose `K`-sheet captures `z` (`z ∈ sheet K pf.lines[u]` and `∀ j < u, z ∉ sheet K pf.lines[j]`) CANNOT be an input clause (by `KSoundEncoding`), CANNOT be `em` or `dropFalse`, and CANNOT be semantic weakening `semWeak` (excluded directly by `sheet_mono_of_bool_sheet_mono`, matching Itsykson–Sokolov §6)! It MUST be a **binary inference step** (`res`, `lin`, or `sem2` with parents `p, q < u`), witnessing `L(z) ∉ 𝔽₂`. We formalize this exact predicate as `IsFirstCaptureSeamStep K F pf.lines u`. Independently, on the Boolean cube `𝔽₂^n`, the input clause sheets cover all of `𝔽₂^n` (`refutation_inputClauses_cover_bool`).
4. **Affine & Codimension Invariance (`sheet_eq_affine_and_codim_invariance`):** For every nonempty `sheet K C`, `sheet K C = z₀ + clauseDir K C`, with `codim_K(clauseDir K C) ≤ C.length` AND `finrank_K(clauseDir K C) = finrank_{𝔽₂}(clauseDir 𝔽₂ C)` (rank invariance under base change `𝔽₂ → K`, proved via row-space independence / dual basis transfer).

---

## Section 2 — Front A (Upgrade C12): Wiring Track 20 into `𝔽₄`-Sound `Res(⊕)`

### 2.1 Exact `b = 3` Hyperbolic `𝔽₄` Cover (`= 20`), Non-Vacuous First-Capture Seam Bound, & Unconfined `[WALL]`
- **Exact `b = 3` Theorem (`f4_hyperbolic_b3_exact_cover_20` & `res_xor_f4_q3_seam_cover_ge_20`):**
  Instantiate `Track20.hyperbolic_b3_exact_cover_general` at `K = F4` (`|F4| = 4`), matching the projective generator-cover theorem of **Eisfeld–Storme–Sziklai (2001)**, *Minimal Covers of the Klein Quadric*, J. Combin. Theory Ser. A **95**, Thm 2.3 & Cor. 2.4 (`10.1006/jcta.2000.3157`) (of which Bose–Burton is the one-family special case):
  $$\operatorname{cover}\!\big(Q_3^{-1}(0), \mathbb{F}_4\big) = 4^2 + 4 = 20.$$
  By `seam_conservation_cover` + `sheet_eq_affine_and_codim_invariance`, any `𝔽₄`-sound `Res(⊕)` refutation whose projected variety contains `Q_3⁻¹(0)` and whose **first-capture variety seam steps** (`IsFirstCaptureSeamStep F4 F pf.lines u`) project wholly inside `Q_3⁻¹(0)` must have **at least `20`** distinct first-capture seam steps (matching an explicit 20-sheet linear witness). Restricting confinement to first-capture seam steps is essential: once every point of `variety F4 F` has been captured by earlier lines, later derivation steps — including the final empty clause `[]` whose sheet is `Set.univ` — are NOT first-capture seam steps.
- **Kernel-Certified Non-Vacuity (`exists_satisfiable_confined_tblock_seam_refutation` & `exists_satisfiable_confined_q3_seam_refutation`):**
  For EVERY `t ≥ 1, b ≥ 1`, let `M = 4(tb)`, `n = M + 1`, split the `M` coordinates into real and `ω`-parts `(u_0, u_1) ∈ (F4^{2tb})²` plus a ghost variable `g`, and set:
  $$F := \{ g^2 + g + 1 \} \cup \{ u_k^2 + u_k \mid k < M \} \cup \Big\{ \sum_{j=0}^{b-1} (x_{0,i,j} + g x_{1,i,j})(y_{0,i,j} + g y_{1,i,j}) \;\Big|\; i \in \mathrm{Fin}\; t \Big\},$$
  with the `𝔽₄`-linear projection `π(u_0, u_1, g) := u_0 + ω u_1`. Over `𝔽₂`, `g² + g + 1 = 0` is unsatisfiable (`variety (ZMod 2) F = ∅`). Over `𝔽₄`, `u_k ∈ 𝔽₂` and `g ∈ {ω, ω₁}`; since Frobenius `a ↦ a²` fixes `𝔽₂` and sends `ω ↦ ω₁`, `Q_b(u_0 + g u_1) = 0 ⟺ Q_b(u_0 + ω u_1) = 0`, so `π` maps `variety F4 F` surjectively onto `(Q_b⁻¹(0))^t`. Take `Clauses = { [g = b_0] :: pin(a) | a ∈ 𝔽₂^M, b_0 ∈ 𝔽₂ }` (`𝔽₄`-sound since `g ∉ {0, 1}` on `variety F4 F`). Stage 1 derives every full-width Boolean point clause `pin(a)` via one `sem2` step from `[g = 0] :: pin(a)` and `[g = 1] :: pin(a)`, capturing EVERY point of `variety F4 F`; Stage 2 then resolves all `pin(a)` down to `[]`. Consequently every `IsFirstCaptureSeamStep` lies in Stage 1, has `pf.lines[u] = pin(a)` for some `a`, pins all coordinates `0..M-1`, and maps under `π` to a single point of `(Q_b⁻¹(0))^t`, satisfying `hconf` identically! Specializing to `t = 1, b = 3` (`n = 13`) directly feeds into `res_xor_f4_q3_seam_cover_ge_20`, certifying 100% non-vacuity inside Lean.
- **Unconfined 1-Step `[WALL]` (`res_xor_f4_q3_unconfined_wall`):**
  For the Boolean-UNSAT 7-variable system `F_3 = { Q_3(X_0..X_5), X_6² + X_6 + 1 }`, the `𝔽₄`-variety `V_{𝔽₄}(F_3) = Q_3⁻¹(0) × {ω, ω₁}` projects surjectively onto `Q_3⁻¹(0)`, yet omitting first-capture confinement permits a 3-line `𝔽₄`-sound `Res(⊕)` refutation (`[x_6 = 0]`, `[x_6 = 1]`, `[]`) with ONLY **1** first-capture seam step (`≤ 1` binary step total), whose single resolution step `[]` genuinely violates `hconf` (its projected sheet is all of `𝔽₄^6`, hitting `((1,0,0), (1,0,0))` where `Q_3 = 1 ≠ 0`).

### 2.2 Rectangular `X * Yᵀ` `𝔽₄`-Sound `Res(⊕)` Lower Bounds & `m = 2` Specialization
- **Polynomial Encoding (`rectMatmulUnsatPoly`):** Let `e : (Fin (2mb) → F4) ≃ₗ Mat_{m×b}(F4) × Mat_{m×b}(F4)`. Consider `P(X, Y) := (X * Yᵀ)_{0,0}² + (X * Yᵀ)_{0,0} + 1` over `𝔽₂`. On `𝔽₂`, `a² + a + 1 = 1 ≠ 0` (`variety (ZMod 2) {P} = ∅`), whereas over `𝔽₄`, `P(X, Y) = 0` holds on every fiber with `(X * Yᵀ)_{0,0} = ω` (e.g. `T₀ = ω · E_{0,0}`).
- **Unconditional Width & Input-Line-Index Lower Bounds (`res_xor_f4_rect_matmul_unconditional_width_and_count`):**
  By `Track20.matmul_surjective_of_codim_le_b_sub_m_add_one` (which handles strictly coupled sheets), every affine sheet of codimension `≤ b - m + 1` over `𝔽₄` hits `T₀`, intersecting `variety F4 {P}` and contradicting `KSoundEncoding`. Therefore:
  1. Every `𝔽₄`-sound input clause `C` with nonempty falsifier sheet has `codim_{𝔽₄}(C) ≥ b - m + 2`, hence `C.length ≥ b - m + 2`.
  2. By `sheet_eq_affine_and_codim_invariance`, `codim_{𝔽₂}(C) = codim_{𝔽₄}(C) ≥ b - m + 2`, so each Boolean sheet covers at most `2^{2mb - (b - m + 2)}` points of `𝔽₂^{2mb}`. By `refutation_inputClauses_cover_bool`, every `GhostRefutation` contains **at least `2^{b - m + 2}` input-clause line indices**.
  *(Note: this bound is derived purely from rectangular avoiding codimension; because `rectMatmulUnsatPoly` depends only on the two zeroth rows `(X * Yᵀ)_{0,0}`, `𝔽₄`-soundness forces every Boolean input sheet to be monochromatic for the `2b`-bit inner product, where Track 14's monochromatic cube-cover bound gives the stronger `≥ 3 · 2^{b - 1}`, e.g. `24` at `(3, 4)`.)*
- **`𝔽₄`-Domain Clause-Cover Bound & `m = 2` Specialization (`res_xor_f4_rect_matmul_f4_cover_ge_four_pow`, `f4_matmul_m2_exact_threshold`):**
  By `Track20.matmul_rect_sheet_cover_lb` and `Track20.matmul_m2_rect_exact_min_avoid_codim`, covering `(𝔽₄^{m×b})²` by `𝔽₂`-defined linear clauses where each clause avoids at least one (possibly clause-dependent!) target matrix `T_α` of `X * Yᵀ` requires `≥ 4^{b - m + 2}` clauses for all `2 ≤ m < b`, and `≥ 4^b` for `m = 2, b ≥ 3`, paired with the exact individual avoiding codimension witness `minAvoidCodim(2, b, 𝔽₄) = b`. *(For `𝔽₂`-defined clauses covering `(𝔽₄^{2×b})²`, equality `= 4^b` is unattainable since `4^b` disjoint codim-`b` `𝔽₂`-defined sheets would require `4^b · 2^{3b} = 2^{5b} > 2^{4b}` Boolean points.)*

### 2.3 Direct-Sum / Tensorized `t`-Block `[ADVANCE]` & `33 < 36` Submultiplicativity `[WALL]`
- **Coupled-Product Decoupling (`affine_sheet_in_prod_decouples`):** If `z₀ + W ⊆ ∏_{i=1}^t S_i`, projecting `W` to coordinate `i` gives `z₀ i + W_i ⊆ S_i` and `z₀ + W ⊆ ∏_i (z₀ i + W_i)`.
- **Exponential `t`-Block Lower Bound (`hyperbolic_prod_cover_lb_general`):**
  Over any finite field `𝔽_q` with `q ≥ 3`, let `L` be a single-block lower bound for `Q_b⁻¹(0)`. Induct on `t`:
  - Base `t = 1`: trivial (`L`).
  - Step `t → t + 1`: for each sheet `α ∈ I`, decouple block `0` and lift via `Track20.hyperbolic_affine_sheet_lifts_to_linear` to a linear `b`-subspace `W₀(α) ⊆ Q_b⁻¹(0)` (`|W₀(α) \ {0}| = q^b - 1`).
  - For EVERY `p ∈ Q_b⁻¹(0) \ {0}` (`(q^{b-1} + 1)(q^b - 1)` nonzero points), the slice `I_p = {α ∈ I | p ∈ W₀(α)}` covers `(Q_b⁻¹(0))^t`, so `|I_p| ≥ L · (q^{b-1} + 1)^{t-1}` by induction.
  - Double-counting `(p, α)` with `p ∈ W₀(α) \ {0}` gives:
    $$|I| \cdot (q^b - 1) \;=\; \sum_{p \in Q_b^{-1}(0) \setminus \{0\}} |I_p| \;\ge\; (q^{b-1} + 1)(q^b - 1) \cdot L (q^{b-1} + 1)^{t-1}.$$
  - Dividing by `q^b - 1 > 0` yields **`|I| ≥ L · (q^{b-1} + 1)^t`**.
  - At `K = F4, b = 3` (`L = 20`, `q² + 1 = 17`): **`≥ 20 · 17^{t-1}`** first-capture seam steps (`res_xor_f4_tblock_q3_seam_cover_ge`).
  - At `K = F4, b = 5` (`L = 267`, `q⁴ + 1 = 257`): **`≥ 267 · 257^{t-1}`** first-capture seam steps (`res_xor_f4_tblock_q5_seam_cover_ge`).
- **Strict Submultiplicativity `[WALL]` (`hyperbolic_b3_prod_submultiplicative_wall_f2`):**
  Naive multiplicativity `cover(Q_3⁻¹(0)²) ≥ cover(Q_3⁻¹(0))²` is **FALSE**! Over `𝔽₂`, `cover(Q_3⁻¹(0)) = 6`, yet an explicit **33-sheet** product cover `pg32SqCover33` of pairs of projective **lines** of `PG(3, 2) × PG(3, 2)` (with `0` adjoined in the vector representation: each Klein point-star or plane-star covers `7` projective lines = `8` vectors including `0`, so each product box is a 6-dimensional totally singular subspace covering `8 × 8 = 64` vector pairs) covers ALL `36² = 1,296` vector pairs of `Q_3⁻¹(0)²`, with **`33 < 36 = 6²`**! Verified purely by kernel reflection in Lean 4 (zero `native_decide`).

---

## Section 3 — Front B1: Odd-`b` Hyperbolic Cover Breakthroughs (`Q_5` Linear `= 20`, Universal `𝔽_q`, & All-Affine `𝔽₂ ≥ 2^{2k} + 3`)

### 3.1 Hyperbolic Two-Family Intersection Parity (Arbitrary Field `K`, Including Char 2)
- **Theorem (`hyperbolic_max_ts_inter_parity`):** Let `W₁, W₂ ≤ K^b × K^b` be maximal totally singular subspaces (`dim = b`, `Q_b|_W = 0`) over **any** field `K` (including char 2). Then:
  $$\dim(W_1 \cap W_2) \;\equiv\; b + \dim(W_1 \cap W_0) + \dim(W_2 \cap W_0) \pmod 2,$$
  where `W₀ = K^b × {0}` is the standard maximal totally singular subspace.
- **Proof:** Given any maximal totally singular `W`, `W ∩ W₀` determines an alternating bilinear form `B_W` on `W / (W ∩ W₀)` (since `Q_b(x, y) = x · y = 0` makes the induced pairing on `π₂(W)` alternating — even in characteristic 2, `B_W(v, v) = Q_b(v) = 0`). By `alternating_bilin_rank_even` (proved by hyperbolic pair induction `dim V → dim V - 2`), every alternating bilinear form has **even rank**. Applying this to the quotient pairing between `W₁, W₂` relative to `W₀` proves the 2-family parity law in ALL characteristics without Witt's theorem.

### 3.2 Universal `𝔽_q` Odd-`b` Quadratic Lower Bound (`Q_5` Over `𝔽₃ ≥ 88`, Over `𝔽₄ ≥ 267`)
- **Point-Multiplicity Ceiling (`hyperbolic_linear_cover_mult_le`):** Let `b ≥ 1` and let `W_α` (`α ∈ I`) be a maximal totally singular linear cover of `Q_b⁻¹(0)` over `𝔽_q`. For any nonzero `p ∈ Q_b⁻¹(0)`, count points in `Q_b⁻¹(0) \ p⊥` (size `q^{2b-2}(q - 1)`): any sheet `W_α` containing `p` lies wholly inside `p⊥` (covers `0` points outside `p⊥`), while any `W_α ∌ p` covers at most `q^{b-1}(q - 1)` points outside `p⊥` (`hyperbolic_sheet_outside_perp_card`). Hence `(|I| - m(p)) · q^{b-1}(q - 1) ≥ q^{2b-2}(q - 1)`, giving:
  $$q^{b-1} + m(p) \;\le\; |I|.$$
- **Universal Quadratic Inequality (`hyperbolic_odd_fq_linear_cover_ineq` & `hyperbolic_odd_fq_affine_cover_ineq`):**
  Let `b = 2k + 1` be odd, `N = |I|`. Every pair `(α, β)` of distinct sheets in the SAME parity family has `dim(W_α ∩ W_β) ≡ b ≡ 1 (mod 2)`, hence `dim ≥ 1`, contributing at least `q - 1` nonzero points to `∑_{p ≠ 0} m(p)(m(p) - 1)`.
  Partitioning `I` into `g` Greeks and `ℓ` Latins (`g + ℓ = N`) gives:
  $$\sum_{p \in Q_b^{-1}(0) \setminus \{0\}} m(p)(m(p) - 1) \;\ge\; (q - 1)\big(g(g - 1) + \ell(\ell - 1)\big) \;\ge\; (q - 1) \cdot \frac{N(N - 2)}{2}.$$
  On the other hand, using `m(p) ≤ N - q^{2k}` and `∑ (m(p) - 1) = (N - q^{2k} - 1)(q^{2k+1} - 1)`:
  $$\sum_{p} m(p)(m(p) - 1) \;\le\; (N - q^{2k}) \sum_p (m(p) - 1) = (N - q^{2k})(N - q^{2k} - 1)(q^{2k+1} - 1).$$
  Combining the two yields:
  $$N(N - 2)(q - 1) \;\le\; 2(N - q^{2k})(N - q^{2k} - 1)(q^{2k+1} - 1),$$
  which forces `N ≥ q^{2k} + Ω(q^k)`. For `q ≥ 3`, `Track20.hyperbolic_affine_sheet_lifts_to_linear` lifts this unconditionally to ALL affine covers (`hyperbolic_odd_fq_affine_cover_ineq`), upgrading the prior `Track17.lean:5741` lower bounds (`83` and `258`) against the `Track20.lean:5723` upper bounds (`91` and `274`):
  - `b = 5, q = 3`: `N = 87` fails `87·85·2 = 14790 ≤ 2·6·5·242 = 14520` ⇒ **`cover(Q_5⁻¹(0), 𝔽₃) ≥ 88`** (`hyperbolic_b5_f3_cover_ge_88`, narrowing `[83, 91] → [88, 91]`).
  - `b = 5, q = 4`: `N = 266` fails `266·264·3 = 210672 ≤ 2·10·9·1023 = 184140` ⇒ **`cover(Q_5⁻¹(0), 𝔽₄) ≥ 267`** (`hyperbolic_b5_f4_cover_ge_267`, narrowing `[258, 274] → [267, 274]`).

### 3.3 Exact `cover_linear(Q_5⁻¹(0), 𝔽₂) = 20` (`ip_f2_b5_linear_cover_exact_20`)
At `b = 5, q = 2`, the quadratic inequality immediately gives `N ≥ 19`. To rule out `N = 19`:
1. **Concentration Subspace Extraction (`ip_f2_b5_linear19_extract_Wstar`):**
   Suppose 19 distinct maximal totally singular 5-spaces `W_α` cover `Q_5⁻¹(0) \ {0}` (`527` points). Every nonzero point has `1 ≤ m(p) ≤ 19 - 16 = 3`, and `∑ (m(p) - 1) = 19·31 - 527 = 62`.
   Let `n_2, n_3` be the counts of points of multiplicity `2, 3`, so `n_2 + 2 n_3 = 62`.
   Meanwhile, `g(g - 1) + ℓ(ℓ - 1) ≥ 9·8 + 10·9 = 162`, whereas `∑ m(p)(m(p) - 1) = 2 n_2 + 6 n_3 = 124 + 2 n_3 ≤ 186` (with equality at `n_2 = 0, n_3 = 31`).
   Extracting `W*` from the over-covered locus proves `n_2 = 0, n_3 = 31` and that the 31 points of multiplicity `3` form a **5-dimensional totally singular concentration subspace `W*`** with `m(p) = 3` on all 31 nonzero points of `W*` and `m(p) = 1` everywhere outside `W*`.
2. **Diophantine Classification (`q5_f2_linear19_arith_cases`):**
   Every pairwise intersection `W_α ∩ W_β` lies inside `W*`. Splitting the 19 sheets into `G` (same parity as `W*`) and `L` (opposite parity to `W*`), counting `dim = 3` same-parity edges (`eG, eL`), `dim = 2` and `dim = 4` cross-parity edges (`e2, e4`), and point multiplicities `(c_0, c_1, c_2, c_3)` of `G` on `W* \ {0}` gives `e4 = 0` and reduces ALL integer solutions to **exactly 4 tuples** `(g, ℓ, eG, eL, e2, IG, IL)`:
   - `(12, 7, 0, 1, 0, 66, 27)`: forces `|G_3| = 9`, `|L_4| ≥ 1`, contradicting `|G_3|·|L_4| ≤ e2 = 0`.
   - `(9, 10, 0, 1, 2, 39, 54)`: forces `|L_4| ≥ 2`, `W* ∉ G`, `|G_3| = 5`, contradicting `5 · 2 ≤ e2 = 2`.
   - `(9, 10, 1, 0, 2, 45, 48)`: `eL = 0 ⇒ |L_4| ≤ 1`, contradicting `IL = 48 ≤ 3·10 + 12·1 = 42`.
   - **`(12, 7, 1, 0, 0, 72, 21)` with `c_0 = 7, c_1 = c_2 = 0` (Fano-Plane Obstruction `ip_f2_b5_linear19_case2_fano_contra`):**
     The 7 points `S_0 = {p ∈ W* \ {0} | m_G(p) = 0}` are covered 3 times each by the 7 sheets of `L`, each meeting `W* \ {0}` in a projective line of 3 points inside `S_0`, with NO two sheets of `L` meeting in a plane (`eL = 0`). Thus the 3 lines through any `x ∈ S_0` partition `S_0 \ {x}` into three disjoint pairs, forcing `x + y ∈ S_0` for all distinct `x, y ∈ S_0`. Hence `V_0 = {0} ∪ S_0` is a **3-dimensional subspace of `W*`**. Since `|G_3| = 10 > 0`, pick `α ∈ G_3` (`dim(W_α ∩ W*) = 3`); inside the 5-space `W*`, `dim((W_α ∩ W*) ∩ V_0) ≥ 3 + 3 - 5 = 1`, yielding a nonzero `p ∈ S_0 ∩ W_α`, contradicting `m_G(p) = 0`.
3. Together with `Track20.ip_f2_b5_cover_le_20`, this proves **`cover_linear(Q_5⁻¹(0), 𝔽₂) = 20`**!

### 3.4 Unconditional All-Affine `𝔽₂` Odd-`b` Upgrade (`≥ 2^{2k} + 3`, `Q_5 ≥ 19`, Full Cube `≥ 50`)
Over `𝔽₂`, affine sheets do NOT lift to linear subspaces (`|K| = 2`). We eliminate `N = 2^{2k} + 2` unconditionally for ALL `k ≥ 2` (`ip_f2_odd_affine_cover_ge_2pow2k_add_3`):
1. **Shift-Isometry Parity Transfer (`exists_shift_parity_f2`):** Given ANY `b`-dim affine sheet `p + W_ref ⊆ Q_b⁻¹(0)`, build a hyperbolic basis `(e_i, f'_i)` extending a basis of `W_ref` with `Q_b(p + f'_i) = 0`; the linear equivalence `Φ(x, y) = ∑ x_i e_i + ∑ y_i f'_i` satisfies **`Q_b(p + Φ(w)) = Q_b(w)`**. Thus EVERY `b`-dim affine sheet through `p` maps to a linear maximal totally singular subspace, transferring the exact 2-family intersection-parity law to EVERY point `p ∈ Q_b⁻¹(0)`.
2. **All-Affine Directional Multiplicity Ceiling (`hyperbolic_f2_dir_mult_le`):** For any nonzero direction `v ∈ 𝔽₂^{2b}`, the set `E_v = {x ∈ Q_b⁻¹(0) | B(v, x) = Q_b(v) + 1}` has exact cardinality `2^{2b - 2}`. No `b`-dim sheet `z + W` containing `v ∈ W` can meet `E_v`, while every other sheet covers at most `2^{b - 1}` points of `E_v` (proved via `hyperbolic_no_dim_b_sheet_in_nonzero_fiber` + hyperplane slicing). Hence **`2^{b - 1} + c(v) ≤ |I|`**; at `N = 2^{2k} + 2`, every nonzero direction lies in at most `c(v) ≤ 2` `b`-dim sheets!
3. **Weighted-Incidence Upper Bound `phiWeight`, Secondary Ceiling `M_2`, & Case Dispatch:**
   Let `Ib` be the `r ≤ N` sheets of full dimension `b`, and for each ordered pair `(α, β)` of distinct sheets in `Ib`, assign weight `wt(α, β) = 1` if `dim(W_α ∩ W_β)` is odd and `wt(α, β) = 2` if even. By `Track17.hyperbolic_dim_b_sheets_nonempty_inter_general` (`Track17.lean:L5511`, invoked at `Track31.lean:L4257`), ANY two `b`-dimensional affine sheets contained in `Q_b⁻¹(0)` have **nonempty intersection** `p₀ + (W_α ∩ W_β) ⊆ Fcov`, which has exact cardinality `2^{dim(W_α ∩ W_β)}`. Hence EVERY ordered pair `(α, β)` of distinct sheets in `Ib` has `wt(α, β) · |(z_α + W_α) ∩ (z_β + W_β)| = wt(α, β) · 2^{dim(W_α ∩ W_β)} ≥ 2` (since `1 · 2^{≥ 1} ≥ 2` when `dim(W_α ∩ W_β)` is odd, and `2 · 2^{≥ 0} ≥ 2` when even), yielding the unconditional global **lower bound** `2 r (r - 1) ≤ ∑_{p ∈ Fcov} ∑_{α ≠ β ∈ I_p} wt(α, β)`.
   Conversely, at EVERY point `p ∈ Fcov` of multiplicity `m(p) = g_p + ℓ_p` (split by the local shift-parity at `p`), the local weighted incidence sum equals `g_p(g_p - 1) + ℓ_p(ℓ_p - 1) + 4 g_p ℓ_p`, which is **upper-bounded** by `phiWeight(m(p)) = 2 m(p)(m(p) - 1) - 2 epMin(m(p))` (`phiWeight_ge_same_opp` & `hpt_le`), giving:
   $$2 r (r - 1) \;\le\; \sum_{p \in F_{\mathrm{cov}}} \mathrm{phiWeight}\big(m(p)\big).$$
   Let `M = max_{p ∈ Fcov} m(p)` (achieved at some `p₀`) and let `D = ∑_{p ∈ Fcov} (m(p) - 1) ≤ K_2 (r + n - (2 K_2 + 1))` be the total multiplicity excess:
   - **`k = 2` (`K_2 = 16, N = 18`):** Because `c(v) ≤ 2`, at least `epMin(M)` distinct points `p ≠ p₀` arise as extra intersections of same-parity pairs through `p₀`, while every `p ≠ p₀` has multiplicity bounded by the **secondary ceiling** `M_2 := min(M, r - M + 2)` (since a sheet through `p` and `p₀` shares direction `p - p₀`, and at most `2` sheets can share `p - p₀`!). Applying the convexity slope bound `phiWeight_convex_slope` at `M_2` eliminates all `27` admissible `(r, M)` pairs (`q5_f2_affine_k2_smallM2_contra` for `M_2 ≤ 2`, `q5_f2_affine_k2_largeM2_contra` for `M_2 ≥ 3`).
   - **`k = 3` (`K_2 = 64`):** `phiWeight_two_mul_le` and `epMin_sq_bound` yield `(M + 1)² ≤ 12·64 + 5 = 773` (`⇒ M ≤ 26`) and `4·63·62 ≤ (3 M + 2)·192`, handled directly by integer arithmetic.
   - **`k ≥ 4` (`K_2 ≥ 256`):** Eliminated uniformly by `ip_f2_kge4_arith_contra`.
4. **Corollaries:** `cover(Q_5⁻¹(0), 𝔽₂) ∈ [19, 20]` (`ip_f2_b5_affine_cover_bracket_19_20`), and since `|Q_5⁻¹(1)| = 496` with every sheet in `Q_5⁻¹(1)` having dimension `≤ 4` (`≤ 16` points, by `hyperbolic_no_dim_b_sheet_in_nonzero_fiber`), `|I_1| ≥ ⌈496 / 16⌉ = 31`, giving **`full_cube_cover(Q_5, 𝔽₂) ∈ [50, 51]`** (`ip_f2_b5_full_cube_cover_bracket_50_51`).

---

## Section 4 — Front B2: Exact `minAvoidCodim(3, 4, K) = 4` Over EVERY Field `K`

### 4.1 `GL_3(K)` Surjectivity Engines (Zero Determinants, Valid in Every Characteristic)
1. **`gl3_hits_codim1`:** For any nonzero `A ∈ Mat_{3×3}(K)` and `c ∈ K`, there exists `P ∈ GL_3(K)` with `matDot(A, P) = c`:
   - If `A i j ≠ 0` with `i ≠ j`: take the transvection `P(t) = I + t E_{ij}`.
   - If `A i i ≠ 0`: pick `k ≠ i`, let `S` be the swap permutation `(i k)`, and take `P(t) = (I + t E_{ik}) S = S + t E_{ii}`.
2. **`trace_inv_add_trace_surjective_gl3`:** For any `A, B ∈ Mat_{3×3}(K)` with `(A, B) ≠ (0, 0)` and any `c ∈ K`, there exists `P ∈ GL_3(K)` with `matDot(A, P) + matDot(B, P⁻¹) = c`.
   - *Proof:* Varying `P(t) = P₀ (I + t E_{ij})` (`i ≠ j`) gives `P(t)⁻¹ = (I - t E_{ij}) P₀⁻¹` with linear `t`-slope `(Aᵀ P₀ - P₀⁻¹ Bᵀ)_{j, i}`. If any slope is nonzero, solve linearly for `t`.
   - Otherwise `D(P₀) := Aᵀ P₀ - P₀⁻¹ Bᵀ` is diagonal for EVERY `P₀ ∈ GL_3(K)`.
   - Plugging `P₀ = I` gives `A_{ij} = B_{ij}` for all `i ≠ j`. Plugging `P₀ = I + E_{ab}` (`a ≠ b`) and subtracting `P₀ = I` shows `Aᵀ E_{ab} + E_{ab} Bᵀ` is diagonal for all `a ≠ b`:
     - Entry `(a, b)` gives `A_{aa} + B_{bb} = 0` for all `a ≠ b` ⇒ `A_{00} = A_{11} = A_{22} = λ`, `B_{00} = B_{11} = B_{22} = -λ`.
     - Entry `(d, b)` for the third index `d ∉ {a, b}` gives `A_{ad} = 0` for all `a ≠ d` ⇒ `A = λ I, B = -λ I`.
   - Finally, plug the characteristic-free unit matrix:
     $$C_0 = \begin{pmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \\ 1 & 1 & 0 \end{pmatrix}, \qquad C_0^{-1} = \begin{pmatrix} -1 & 0 & 1 \\ 1 & 0 & 0 \\ 0 & 1 & 0 \end{pmatrix}.$$
     Then `(D(C_0))_{0, 1} = λ (C_0 + C_0⁻¹)_{0, 1} = λ (1 + 0) = λ = 0`, contradicting `(A, B) ≠ (0, 0)`!
3. **`matmul_33_codim1_surjective`:** Every codim-1 equation `matDot(A, X) + matDot(B, Y) = c` (`(A, B) ≠ (0, 0)`) hits every `T ∈ Mat_{3×3}(K)`:
   - Set `X = P`, `Y = (P⁻¹ T)ᵀ` (`X Yᵀ = T`, `matDot(B, Y) = matDot((T B)ᵀ, P⁻¹)`). If `A ≠ 0 ∨ (T B)ᵀ ≠ 0`, `trace_inv_add_trace_surjective_gl3` solves it.
   - Otherwise `A = 0` and `B ≠ 0`: set `Y = P`, `X = T (P⁻¹)ᵀ` and invoke `gl3_hits_codim1` on `B`.

### 4.2 Rank-1 Rigidity & Avoiding-Direction Lemma (`3 × 4` Pencils, Arbitrary Field `K`)
- **`rank_one_rigidity_general`:** If `S ≤ Mat_{3×b}(K)` has `dim S ≥ 2` and `∀ n ∈ K^b, dim(S *ᵥ n) ≤ 1`, then `∃ u ≠ 0, ∀ M ∈ S, ∃ w, M = u ⊗ wᵀ`. (Works over `𝔽₂` as well as infinite fields: if `M ∈ S` had rank `≥ 2`, testing at `n₁, n₂, n₁ + n₂` forces every `M₂ ∈ S` to be a scalar multiple of `M`; otherwise every `M ∈ S` is rank-1, and for any two nonzero `w₀, w ∈ K^b` there exists `n ∈ K^b` with `w₀ · n ≠ 0 ∧ w · n ≠ 0` — even over `𝔽₂`!)
- **`exists_two_avoiding_n_of_dim2`:** If `U₀, U₁ ∈ Mat_{3×4}(K)` have `U₀ n₁, U₁ n₁` linearly independent for some `n₁`, then there exists `n₂ ∉ K · n₁` with `U₀ n₂, U₁ n₂` linearly independent. (Restricting to a 3-dim complement `H` of `K · n₁`: if `U₀|_H, U₁|_H` are independent, `rank_one_rigidity_general` forces them to share a 1-dim column space, so `dim H = 3 > 2` gives `h₀ ∈ H \ {0}` in their common kernel and `n₂ = n₁ + h₀` works; if dependent, `M' = c₀ U₀ + c₁ U₁` vanishes on `H`, and testing `n₁ + h₁, n₁ + h₂, n₁ + h₁ + h₂` for independent `h₁, h₂ ∈ H` contradicts independence of `M' n₁, M'' n₁`!)

### 4.3 Master Classification (`matmul_34_surjective_of_codim_le_3` & `matmul_34_exact_min_avoid_codim`)
Represent any codim-3 affine sheet `z₀ + W ⊆ Mat_{3×4}(K)²` by 3 linearly independent equations `L_r(X, Y) = matDot(U_r, X) + matDot(V_r, Y) = c_r` (`r ∈ Fin 3`), and dispatch cleanly:
- **Case 1 (`∃ n, dim(span U *ᵥ n) = 3`):** Pick `P ∈ GL_4(K)` with row 0 equal to `n`, set `Y = [0 | I₃] (P⁻¹)ᵀ` (so `Y *ᵥ n = 0`), `X₀ = [0 | T] P` (`X₀ Yᵀ = T`), and add `x₀ ⊗ nᵀ` solving all 3 equations `x₀ · (U_r n) = c_r - L_r(X₀, Y)`.
- **Case 2 (`∃ n, dim(span U *ᵥ n) = 2`):** Row-reduce so `U'_0 n, U'_1 n` are independent and `U'_2 n = 0`.
  - *Subcase α (`¬(U'_2 = 0 ∧ V'_2 = v₂ ⊗ nᵀ)`):* Changing column coordinates by `P` (`row 0 = n`) with col 0 of `Ỹ` set to 0 makes `L'_2` a nonzero codim-1 equation on `Mat_{3×3}(K)²`; `matmul_33_codim1_surjective` solves `X₃ Y₃ᵀ = T` and `L'_2 = c'_2`, then col 0 `x₀` of `X̃` solves `L'_0, L'_1` (`matmul_34_case2_alpha`).
  - *Subcase β (`U'_2 = 0 ∧ V'_2 = v₂ ⊗ nᵀ` with `v₂ ≠ 0`):* `exists_two_avoiding_n_of_dim2` produces `n' ∉ K · n` with `U'_0 n', U'_1 n'` independent; since `n' ∉ K · n`, `V'_2` is NOT of the form `v'₂ ⊗ (n')ᵀ`, reducing directly to Subcase α at `n'`!
- **Case 3 (`∃ n, dim(span V *ᵥ n) ≥ 2`):** Swap `(X, Y, T) ↔ (Y, X, Tᵀ)` and apply Cases 1–2 (`matmul_34_case_ge2_U`).
- **Case 4 (`∀ n, dim(span U *ᵥ n) ≤ 1 ∧ dim(span V *ᵥ n) ≤ 1`):** Since `dim(span U) + dim(span V) ≥ 3`:
  - *Subcase 4a (`dim(span U) ≥ 2 ∧ dim(span V) ≥ 2`):* `rank_one_rigidity_general` makes both 1-row (`U_r = u_X ⊗ a_rᵀ, V_r = u_Y ⊗ b_rᵀ`). Left-multiplying `X, Y` by units sending `u_X, u_Y ↦ e_0` reduces the 3 equations purely to rows `(x₀, y₀) ∈ K^4 × K^4`, solved with `x₀ ≠ 0, y₀ ≠ 0, x₀ · y₀ = T'_{0,0}` by `codim3_k4_hits_nonzero` and completed to `X' Y'ᵀ = T'` by `schur_extend_34`.
  - *Subcase 4b (`dim(span U) ≤ 1, dim(span V) ≥ 2`, or symmetrically swapped — `matmul_34_case4b`):* `span V` is 1-row (`V_r = u_Y ⊗ b_rᵀ`), so after sending `u_Y ↦ e_0`, rows 1 and 2 of `Y'` are completely free:
    - If `U = 0`: pick nonzero `y` solving `b_r · y = c_r`, change column basis so `y ↦ e_0`, set `X̃ = [T'_{*,0} | I₃]`, and solve for rows 1, 2 of `Ỹ`.
    - If `dim(span U) = 1`: row-reduce to `U'_0 = M₁ ≠ 0`, `U'_1 = U'_2 = 0` with `b'_1, b'_2` independent. The 2-dim affine space `S_y = {y | b'_1 · y = c'_1 ∧ b'_2 · y = c'_2}` contains two linearly independent vectors `y₁, y₂`, at most one of which can satisfy `M₁ = u ⊗ yᵀ`; for the other `y`, `M₁` has nonzero projection on the complementary 3-space, so `gl3_hits_codim1` yields an invertible `P₃ ∈ GL_3(K)` hitting `L'_0 = c'_0`, and `(P₃)⁻¹` solves for rows 1, 2 of `Ỹ`.

Combining `matmul_34_surjective_of_codim_le_3` with `Track20.matmul_rect_zero_row_avoiding_witness` yields:
- **Exact `minAvoidCodim(3, 4, K) = 4`** over EVERY field `K` (`matmul_34_exact_min_avoid_codim`),
- **Sheet-cover lower bound `≥ |K|^4`** (`matmul_34_sheet_cover_lb`), and
- **Upgraded `(3, 4)` `𝔽₄`-sound `Res(⊕)` bounds** (`res_xor_f4_matmul_34_upgraded_lb`): width `≥ 4` for every input clause with nonempty falsifier sheet, Boolean input-line-index count `≥ 16` (from avoiding codimension alone; Track 14's monochromatic cube bound gives `≥ 24` on `rectMatmulUnsatPoly`), and `𝔽₄`-domain cover (with clause-dependent avoided targets) `≥ 256`!
