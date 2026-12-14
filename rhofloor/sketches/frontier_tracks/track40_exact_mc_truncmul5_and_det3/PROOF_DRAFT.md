# Track 40 Proof Draft: Unconditional Pure-Kernel Proofs for `MC(IsDivAlg4) ≥ 9`, `MC(GF(16)) = 9`, `MC(CycMul₅) = 10`, `MC(CycMul₃) = 4`, `MC(nonbilin_bent4) = 8`, `MC(CycMul_{2^k}) = MC(TruncMul_{2^k})`, and `det₃` Trace Slices

This document presents the complete mathematical architecture behind the Lean 4 formalization in `Track40Core.lean`, `Track40DivAlg.lean`, and `Track40.lean`. Every claim below is formalized unconditionally in Lean 4 without external solvers or unverified assumptions.

---

## 1. Circuit Models and Quadratic Polar Equivalence (`Track40Core.lean`)

### 1.1 Circuit Definitions & Exact `MCCircuit ↔ B2Circuit` Equivalence
- **`MCCircuit n m`**: A straight-line program of `g = mcSize` binary `AND` gates over `𝔽₂`, where gate `t` computes `L_t(x, w_0, ..., w_{t-1}) · R_t(x, w_0, ..., w_{t-1})` for arbitrary affine forms `L_t, R_t`, followed by `m` affine output combinations. No restriction on multiplicative depth is imposed.
- **`B2Circuit n m`**: A straight-line circuit over the full 16-gate binary basis `B₂` (every 2-input Boolean function `{0, 1}² → {0, 1}` given by a 4-bit truth table), where `nlCount` counts only the 8 nonlinear gates (`deg = 2`, i.e., `op 0 0 + op 0 1 + op 1 0 + op 1 1 = 1` in `𝔽₂`).
- **`b2Circuit_to_mcCircuit` & `mcCircuit_to_b2Circuit`**:
  - Every `B2Circuit n m` translates deterministically into an `MCCircuit n m` computing the exact same map with `C'.mcSize = C.nlCount`, because every nonlinear 2-input Boolean gate has the unique ANF `(u + c₂)(v + c₁) + (c₀ + c₁ c₂)` (1 `AND` gate) and every linear gate is affine (0 `AND` gates).
  - Conversely, for every `n ≥ 1` (`0 < n`, providing an input wire to anchor constant-value linear gates), `mcCircuit_to_b2Circuit` compiles any `MCCircuit n m` into a `B2Circuit n m` computing the exact same map with `C'.nlCount = C.mcSize`, by expanding every `MCAffine` evaluation via linear gates `fun u v => u + mask_i * v` (`isNonlinear = false`) and each `AND` gate via `fun u v => u * v` (`isNonlinear = true`).
  - Hence unrestricted `MC(F)` and full-`B₂` nonlinear count `B₂.nlCount(F)` coincide identically for every Boolean map on `n ≥ 1` inputs.
- **`HasDepth1QMC F k`**: Existence of an `MCCircuit` of size `k` whose `k` `AND` gates take only affine functions of the primary inputs `x` (multiplicative depth 1).

### 1.2 Polar Matrix & Depth-1 Equivalence
For any `f : 𝔽₂ⁿ → 𝔽₂`, define its polar form `B_f(u, v) = f(u + v) + f(u) + f(v) + f(0)` and symmetric alternating matrix `(polarMat f)_{i,j} = B_f(e_i, e_j)` with `quadRank f := rank(polarMat f)`.
- **`biasSum_sq_eq_of_full_quadRank`** (Weyl squaring): For any quadratic `f : 𝔽₂ⁿ → 𝔽₂`,
  `(∑_x (-1)^{f(x)})² = ∑_h ∑_x (-1)^{f(x+h) + f(x)} = 2^n · ∑_{h ∈ ker(polarMat f)} (-1)^{f(h) + f(0)}`.
  In particular, if `quadRank f = n` (a bent quadratic function), then `ker(polarMat f) = {0}` and `|biasSum f| = 2^{n/2}` (for `n = 8`, `|biasSum f| = 16`).
- **`hasDepth1QMC_iff_polarMat_span`**: For any quadratic map `F : Fin m → BFun n`, `HasDepth1QMC F k` holds if and only if there exist `k` pairs `(u_t, v_t) ∈ (𝔽₂ⁿ)²` such that `polarMat (F j) ∈ span{wedgeMat u_t v_t : t < k}` for all `j`, where `wedgeMat u v = u vᵀ + v uᵀ` has rank `≤ 2`.

---

## 2. Bent Slack-4 Rigidity at `n = 8, d ≥ 3` (`Track40Core.lean`)

Let `F : Fin d → BFun 8` (`d ≥ 3`) be a bent quadratic map — meaning every nonzero linear combination `c · F` (`c ∈ 𝔽₂ᵈ \ {0}`) is quadratic with `quadRank (c · F) = 8` (equivalently `|biasSum (c · F)| = 16`).

### 2.1 Helper-Terminal Decomposition & Backward-Expansion DP
Suppose an unrestricted arbitrary-depth circuit `C` of size `g` computes `F`. Scanning the gates in topological order relative to the target subspace `S = V ⊔ span(F)` (where `V = affineSubmodule 8`) partitions the `g` gates (`HelperTerminalDecomp`, `Track40Core.lean:2870–2902`) into `d` linearly independent **terminal gates** `q_0, ..., q_{d-1} ∈ S` spanning `S` mod `V`, and `h = g - d` **helper gates** `H_0, ..., H_{h-1}`, with monotone index bounds `before : Fin d → ℕ` (`before i ≤ h`) and exact decompositions:
- Each helper `H_r` (`r < h`) satisfies
  `H_r = (∑_{s < r} (uvH r).1 s • H_s + α_r) · (∑_{s < r} (uvH r).2 s • H_s + β_r)`,
  where `α_r, β_r ∈ V ⊔ span{q_i : before i ≤ r}`.
- Each terminal `q_i` (`i < d`) satisfies
  `q_i = (∑_{r < h} cT i r • H_r) + (∑_{r < h} uT i r • H_r + α_i) · (∑_{r < h} vT i r • H_r + β_i) + γ_i`,
  where `α_i, β_i, γ_i ∈ V ⊔ span{q_j : j < i}` and `cT i r = uT i r = vT i r = 0` for `r ≥ before i`.

**Crucial distinction:** Zero helper-dependency masks (`(uvH r) = (0, 0)` or `uT i = vT i = 0`) mean only that a gate's inputs do not use earlier **helper** wires `H_s` — they do **not** by themselves make the gate depth-1, because `α_r, β_r, α_i, β_i` may still depend linearly on earlier quadratic **terminal** wires `q_j`!

Using the Fourier-collapse identity on a single `AND` gate `L · R`:
`(-1)^{L · R} = ½ (1 + (-1)^L + (-1)^R - (-1)^{L+R})`,
expanding `q_i` and `q_i + q_j` backward from the last helper down to `V ⊔ span{q}` yields an integer upper bound `dpEval` on the L1 character mass:
- At step `j`, with helper-dependency masks `(u_j, v_j) ∈ (𝔽₂ʲ)²`:
  - `dpStep(j, u_j, v_j, prev)(s) = 2 · prev(lo)` if bit `j` of `s` is `0`,
  - `dpStep(j, u_j, v_j, prev)(s) = prev(lo) + prev(lo ⊕ u_j) + prev(lo ⊕ v_j) + prev(lo ⊕ u_j ⊕ v_j)` if bit `j` of `s` is `1`.
- Because `dpStep` depends only on the subspace `span{u_j, v_j} ≤ 𝔽₂ʲ`, canonicalizing each `(u_j, v_j)` via `canonPair` collapses all `h = 3` helper topologies to `1 × 2 × 5 = 10` cases and all `h = 4` helper topologies to `1 × 2 × 5 × 15 = 150` cases.

### 2.2 Exact Pure-Kernel Classification & Flattening (`bent8_mc_ge_d_add_4`, `bent8_slack4_rigidity`)
1. **Impossibility of `h ≤ 3` (`bent8_mc_ge_d_add_4`):**
   At `h = 3`, every terminal `q_i` must satisfy `256 ≤ d3[cT i] + d3[cT i ⊕ uT i] + d3[cT i ⊕ vT i] + d3[cT i ⊕ uT i ⊕ vT i]`. Exhaustive pure-kernel verification over all `10 × 8³` tuples proves this inequality holds uniquely when all helper masks `(uvH)` are `0`, `cT i = 7`, and `uT i = vT i = 0`. For `i = 0, 1`, this forces `cT 0 = cT 1 = 7`, so `q_0 + q_1` cancels all three helpers and collapses via `deg2_product_polar_rank_le_2` (which gives `quadRank(A · B + a • A + b • B) ≤ 2` for some `a, b ∈ 𝔽₂`) to a polar-rank `≤ 4 < 8` combination — contradiction! Thus **`MC(F) ≥ d + 4`** for every `d ≥ 3` bent quadratic map on `𝔽₂⁸`.
2. **Exact 150-Topology Classification at `h = 4` (`h4_m4_non_surviving_noTriangle`, `h4_m4_dim2_allTriCosetsDepth1`):**
   With `d ≥ 3`, any three distinct terminals `i₀, i₁, i₂` produce three terminal cosets `(A, B, C)` forming a `(t₁, t₂)`-triangle (`sum_A ≥ 512`, `sum_{A ⊕ B} ≥ 1024`, etc.). Pure-kernel `decide` over all `150` canonical topologies yields an exact `134 + 1 + 11 + 4 = 150` partition:
   - **134 topologies** have ZERO `(t₁, t₂)`-triangles (`h4_m4_non_surviving_noTriangle`) and are eliminated immediately.
   - **1 `dim = 0` helper topology** (`uvH = (0, 0)` on all 4 helpers): Note that even here a valid `(t₁, t₂)`-triangle with non-singleton terminal cosets exists — namely `(0, 0, 15, 15)`, `(11, 11, 13, 13)`, `(7, 7, 14, 14)` — and helpers/terminals may still depend on earlier quadratic terminals `q_j`. In particular, when `before 0 = 3`, the final helper `H_3` can depend on `q_0` and be non-quadratic; that case is handled together with the `11` `dim = 1` topologies in the unified `dim ≤ 1` strict-bias branch at `Track40Core.lean:4628`. When all 4 helpers are quadratic, the flattening proof iteratively absorbs each gate's quadratic polar matrix into a span of rank-`≤ 2` wedges using `deg2_product_polar_rank_le_2` and `nested_depth2_all_variants`.
   - **11 `dim = 1` helper topologies** (exactly one helper `H_k` with `v_k = 0`, all other `uvH = 0`): Either every helper is already quadratic (falling back to the flattened quadratic-helper induction), or the unique non-quadratic helper `H_k` factors into quadratic/affine pieces whose colliding non-quadratic product is flattened via `strict_bias_of_quad_mul_affine_nonquad`, `bent_product_strict_bias`, and `strict_bias_colliding_rank_le_2` (at `Track40Core.lean:4628`).
   - **4 `dim = 2` helper topologies** (`(1,2),(1,4),(2,4)` at `k = 3` and `(1,2)` at `k = 2`, `Track40Core.lean:4886–5285`): `h4_m4_dim2_allTriCosetsDepth1` proves that every triangle-participating terminal `q_i` has zero helper-input masks (`uT i = vT i = 0`, while still allowing earlier-terminal dependence `α_i, β_i, γ_i ∈ V ⊔ span{q_{<i}}`) and pins `cT i` to either `15 ^^^ (1 <<< k)` or bit `k = 1`.
     - If `H_k` were quadratic, the quadratic-helper flattening applies directly.
     - Otherwise `H_k` is non-quadratic: since `q_0` has `α₀, β₀, γ₀ ∈ V`, `cT 0 k` must be `0` (so `cT 0 = 15 ^^^ (1 <<< k)`). For `q_1`, `cT 1 k` must be `1` (otherwise `cT 1 = cT 0` cancels all 4 helpers in `q_0 + q_1`, and `deg2_product_polar_rank_le_2` forces a nonzero target `e • q_0 + q_1` to have `quadRank ≤ 4 < 8`). With `cT 1 k = 1`, the terminal product `T_1 = (e_{α1} • q_0 + L_{α1})(e_{β1} • q_0 + L_{β1})` satisfies `IsQuad(T_1 + H_k)` and `¬ IsQuad T_1`; factoring `T_1 = P_1 · R_1` (`P_1` quadratic, `R_1` affine) and applying `strict_bias_of_quad_mul_affine_nonquad` produces a rank-`≤ 2` quadratic `q*` with `2^8 < 2 |biasSum(T_1 + q*)|`. Applying `strict_bias_colliding_rank_le_2` to `T_1 + P_H · Q_H` then places `polarMat(q_1)` inside a 6-wedge span (3 other helpers + `T_0` + `q*` + 1 colliding wedge), and the remaining `d - 2` terminals extend this inductively to `d + 4` wedges total!
   Consequently, EVERY `MCCircuit` with `mcSize ≤ d + 4` (and EVERY `B2Circuit` with `nlCount ≤ d + 4`) yields **`HasDepth1QMC F (d + 4)`** (`bent8_slack4_rigidity`, `bent8_slack4_b2_rigidity`).

---

## 3. Universal `MC ≥ 9` for All 4D Binary Division Algebras & Exact `MC(GF(16)) = 9` (`Track40DivAlg.lean`)

Let `M : Fin 4 → M₄(𝔽₂)` satisfy `IsDivAlg4 M`: for every nonzero `c ∈ 𝔽₂⁴`, `∑_k c_k M_k ∈ GL₄(𝔽₂)`. The corresponding bilinear map `bilinMap M : Fin 4 → BFun 8` has block-skew polar matrices
`polarMat (c · bilinMap M) = [[0, A_c], [A_cᵀ, 0]]`, where `A_c = ∑_k c_k M_k` is invertible, so `quadRank = 8` for all 15 nonzero `c`.

Suppose for contradiction that `MC(bilinMap M) ≤ 8`. By `bent8_slack4_rigidity` (`d = 4`, `4 + 4 = 8`), `HasDepth1QMC (bilinMap M) 8` holds, so the 4D subspace `V = span{polarMat (bilinMap M j)} ⊂ Alt₈(𝔽₂)` lies inside `span{W_0, ..., W_7}` for 8 rank-`≤ 2` wedges `W_t = wedgeMat u_t v_t`.

### 3.1 `[8, 4, 4]` Hamming Code `H₈` Structure (`code_8_4_4_equiv_H8`, `orth_H8_affine`)
Choose a `4 × 8` coefficient matrix `Cm` (`Track40DivAlg.lean:4099–4104`) expressing each of the four target basis polar matrices as `polarMat (bilinMap M j) = ∑_t Cm j t • W_t`, and let `C ⊂ 𝔽₂⁸` be the row space of `Cm`. For every nonzero `c ∈ 𝔽₂⁴`, the linear combination `λ = cᵀ Cm` satisfies `∑_t λ_t W_t = polarMat (c · bilinMap M)`, which has rank `8`; since each `W_t` has rank `≤ 2`, subadditivity of matrix rank forces `wt(λ) ≥ 4` (in particular `λ ≠ 0`, so the 4 rows of `Cm` are linearly independent). Thus `C` is a binary `[8, 4, 4]` linear code. We prove unconditionally (`code_8_4_4_equiv_H8`) that every `[8, 4, 4]` binary code is permutation-equivalent to the extended Hamming code `H₈` (`[0xFF, 0xAA, 0xCC, 0xF0]`).

Since `H₈` is self-dual (`H₈^⊥ = H₈`), the block-zero diagonal conditions (`UL = 0`, `LR = 0` on every `W ∈ V`, reflecting the two canonical 4D Lagrangian subspaces `𝔽₂⁴ × {0}` and `{0} × 𝔽₂⁴` of a bilinear map) force both `4×4` diagonal alternating families `A(x) = wedgeMat (ua x) (va x)` and `B(x) = wedgeMat (ub x) (vb x)` (`x ∈ 𝔽₂³`) to be orthogonal to `H₈`, hence **affine maps `𝔽₂³ → {pf₄ = 0} ⊂ Alt₄(𝔽₂)`** (`orth_H8_affine`).

### 3.2 Zero-Family Elimination, 2-Way Klein-Quadric Dichotomy, & Analytic `Type I × Type I` Kill
Inside `qmc_divAlg4_ge_9` (`Track40DivAlg.lean:4277–4312`), the diagonal wedge families `A, B : Vec 3 → Alt₄(𝔽₂)` are split into three exhaustive cases:
1. **Identically zero diagonal family (`∀ x, A x = 0` or `∀ x, B x = 0`, `L4278–4304`):**
   If `A x = 0` everywhere (or `B x = 0` everywhere), then at every `x ∈ Vec 3` the vectors `ua x, va x` (resp. `ub x, vb x`) are collinear, so every cross-block `X x = outerMat (ua x) (vb x) + outerMat (va x) (ub x)` drops to rank `≤ 1`. This is immediately ruled out by **`rank1_H8_contradiction`**: 8 rank-`≤ 1` matrices in `M₄(𝔽₂)` cannot have every nonzero `H₈`-linear combination invertible.
2. **2-Way Klein-Quadric Dichotomy for Nonzero Affine Wedge Families (`klein_quadric_dichotomy`, `L1336–1351`):**
   When both `A` and `B` are nonzero (`∃ x₀, A x₀ ≠ 0` and `∃ y₀, B y₀ ≠ 0`), `klein_quadric_dichotomy` classifies any nonzero affine map `A : Vec 3 → {pf₄ = 0} ⊂ Alt₄(𝔽₂)` completely algebraically into **two** alternatives:
   - *(Type-II plane)* There exists a non-constant affine 2-plane `L x = c₀ + ℓ · x` (`ℓ ≠ 0`) and a nonzero vector `w₀ : Vec 4` such that on all 4 points `x` with `L x = 1`, `A x ≠ 0` and `(A x) w₀ = 0`. Since `ua x, va x ∈ im(A x) ⊥ w₀` on all 4 points, the corresponding weight-4 cross-block sum `(∑_{L x = 1} X x)` is annihilated by `w₀` (left or right), contradicting `IsDivAlg4`.
   - *(Full-Rank Type I)* `A` is injective on `Vec 3`, has a unique zero `zA : Vec 3`, and satisfies `∀ x, A x = wedgeMat u* (w x)` for a fixed nonzero `u* : Vec 4` and an affine map `w : Vec 3 → Vec 4`.
3. **Analytic `Type I × Type I` Contradiction (`type1_plane_lemma_std` & `type1_type1_H8_contradiction`, `L2682–3716`):**
   When both `A` and `B` are Full-Rank Type I, normalizing `uA ↦ e₀`, `uB ↦ e₀`, and `zA ↦ 0` writes every cross-block (`x ∉ {0, zB}`) in standard form `type1Block (a x) (b x) (c x) (d x) w r` with determinant constraint `a x · d x + b x · c x = 1`.
   - **`type1_plane_lemma_std` (`L2682–2700`):** On any full-rank affine 2-plane sum of four `type1Block`s (with `a_i d_i + b_i c_i = 1` and `w_3 = w_0 + w_1 + w_2`, `r_3 = r_0 + r_1 + r_2` linearly independent triples):
     1. At most one `i : Fin 4` has `d_i = 0`.
     2. If all four `d_i = 1`, then `∑_i b_i = 1` and `∑_i c_i = 1`.
     3. If `d_0 = 0` and `d_1 = d_2 = d_3 = 1`, then `a_0 + (b_1 + b_2 + b_3) + (c_1 + c_2 + c_3) = 1`.
   - When `zA = zB` (`type1_case_same_zero`), these parity constraints eliminate every choice of `d` analytically.
   - When `zA ≠ zB` (`type1_case_diff_zero` + `type1_diff_zero_3planes_kill`, `Track40DivAlg.lean:2965–3263` and `3383–3700`), applying `type1_plane_lemma_std` to the two `zB`-avoiding planes `{4,5,6,7}` and `{2,3,6,7}` yields the three parity equations `b₄+b₅+b₆+b₇ = 1`, `c₄+c₅+c₆+c₇ = 1`, and `a₂ + (b₃+b₆+b₇) + (c₃+c₆+c₇) = 1` alongside `p₁(2) = p₁(3) = 0` — an initial parameter space of `2^{11 + 2 + 4 - 3} = 2^{14} = 16,384` assignments. Rather than brute-forcing `16,384` cases in the kernel, `type1_diff_zero_3planes_kill` analytically deduces `q₁(1) = 1`, `p₁(1) = 1`, `q₁(3) = 0`, and `q₁(2) = 0` from invertibility of the three remaining planes `P₀, P₁, P₂`, and then kills all four `(Sb, Sc) ∈ 𝔽₂²` subcases via explicit kernel vectors of `P₀, P₁, P₂`!

Thus **`qmc_divAlg4_ge_9`**, **`mc_divAlg4_ge_9`**, and **`b2_nl_divAlg4_ge_9`** hold for EVERY 4D binary division algebra!

### 3.3 Exact `MC(GF(16)) = qMC(GF(16)) = B₂.nlCount(GF(16)) = 9` & Non-Bilinear Tightness Witness `nonbilin_bent4`
- **`isIrred4_isDivAlg4`**: Every irreducible quartic polynomial `p` over `𝔽₂` (`x⁴+x+1`, `x⁴+x³+1`, `x⁴+x³+x²+x+1`) defines a field `GF(16)` satisfying `IsDivAlg4`, so `MC(polyMul4 p) ≥ 9` and `B2.nlCount(polyMul4 p) ≥ 9`.
- **`mc_gf16_poly_le_9` & `b2_nl_gf16_poly_le_9`**: The 9 separated bilinear Karatsuba gates (`a₀b₀, a₁b₁, (a₀+a₁)(b₀+b₁), a₂b₂, a₃b₃, (a₂+a₃)(b₂+b₃), (a₀+a₂)(b₀+b₂), (a₁+a₃)(b₁+b₃), (a₀+a₁+a₂+a₃)(b₀+b₁+b₂+b₃)`) span all 7 product coefficients `c₀..c₆`, hence `polyMul4 p` for EVERY quartic `p`. Compiling via `mcCircuit_to_b2Circuit` gives the matching 9-nonlinear-gate `B₂` circuit, proving exact **`MC(GF(16)) = qMC(GF(16)) = B2.nlCount(GF(16)) = 9`** unconditionally in the Lean 4 kernel (recovering and generalizing Yuki Obuchi's exact `MC(GF(16)) = 9` result to all 4D binary division algebras and full `B₂` circuits).
- **`nonbilin_bent4`**: Combining 8 explicit non-separated wedges `(nonbilinU t, nonbilinV t)` in `𝔽₂⁸` via the `H₈` parity-check matrix `[0xFF, 0xAA, 0xCC, 0xF0]` yields a 4-output bent quadratic map with:
  - `nonbilin_bent4_qmc_le_8` & `nonbilin_bent4_b2_nl_le_8`: exact 8-gate depth-1 and `B₂` upper bounds.
  - `nonbilin_bent4_all_rk8`, `nonbilin_bent4_mc_ge_8`, `nonbilin_bent4_b2_nl_ge_8`: all 15 nonzero combinations have polar rank `8` (verified via 15 explicit `8×8` inverse matrices `nonbilinInvRows`), so `MC = qMC = B2.nlCount = 8` exact!
  - `nonbilin_bent4_no_lagrangian`: verified via 255 explicit witness vectors `nonbilinWitness` that NO 4D subspace `L ≤ 𝔽₂⁸` is simultaneously totally isotropic for all 4 polar forms (in fact the maximum common isotropic dimension is `3`). This proves that the common-Lagrangian/bilinearity structure of division algebras is **mathematically indispensable** for the jump from `8` to `9`!

---

## 4. Direct-Sum `AND` Splitting, Odd-`n` CRT, and Exact `MC(CycMul₅) = 10`, `MC(CycMul₃) = 4` (`Track40.lean`)

### 4.1 Linear-Map Invariance (`mc_linCompose_le`, `qmc_linCompose_le`)
For any input linear map `M : 𝔽₂^{n×n'}` and output linear map `O : 𝔽₂^{m'×m}`, pulling back every gate affine form via `mcAffineSubstLin M` and taking output linear combinations `mcAffineLinComb (O j')` preserves `mcSize` and depth-1 structure identically.

### 4.2 Exact Direct-Sum `AND` Splitting (`mc_and_directSum_ge`, `mc_and_directSum_le`)
Let `andDirectSum g : Fin (m + 1) → BFun (n + 2)` compute `(z₀ · z₁ ; g(z₂, ..., z_{n+1}))`.
In `mcProgram_kill_first2`, scan the gates of any unrestricted circuit `P : MCProgram (n + 2) g` in topological order:
- **Case 0 (no gate depends on `z₀` or `z₁`):** Every gate wire is a function of `x = (z₂, ..., z_{n+1})` alone, so output `0` is affine in `(z₀, z₁)`, contradicting `z₀ · z₁` (since `0 + 0 + 0 + 1 = 1 ≠ 0` over `𝔽₂`).
- **Case 1 (first gate `t` touching `{z₀, z₁}`):** One of its affine inputs `L` has coefficient `1` on `z₀` (or `z₁`). Setting that variable equal to the remaining affine form of `L` in `(x, w_0, ..., w_{t-1})` and the other variable to `0` forces gate `t` identically to `0`, eliminating gate `t` and rewriting all subsequent gates via `mcAffineCompose` into a circuit `C'` of size `mcSize - 1` computing `g(x)` identically!
Matching the trivial `+1`-gate upper bound (`mc_and_directSum_le`), we obtain exact **`MC((z₀ · z₁) ⊕ g) = 1 + MC(g)`** for ALL `g` and arbitrary-depth circuits!

### 4.3 General Odd-`n` CRT Ring Isomorphism (`mc_cycMul_odd_ge`, `mc_cycMul_odd_le`)
For any odd `n = 2k + 1` (`m = 2k`), `gcd(x + 1, 1 + x + ⋯ + x^{2k}) = 1` over `𝔽₂[x]` because `(1 + x + ⋯ + x^{2k})(1) = 2k + 1 ≡ 1 (mod 2)`. Explicitly, the CRT ring isomorphism
`Φ : 𝔽₂[x]/(x^{2k+1} - 1) ≅ 𝔽₂ × 𝔽₂[x]/(1 + x + ⋯ + x^{2k})`
is given by:
- Forward projection: `a ↦ (u_a ; v_a)` where `u_a = ∑_{i=0}^{2k} a_i` and `v_{a,i} = a_i + a_{2k}` (`i < 2k`).
- Inverse lift: `(u_a ; v_a) ↦ a` where `a_{2k} = u_a + ∑_{i=0}^{2k-1} v_{a,i}` and `a_i = v_{a,i} + a_{2k}` (using `∑_{i=0}^{2k-1} a_{2k} = 2k · a_{2k} = 0` in `𝔽₂`!).

The ring identity `crt_mul_ring_identity` proves both components directly via elementary finite sums, yielding explicit linear matrices `(crtLiftMat k, crtProjOutMat k)` and `(crtProjInMat k, crtLiftOutMat k)` establishing:
- `linCompose (crtLiftMat k) (crtProjOutMat k) (cycMul (2k + 1)) = andDirectSum (cycQuotMul (2k))`,
- `linCompose (crtProjInMat k) (crtLiftOutMat k) (andDirectSum (cycQuotMul (2k))) = cycMul (2k + 1)`.

Combining with `mc_linCompose_le`, `mc_and_directSum_ge`/`le`, and `mcCircuit_to_b2Circuit`:
- **`k = 2` (`n = 5`):** `cycQuotMul 4 = polyMul4 ![1, 1, 1, 1]` (`GF(16)` with exact `MC = qMC = B₂.nlCount = 9`) ⇒ **`MC(CycMul₅) = qMC(CycMul₅) = B2.nlCount(CycMul₅) = 10`**!
- **`k = 1` (`n = 3`):** `cycQuotMul 2 = GF(4)`. All 3 nonzero linear combinations of `GF(4)` have polar rank `4`, whereas any `≤ 2`-gate circuit with 2 outputs admits a nonzero output combination cancelling gate 2 (leaving polar rank `≤ 2 < 4`), giving exact **`MC(GF(4)) = qMC(GF(4)) = B2.nlCount(GF(4)) = 3`** (matching 3-AND Karatsuba) ⇒ **`MC(CycMul₃) = qMC(CycMul₃) = B2.nlCount(CycMul₃) = 4`**!

---

## 5. General `2^k` Cyclic–Truncated Equivalence (`Track40.lean`)

In characteristic `2`, `(y + 1)^{2^k} = y^{2^k} + 1` (by `choose_two_pow_eq_zero`: `C(2^k, s) ≡ 0 (mod 2)` for all `0 < s < 2^k`, proved from scratch via Vandermonde convolution `nat_choose_add_eq`). Hence substituting `x = y + 1` induces an **involutive ring isomorphism**
`𝔽₂[x]/(x^{2^k} - 1) ≅ 𝔽₂[y]/(y^{2^k})`
represented on coefficient vectors by the upper-triangular binary Pascal matrix `(pascalMat k)_{i,j} = C(j, i) mod 2`:
1. **`pascalMat_sq_eq_one`**: `(P_k²)_{i,j} = ∑_{r=i}^j C(r, i) C(j, r) = C(j, i) · 2^{j-i} ≡ δ_{i,j} (mod 2)`.
2. **`choose_mod_two_pow_eq`**: For `r < 2^k`, `C(u + v, r) ≡ C((u + v) % 2^k, r) (mod 2)`.
3. **`pascal_cycMul_eq_truncMul` & `pascal_truncMul_eq_cycMul`**: Combining Vandermonde with `choose_mod_two_pow_eq` and `P_k² = I`, `P_k · CycMul_{2^k}(P_k a, P_k b) = TruncMul_{2^k}(a, b)` and symmetrically `P_k · TruncMul_{2^k}(P_k a, P_k b) = CycMul_{2^k}(a, b)`.
4. **`mc_cycMul_pow2_iff_truncMul` & `qmc_cycMul_pow2_iff_truncMul`**: Unrestricted `MC(CycMul_{2^k}) = MC(TruncMul_{2^k})` and depth-1 `qMC(CycMul_{2^k}) = qMC(TruncMul_{2^k})` identically for EVERY `k : ℕ`!

---

## 6. Explicit 7-AND Circuits for Both Trace Hyperplanes of `det₃` (`Track40.lean`)

Let `A = [[a, b, c], [d, e, f], [g, h, i]]` over `𝔽₂`. Expanding along the bottom row `(g, h, i)` and sharing the 6 gates
- `g₀ = b · d`, `g₁ = c · (d + e + f)`, `g₂ = (b + c) · (d + f)`, `g₃ = (a + b + c) · f`,
- `g₄ = g · (g₀ + g₁ + g₂) = g · (b f + c e)`,
- `g₅ = h · (g₀ + g₂ + g₃) = h · (a f + c d)`,
leaves only the `i`-cofactor `i · (a e + b d)`:
- On the **trace-0 hyperplane** `i = a + e`: since `a e (a + e) = a² e + a e² = a e + a e = 0` in `𝔽₂`, the cofactor collapses to `(a + e) · (b d) = (a + e) · g₀` (1 extra gate `g₆` ⇒ **7 ANDs total**, `mc_det3_tr0_le_7`).
- On the **trace-1 hyperplane** `i = a + e + 1`: `a e (a + e + 1) = a e`, while `(a + e + 1) · a = a² + a e + a = a e` in `𝔽₂`! Thus `(a + e + 1)(a e + b d) = (a + e + 1)(g₀ + a)` (1 extra gate `g₆` ⇒ **7 ANDs total**, `mc_det3_rk3_tr1_le_7`)!

---

## 7. References & Provenance
- **Track 13 (`RhoFloor/Frontier/Track13.lean`):** Analytic Pfaffian proof of `MC(TruncMul₄) = MC(CycMul₄) = 8`.
- **Track 15 (`RhoFloor/Frontier/Track15.lean`):** 5-way penultimate-gate kernel dichotomy proving `7 ≤ MC(det₃) ≤ 8`, exact `MC(det₃|_{a=0}) = 6`, `{6, 7}` brackets on the `tr = 0` and `a + e = 1` hyperplanes, and `MC(TruncMul_{n+1}) ≥ MC(TruncMul_n) + 2` (`10 ≤ MC(TruncMul₅) ≤ 11`, `MC(TruncMul_n) ≥ 2n` for `n ≥ 4`).
- **J. Boyar, R. Peralta, D. Pochuev (2000) / R. Mirwald, C.-P. Schnorr (1992):** Multiplicative complexity of quadratic Boolean functions, polar-rank lower bounds, and affine basis elimination.
- **K. Nyberg (1991):** Maximum dimension `d ≤ n / 2` for vectorial bent functions `𝔽₂ⁿ → 𝔽₂ᵈ` (explaining why `(n = 8, d = 4)` is the extremal bent dimension attained by `GF(16)` and `nonbilin_bent4`).
- **M. Cenk, F. Özbudak (2010):** Bilinear complexity of multiplication in finite fields `GF(2^n)` (in particular bilinear rank `9` for `GF(16)`).
- **M. Cenk, F. Özbudak (2011) & S. Covanov (2019):** Bilinear complexity of truncated polynomial multiplication `TruncMul₅` over `𝔽₂` (`R(TruncMul₅) = 11`: upper bound in Cenk–Özbudak 2011; matching lower bound in Covanov 2019).
- **Yuki Obuchi (Dec 3, 2026, `ObuchiYuki/small-open-problems`, `gf16-multiplication-and-count-9`):** Exact unrestricted multiplicative complexity `MC(GF(16)) = 9` (here independently formalized and generalized to all 4D binary division algebras, including non-associative ones, and full `B₂` nonlinear gate count unconditionally inside the Lean 4 kernel).
