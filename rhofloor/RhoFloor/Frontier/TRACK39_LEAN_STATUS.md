# Track 39 Lean 4 Formalization Status (Universal All-`(s, k)` Exterior Symplectic Koszul Rigidity Dichotomy `2ks + 2` vs `2ks`, Constant-Degree-`D` Unstructured `(2, d - 2)` Peeling for `MM_n` & `f2MatSq n`, and Cubic × Cubic `Λ³ ∧ Λ³ → Λ⁶` Rigidity)

**Formalization file:** [`RhoFloor/Frontier/Track39.lean`](Track39.lean) (`5,937` lines, `213` total declarations: `155` public declarations — `20` public `theorem`s, `101` public `lemma`s, `31` public `def`s, `2` public `abbrev`s, `1` public `structure` — plus `58` private helpers: `55` private `lemma`s, `2` private `def`s, `1` private `structure`)

**Verification commands & results:**
```bash
cd rhofloor && \
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 \
  taskset -c 4 env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true RhoFloor/Frontier/Track39.lean
# Exit code: 0 (ZERO errors, ZERO warnings under -DwarningAsError=true; ~1m2s)

cd rhofloor && \
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 \
  taskset -c 4 env LEAN_NUM_THREADS=1 lake build RhoFloor.Frontier.Track39
# Exit code: 0 (Build completed successfully (6379 jobs), ~1m10s)
```

**Integrity audit:**
- **Imports (zero heavy shards):** Pure Mathlib4 (`Mathlib.Algebra.Field.ZMod`, `Mathlib.FieldTheory.Finite.GaloisField`, `Mathlib.LinearAlgebra.Matrix.ToLin`, `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`, `Mathlib.LinearAlgebra.Dimension.Finrank`, `Mathlib.LinearAlgebra.Dual.Lemmas`, `Mathlib.Data.Fintype.Card`, `Mathlib.Tactic`) + `RhoFloor.Frontier.Track23` + `RhoFloor.Frontier.Track30` + `RhoFloor.Frontier.Track35` + `RhoFloor.Frontier.Track36` (all four transitive `RhoFloor` imports are themselves 100% pure Mathlib4; zero Era-1/2 shards).
- **Forbidden-token audit (raw file, code + comments + docstrings):** `0` occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `maxHeartbeats`, or `maxRecDepth` (verified via case-insensitive scan across all `5,937` lines).
- **Compiler hygiene:** Strict `set_option autoImplicit false` and `set_option relaxedAutoImplicit false`; strictly `0` warnings under `-DwarningAsError=true`; default `200000` heartbeats throughout; strictly `< 6,000` lines (`5,937` lines).
- **Axiom audit:** All **155/155** public declarations (`20` public `theorem`s, `101` public `lemma`s, `31` public `def`s, `2` public `abbrev`s, `1` public `structure`) were independently verified via `#print axioms` through `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 4 env LEAN_NUM_THREADS=1 lake env lean`; every single declaration depends strictly on a subset of `[propext, Classical.choice, Quot.sound]` (`0` violations; full 155-declaration verbatim transcript in Section 3 below).
- **Companion Python verification:** [`sketches/frontier_tracks/track39_universal_exterior_koszul_all_k_s/verify_track39.py`](../../sketches/frontier_tracks/track39_universal_exterior_koszul_all_k_s/verify_track39.py) passed under `taskset -c 4 python3 -W error -B` with exit code `0` and zero warnings (all 8 checks A.1–A.4, B.1–B.2, C.1–C.2, including Check A.4 at the exact `exterior_qfold_koszul_rigidity_ext_fin` thresholds `min_rank = 10` (`s = 2`) and `14` (`s = 3`), and Check C.2 exhaustively verifying all `2^{3m} - 1` nonzero vectors up to all `4,095` nonzero vectors at `m = 4`; full verbatim transcript in Section 4 below).

---

## 1. Master Index of All 20 Public Theorems & Key Definitions

### Section 1 — Exterior Algebra `ExtAlg N` & Coordinate-Free `AlternatingMap` Bridge

| Tag | Lean Declaration Name | Location | What It Proves / Defines |
|---|---|---|---|
| `[INFRA]` | `ExtAlg` | [Track39.lean:L62](Track39.lean#L62) | Explicit finite exterior algebra `ExtAlg N` over `𝔽₂` (`coeff : Finset (Fin N) → ZMod 2`) equipped with `CommRing (ExtAlg N)`, `Module (ZMod 2) (ExtAlg N)`, and multiplication/scalar compatibility lemmas (`smul_mul_assoc'`, `mul_smul_comm'`, `mul_self_of_isHomog_pos`, `ExtAlg.IsHomog`, `finrank_homogSubmodule`). |
| `[INFRA]` | `wedgeAlt` | [Track39.lean:L458](Track39.lean#L458) | Coordinate-free shuffle exterior product `wedgeAlt : AltFormOn E p → AltFormOn E q → AltFormOn E (p + q)` over `𝔽₂` for arbitrary `E` and `p, q : ℕ` (bilinear, functorial under `compLinearMap`). |
| `[BRIDGE]` | `toExtAlg_wedgeAlt` | [Track39.lean:L763](Track39.lean#L763) | **Exact Algebra Isomorphism Bridge:** `toExtAlg (wedgeAlt α β) = toExtAlg α * toExtAlg β` for every `p, q : ℕ` and `α ∈ Λ^p(𝔽₂^N)`, `β ∈ Λ^q(𝔽₂^N)`, inducing `altFormEquivExtHomog` ([L847](Track39.lean#L847)) and `finrank_altFormOn = Nat.choose (finrank E) m` ([L856](Track39.lean#L856)). |

---

### Section 2 — Front A: Universal All-`(s, k)` Exterior Symplectic Koszul Rigidity Dichotomy (`2ks + 2` vs `2ks`)

| Tag | Lean Declaration Name | Location | What It Proves / Defines |
|---|---|---|---|
| `[ENGINE]` | `exists_adapted_equiv_of_regular` | [Track39.lean:L989](Track39.lean#L989) | Symplectic adapted basis splitting `e : (Fin N → 𝔽₂) ≃ₗ (Fin (1 + s + M) → 𝔽₂)` from any regular vector `v₀` (`|Reg| > 2^{N - 1}` via `exists_many_regular_vectors`, [L906](Track39.lean#L906)), decomposing `ω_i = ε · φ_i + ω̃_i` with `min_rank(ω^0) ≥ min_rank(ω) - 2s`. |
| `[ENGINE]` | `exterior_qfold_koszul_rigidity_ext_fin` | [Track39.lean:L2588](Track39.lean#L2588) | **Master `q`-Fold Inductive Theorem `Star(q, m)`:** For EVERY `s, q, m : ℕ` with `1 ≤ q` and `min_rank(ω) ≥ 2(q + m - 1)s + 2`, every homogeneous `m`-form `q`-fold syzygy `∑_{|I|=q} C_I · ∏_{i ∈ I} ω_i = 0` in `ExtAlg N` lies in `trivQFoldSubmodule q m ω` (strong induction on `D = q + m` across `m = 0`, `m = 1`, and adapted-basis filtration `Inv(0) → Inv(1) → ⋯ → Inv(m + 1)`). |
| `[FLAGSHIP]` | `exterior_kform_koszul_rigidity_all_s_k` | [Track39.lean:L3301](Track39.lean#L3301) | **Universal All-`(s, k)` Positive Koszul Rigidity (`min_rank ≥ 2ks + 2`):** On ANY finite-dimensional `𝔽₂`-space `E`, for EVERY `s ≥ 1` and EVERY `k ≥ 1`, if `min_rank(ω₁, …, ω_s) ≥ 2ks + 2` and `∑_i ω_i ∧ τ_i = 0` in `Λ^{k+2}(E)`, then `k = 1 ⇒ ∀ i, τ_i = 0` and `k ≥ 2 ⇒ ∃` symmetric `A_{ij} = A_{ji} ∈ Λ^{k-2}(E)` with `τ_i = ∑_j A_{ij} ∧ ω_j`! |
| `[EXACT]` | `finrank_ker_wedgeLeftAlt2_add_two` | [Track39.lean:L3501](Track39.lean#L3501) | **Exact `s = 1` Symplectic Koszul Complex Recurrence:** Whenever `rank(ω) ≥ 2(k + 2) + 2`, `ker(ω ∧ · : Λ^{k+2} → Λ^{k+4}) = im(ω ∧ · : Λ^k → Λ^{k+2})`, giving `dim ker_{k+2} + dim ker_k = C(dim E, k)`. |
| `[EXACT]` | `finrank_ker_wedgeLeftAlt2_eq_alt_sum` | [Track39.lean:L3561](Track39.lean#L3561) | **Exact All-`k` Alternating Kernel Dimension Formula (`s = 1`):** For EVERY `k : ℕ` with `rank(ω) ≥ 2k + 2`, `(finrank (ker (ω ∧ · : Λ^k → Λ^{k+2})) : ℤ) = ∑_{j=1}^{⌊k/2⌋} (-1)^{j-1} C(dim E, k - 2j)`. |
| `[SHARPNESS]` | `galois_kform_obstruction_family_all_s_k` | [Track39.lean:L3928](Track39.lean#L3928) | **Universal Pointwise-Sharp Galois Obstruction Family `(𝔽_{2^s})^{2k} ≅ 𝔽₂^{2ks}`:** For EVERY `s ≥ 1` and EVERY `k ≥ 1`, constructs explicit `ω : Fin s → Alt2FormOn (Fin (2ks) → 𝔽₂)` (`ω_i = b.coord i ∘ Ω`) paired with the dual `k`-forms `τ_i = λ(b_i · Τ)` (`λ = b.coord 0`, `Ω = ∑_{j=0}^{k-1} X_{2j} ∧ X_{2j+1}`, `Τ = det(X_{2b}(v_a))` over `GaloisField 2 s`), where EVERY nonzero `𝔽₂`-combination of `ω` has **exact rank `2ks`**, `∑_i ω_i ∧ τ_i = 0`, yet `τ` is **strictly non-Koszul** (nonzero at `k = 1`; not in `span{A_{ij} ∧ ω_j}` for any `A_{ij} ∈ Λ^{k-2}` at `k ≥ 2`, witnessed on the Lagrangian `k`-tuple `(e_0, e_2, …, e_{2k-2})`). |
| `[HEADLINE]` | `exterior_kform_koszul_exact_dichotomy_all_s_k` | [Track39.lean:L3992](Track39.lean#L3992) | **Universal Pointwise-Sharp Dichotomy (`2ks + 2` vs `2ks`) for Every `s ≥ 1, k ≥ 1`:** Packages the universal positive rigidity theorem (`min_rank ≥ 2ks + 2`) and the matching universal Galois obstruction family (`min_rank = 2ks`) into one unified theorem for all `(s, k)`. |

---

### Section 3 — Front B: All-Degree Boolean Bridge & Constant-Degree-`D` Unstructured `(2, d - 2)` Peeling for `MM_n` & `f2MatSq n`

| Tag | Lean Declaration Name | Location | What It Proves / Defines |
|---|---|---|---|
| `[BRIDGE]` | `f2DerivIter_mul_eq_wedgeAlt` | [Track39.lean:L4235](Track39.lean#L4235) | **Exact All-Degree `(p, q)` Boolean Derivative Product Law:** For EVERY `p, q : ℕ` and `f ∈ IsDegLe p`, `g ∈ IsDegLe q` on any `E / 𝔽₂`, `f2DerivIter (p + q) (f * g) x = wedgeAlt (topFormOn p f hf) (topFormOn q g hg)`. |
| `[BRIDGE]` | `exists_isDegLe_with_topFormOn` | [Track39.lean:L4259](Track39.lean#L4259) | **Surjective ANF Realization of Every `k`-Form:** Every alternating `k`-form `A ∈ AltFormOn E k` on finite-dimensional `E` is realized as `topFormOn k f hf = A` for an explicit degree-`≤ k` polynomial `f ∈ IsDegLe k`. |
| `[ENGINE]` | `downward_koszul_collapse_to_deg3` | [Track39.lean:L4377](Track39.lean#L4377) | **Zero-Cut Downward All-Degree Koszul Collapse (`D - 2 → ⋯ → 1`):** Under `min_rank(ω₁, …, ω_s) ≥ 2(D - 2)s + 2`, any `IsDegLe 3` sum `∑_a q_a · P_a` (`q_a ∈ IsDegLe 2`, `P_a ∈ IsDegLe (D - 2)`) collapses identically (with ZERO additional subspace cuts!) to `∑_a L_a · q_a + ∑_a d_a · q_a`, preserving support on every vanishing index (uniqueness of `(L_a, d_a)` follows separately from `linear_quad_sum_unique`, [L4332](Track39.lean#L4332))! |
| `[DEF]` | `IsGoodDeg3Gate`, `nonDeg3GateCount`, `IsDeg3OrUnstructured2DProgram` | [Track39.lean:L4488](Track39.lean#L4488), [L4499](Track39.lean#L4499), [L4508](Track39.lean#L4508) | Semantic gate predicates defining arbitrary constant-degree-`D` circuits where every gate takes either the existential `IsGoodDeg3Gate` branch (`∃` earlier-wire affine combinations `L₁, L₂` multiplying to the gate output with output, `L₁`, and `L₂` all in `IsDegLe 3`) or the earlier-wire `(2, D - 2)` factorization branch (zero rank cap on either operand, regardless of output degree — e.g., a degree-`≤ 3` output can arise from a `≥ 4`-degree factor whose top-degree terms cancel, such as `(1 + a + ab)(a + cd + abcd) = ab + cd + acd` over `𝔽₂`), with `nonDeg3GateCount P ≤ t` counting a gate if and only if `¬ IsGoodDeg3Gate P g` (i.e., no earlier-wire degree-`≤ 3` factorization exists). |
| `[FLAGSHIP]` | `unstructured_const_deg_D_collapse_to_deg3` | [Track39.lean:L4937](Track39.lean#L4937) | **Master Constant-Degree-`D` Unstructured `(2, d - 2)` Collapse:** For any `D ≥ 4`, `IsDeg3OrUnstructured2DProgram D P`, and `nonDeg3GateCount P ≤ t`, constructs `W₂ ≤ 𝔽₂^N` of codimension `≤ (D - 2) * (t * (t + 1) / 2) + 2 * t^2 + t` and a rebuilt program `P' : MCProgram N m` whose wires all have degree `≤ 3` **on `W₂`** with `degQuotDimOn P' 2 W₂ ≤ degQuotDim P 2`, preserving every `IsDegLe 3` linear wire combination identically on `W₂`. |
| `[HEADLINE]` | `track39_const_deg_D_unstructured_mm` | [Track39.lean:L5042](Track39.lean#L5042) | **Constant-Degree-`D` Unstructured `(2, d - 2)` `MM_n` Tensor-Rank Bound:** `f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + ((D - 2) * (t * (t + 1) / 2) + 2 * t ^ 2 + t))) ≤ 3150 * C.mcSize`. |
| `[HEADLINE]` | `track39_const_deg_D_unstructured_matsq_quarter_nsq` | [Track39.lean:L5069](Track39.lean#L5069) | **Constant-Degree-`D` Unstructured `(2, d - 2)` `f2MatSq n` Bound at Sharp `5/4 n²`:** `f2MMTensorRank (n / 2 - Nat.sqrt (degQuotDim C.program 2 + ((D - 2) * (t * (t + 1) / 2) + 2 * t ^ 2 + t))) ≤ 3150 * C.mcSize`. |

---

### Section 4 — Front C: Cubic × Cubic Degree-6 Rigidity (`Λ³ ∧ Λ³ → Λ⁶`), Universal `4 ≤ N ≤ 9` Impossibility Wall, `AG(2, 3)` Cartan Subspace, Contraction-Rank Rigidity at `22`, & Infinite Galois `coord_0(det)` Family

| Tag | Lean Declaration Name | Location | What It Proves / Defines |
|---|---|---|---|
| `[BRIDGE]` | `f2DerivIter_six_cubic_mul_cubic` | [Track39.lean:L5107](Track39.lean#L5107) | **Exact `(3, 3)` Degree-6 Boolean Bridge:** For any `f, g ∈ IsDegLe 3`, `f2DerivIter 6 (f * g) = topFormOn 3 f ∧ topFormOn 3 g`. |
| `[WALL]` | `cubic_wedge_cubic_wall_4_to_9` | [Track39.lean:L5177](Track39.lean#L5177) | **Universal `4 ≤ N ≤ 9` Cubic × Cubic Impossibility Wall:** For EVERY `4 ≤ N ≤ 9` and EVERY nonzero `τ ∈ Λ³(𝔽₂^N)`, `2 ≤ finrank (ker (τ ∧ · : Λ³ → Λ⁶))` (combinatorial `C(N, 3) - C(N, 6) ≥ 2` for `4 ≤ N ≤ 8`; evenness of alternating rank on the 84-dimensional Poincaré pairing `Λ³ × Λ³ → Λ⁹` for `N = 9`). |
| `[WITNESS]` | `ag23_cartan_isotropic_4dim_f2_9` | [Track39.lean:L5232](Track39.lean#L5232) | **Explicit 4-Dimensional `AG(2, 3)` Cartan Isotropic Subspace in `Λ³(𝔽₂^9)`:** Four linearly independent 3-forms `τ : Fin 4 → AltFormOn (Fin 9 → 𝔽₂) 3` (the 4 parallel classes of the affine plane `AG(2, 3)`) satisfying `τ a ∧ τ b = 0` for all `a, b : Fin 4`. |
| `[HEADLINE]` | `cubic_wedge_cubic_koszul_rigidity` | [Track39.lean:L5705](Track39.lean#L5705) | **Universal Cubic × Cubic Contraction-Rank Koszul Rigidity (`Λ³ ∧ Λ³ → Λ⁶`):** On ANY finite-dimensional `𝔽₂`-space `E`, if `τ ∈ Λ³(E)` is nonzero and `∀ v ≠ 0, 22 ≤ sympRank(ι_v τ)`, then EVERY `u ∈ Λ³(E)` with `τ ∧ u = 0` satisfies `u = 0 ∨ u = τ`, hence `finrank (ker (τ ∧ ·)) = 1`! |
| `[COROLLARY]` | `cubic_mul_cubic_deg5_koszul_rigidity` | [Track39.lean:L5826](Track39.lean#L5826) | **Boolean Degree-6 Cubic × Cubic Rigidity Corollary:** If `c₁, c₂ ∈ IsDegLe 3` on `E` and `topFormOn 3 c₁` has contraction rank `≥ 22` everywhere nonzero, then `IsDegLe 5 (c₁ * c₂) → IsDegLe 2 c₂ ∨ IsDegLe 2 (c₁ + c₂)`. |
| `[WITNESS]` | `galois_det3_contraction_rank_exact` | [Track39.lean:L5841](Track39.lean#L5841) | **Exact Contraction-Rank Family `coord_0(det)` on `(𝔽_{2^m})³ ≅ 𝔽₂^{3m}`:** For EVERY `m ≥ 1`, composes `det_{𝔽_{2^m}}` with the nonzero `𝔽₂`-linear coordinate projection `b.coord 0` (valid for every nonzero `𝔽₂`-linear functional on `𝔽_{2^m}`), constructing `τ_m ∈ Λ³(𝔽₂^{3m})` with `∀ v ≠ 0, sympRank(ι_v τ_m) = 2m` exactly! |
| `[WITNESS]` | `galois_det3_koszul_rigidity_all_m_ge_11` | [Track39.lean:L5923](Track39.lean#L5923) | **Infinite Non-Vacuous Rigidity Family (`m ≥ 11`, `N = 3m ≥ 33`):** Instantiates `cubic_wedge_cubic_koszul_rigidity` on `galois_det3_contraction_rank_exact` for every `m ≥ 11`, giving explicit rigid 3-forms `τ_m ∈ Λ³(𝔽₂^{3m})` with `dim ker(τ_m ∧ ·) = 1`. |

---

## 2. Honest Scope Matrix, Literature Positioning, & Non-Claims

| Topic | Exact Proved Scope in `Track39.lean` | Explicit Boundaries & Non-Claims |
|---|---|---|
| **Front A: Universal All-`(s, k)` Exterior Symplectic Koszul Dichotomy (`2ks + 2` vs `2ks`)** | Proves the complete pointwise-sharp dichotomy over `𝔽₂` for **EVERY `s ≥ 1` AND EVERY `k ≥ 1`**: `min_rank(ω) ≥ 2ks + 2` forces every `k`-form syzygy `∑ ω_i ∧ τ_i = 0` in `Λ^{k+2}(E)` to be Koszul-trivial (`τ_i = 0` at `k = 1`; symmetric `A_{ij} = A_{ji} ∈ Λ^{k-2}(E)` at `k ≥ 2`), matched pointwise at `min_rank = 2ks` by the explicit Galois family `(GaloisField 2 s)^{2k} ≅ 𝔽₂^{2ks}`. At `s = 1`, proves exactness of `(Λ^*(E), ω ∧ ·)` and the exact alternating sum `dim ker_k = ∑_{j=1}^{⌊k/2⌋} (-1)^{j-1} C(dim E, k - 2j)`. | 1. **Characteristic 2 specificity:** All theorems are over `ZMod 2`. Over `char ≠ 2`, `ω_i ∧ ω_i ≠ 0`, so diagonal symmetric Koszul terms `A_{ii} ∧ ω_i` do not vanish and the Koszul complex takes skew-symmetric certificates `A_{ij} = -A_{ji}` (`A_{ii} = 0`).<br>2. **Exact syzygy dimension for `s ≥ 2, k ≥ 4`:** Exact alternating dimension is formalized in Lean for `s = 1` (all `k ≥ 0`) and verified numerically for `s = 2, k = 1..3` in `verify_track39.py`; a closed-form general-`(s, k)` Hilbert series for `s ≥ 2, k ≥ 4` is not formalized. |
| **Front B: Constant-Degree-`D` Unstructured `(2, d - 2)` `MM_n` & `f2MatSq n` Peeling** | Proves arbitrary constant-degree-`D` (`D ≥ 4`) collapse to a program whose wires all have degree `≤ 3` **on `W₂`** for any circuit satisfying `IsDeg3OrUnstructured2DProgram D C.program` with `nonDeg3GateCount C.program ≤ t` (paying codimension `≤ (D - 2) * (t * (t + 1) / 2) + 2 * t^2 + t`), yielding unconditional tensor-rank extraction for `f2MM n` (via `degQuotDim C.program 2`) and `f2MatSq n` (at `5/4 n²` via Track 30). Zero operand rank cap on either the quadratic factor `q_a` or the degree-`(D - 2)` factor `P_a`. | 1. **Semantic gate predicate `IsDeg3OrUnstructured2DProgram D` ([L4508](Track39.lean#L4508)) & gate counting:** Every gate `g` must satisfy the disjunction `IsGoodDeg3Gate P g` (output and both earlier-wire factors in `IsDegLe 3`) OR an earlier-wire `(2, D - 2)` factorization. Crucially, either branch is allowed regardless of output degree — a degree-`≤ 3` gate need **not** take the first branch (for example, with earlier gates `ab, cd, abcd` and `D = 6`, the degree-3 gate `(1 + a + ab)(a + cd + abcd) = ab + cd + acd` qualifies through the second `(2, D - 2)` branch and counts toward `nonDeg3GateCount P ≤ t`). Cubic × cubic gates (`(3, 3)`, degree 6) and arbitrary higher-order products `(3, 4)`, etc. without such a factorization are outside `IsDeg3OrUnstructured2DProgram D`.<br>2. **Uses `degQuotDim 2` (not `d_mix`):** `track39_const_deg_D_unstructured_mm` extracts via `degQuotDim C.program 2` (NOT Track 30's `d_mix`).<br>3. **Finite-size positivity & linear-scale extraction:** Setting `B = degQuotDim C.program 2 + ((D - 2) * (t * (t + 1) / 2) + 2 * t^2 + t)`, nontrivial extraction requires `B < n^2` for `MM_n` (`n - Nat.sqrt B > 0`) and `B < (n / 2)^2` for `f2MatSq n` (`n / 2 - Nat.sqrt B > 0`). All Lean theorems are 100% unconditional; super-linear asymptotic lower bounds require an external lower bound on `f2MMTensorRank`. |
| **Front C: Cubic × Cubic `Λ³ ∧ Λ³ → Λ⁶` Wall & Contraction-Rank Rigidity** | Proves: (i) exact `(3, 3)` Boolean bridge `f2DerivIter 6 (c₁ * c₂) = τ₁ ∧ τ₂`; (ii) universal `4 ≤ N ≤ 9` impossibility wall `dim ker(τ ∧ ·) ≥ 2` for every nonzero `τ ∈ Λ³(𝔽₂^N)`; (iii) explicit 4-dimensional `AG(2, 3)` Cartan isotropic subspace in `Λ³(𝔽₂^9)`; (iv) universal contraction-rank Koszul rigidity (`∀ v ≠ 0, 22 ≤ sympRank(ι_v τ) ⇒ dim ker(τ ∧ ·) = 1`, plus Boolean degree-6 corollary); (v) exact contraction-rank family `τ_m = λ(det_{𝔽_{2^m}})` on `𝔽₂^{3m}` via nonzero `𝔽₂`-linear coordinate projection `λ = b.coord 0` (`sympRank(ι_v τ_m) = 2m`, yielding infinite non-vacuity for `m ≥ 11`). | 1. **Honest `N = 3` boundary:** At `N = 3`, `dim Λ³(𝔽₂^3) = C(3, 3) = 1`, so `ker(τ ∧ ·) = Λ³` has dimension `1` trivially (and `Λ³ = 0` for `N ≤ 2`). The non-Koszul impossibility wall (`dim ker ≥ 2`) holds precisely on `4 ≤ N ≤ 9`, with sharp onset of `dim ker = 1` at `N = 10` (verified by an explicit 9-term form in `verify_track39.py` Check C.2).<br>2. **Contraction-rank threshold `22` is sufficient, not proved tight:** Empirically (`verify_track39.py` Check C.2), `coord_0(det)` already attains `dim ker = 1` at `m = 4` (`N = 12`, uniform contraction rank `8` exhaustively verified over all `4,095` nonzero vectors), whereas `cubic_wedge_cubic_koszul_rigidity` proves rigidity unconditionally for contraction rank `≥ 22` (`m ≥ 11`, `N ≥ 33`). Closing the `[8, 22]` contraction-rank gap, generalizing to `s ≥ 2` cubic pairs `∑_{i=1}^s τ_i ∧ u_i = 0`, and extending Front B circuit collapse to `(3, 3)` gates remain open.<br>3. **No `(3, 3)` circuit collapse claimed:** Front C proves algebraic & single-product Boolean rigidity for `Λ³ ∧ Λ³ → Λ⁶`, NOT a full `MM_n` circuit-collapse theorem for cubic × cubic gates. |

### Scholarly Literature Positioning
- **Symplectic Hard Lefschetz & Koszul exactness over `𝔽₂`:** Over characteristic `0`, the Lefschetz operator `L_ω = ω ∧ ·` on `Λ^*(E)` is injective for `k ≤ r - 1` (`rank(ω) = 2r`), whereas over `𝔽₂` `ω ∧ ω = 0` turns `(Λ^*(E), ω ∧ ·)` into a genuine cochain complex! `exterior_kform_koszul_rigidity_all_s_k` ([L3301](Track39.lean#L3301)) and `finrank_ker_wedgeLeftAlt2_eq_alt_sum` ([L3561](Track39.lean#L3561)) prove exactness of this characteristic-2 symplectic Koszul complex in ALL degrees `k` below `r` (`rank ≥ 2k + 2`), and extend it simultaneously to `s`-tuples of 2-forms at the exact sharp threshold `2ks + 2`.
- **Weil-descent obstructions over `𝔽_{2^s}^{2k}`:** Generalizing Track 35 (`k = 2`, `𝔽_{2^s}^4`) and Track 36 (`k = 3`, `𝔽_{2^s}^6`) — rooted in Weil descent / first fall degree (Hodges, Petit, & Schlather 2014, *Finite Fields Appl.* 30) — `galois_kform_obstruction_family_all_s_k` ([L3928](Track39.lean#L3928)) constructs the universal primitive Lagrangian `k`-form `Τ = X_0 ∧ X_2 ∧ ⋯ ∧ X_{2k-2}` over `GaloisField 2 s` matching `2ks + 2` pointwise at `2ks` for EVERY `(s, k)`.
- **Alternating 3-forms & Cartan geometry (`Λ³(𝔽₂^9)`):** The `N = 9` impossibility wall in `cubic_wedge_cubic_wall_4_to_9` ([L5177](Track39.lean#L5177)) exploits the Poincaré pairing `Λ³ × Λ³ → Λ⁹` (alternating on an `84`-dimensional space, forcing even rank and hence even kernel dimension `≥ 2`), while `ag23_cartan_isotropic_4dim_f2_9` ([L5232](Track39.lean#L5232)) realizes the classical 4-dimensional isotropic 3-form subspace from the 4 parallel classes of `AG(2, 3)`.

---

## 3. Complete Verbatim `#print axioms` Verification Output (All 155/155 Public Declarations)

Independently verified against [`RhoFloor/Frontier/Track39.lean`](Track39.lean) via `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 4 env LEAN_NUM_THREADS=1 lake env lean` (exit code `0`). Every single one of the **155/155** public declarations depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`:

```text
'RhoFloor.Frontier.Track39.zmod2_perm_sign_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.alternatingMap_perm_zmod2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg.zero_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg.one_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg.add_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg.neg_coeff' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg.sub_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg.smul_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg.mul_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg.mul_comm'' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg.mul_assoc'' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg.one_mul'' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg.add_mul'' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg.smul_mul_assoc'' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg.mul_smul_comm'' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg.add_self_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg.coeff_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg.mul_self_of_coeff_empty_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg.basisElem' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg.basisElem_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg.basisElem_mul_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg.basisElem_mul_basisElem' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg.basisElem_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg.basisElem_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg.IsHomog' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg.isHomog_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg.isHomog_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg.isHomog_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg.isHomog_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg.isHomog_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg.isHomog_basisElem' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg.isHomog_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg.isHomog_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg.mul_self_of_isHomog_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg.mul_prod_eq_zero_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg.homogSubmodule' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ExtAlg.finrank_homogSubmodule' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.AltFormOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.alt2ToAltForm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.altFormToAlt2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.card_compl_of_card_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.wedgeAlt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.wedgeAlt_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.wedgeAlt_compLinearMap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.altFormOn_sum_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.wedgeAlt_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.wedgeAlt_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.wedgeAlt_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.wedgeAlt_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.wedgeAlt_sum_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.wedgeAlt_sum_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.toExtAlg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.toExtAlg_isHomog' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.toExtAlg_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.toExtAlg_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.toExtAlg_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.elemAlt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.elemAlt_apply_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ofExtAlg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.toExtAlg_ofExtAlg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.altFormOn_ext_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ofExtAlg_toExtAlg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ofExtAlg_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ofExtAlg_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.toExtAlg_wedgeAlt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.altFormEquivExtHomog' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.finrank_altFormOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.toExtAlg_alt2FormOn_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.exists_many_regular_vectors' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.linearMap_eq_zero_of_card_vanish_gt_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track39.padH0' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.pullBilinH0' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.exists_adapted_equiv_of_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.QSet' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track39.qfoldWedge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.trivQFoldSubmodule' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.mem_trivQFold_type1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.mem_trivQFold_type2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.qfoldWedge_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.qfoldWedge_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.trivQFold_isHomog_and_syzygy' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.embF' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track39.embH' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track39.embF_val' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track39.embH_val' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track39.liftH' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.coeffA' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.coeffB' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.coeffA_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.coeffB_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.coeffA_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.coeffB_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.coeffA_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.coeffB_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.coeffA_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.coeffB_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.liftH_isHomog' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.liftH_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.extAlg_eq_zero_of_coeffA_coeffB' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.coeffA_isHomog' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.coeffB_isHomog' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.coeffB_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.coeffA_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.coeffA_adapted_omega' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.coeffB_prod_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.coeffA_prod_adapted' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.coeffB_mul_leading' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.coeffA_mul_prod_leading' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.pullAlt2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.alt2ToAltForm_pullAlt2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.mapExt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.pushMin' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.alt2FormH0' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.exterior_qfold_koszul_rigidity_ext_fin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track39.toExtAlg_domDomCongr' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.finiteDimensional_altFormOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.exterior_kform_koszul_rigidity_all_s_k' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track39.wedgeLeftAlt2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.wedgeAlt_comm_domDomCongr' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.finrank_ker_wedgeLeftAlt2_add_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.finrank_ker_wedgeLeftAlt2_eq_alt_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track39.galois_kform_obstruction_family_all_s_k' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track39.exterior_kform_koszul_exact_dichotomy_all_s_k' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track39.linToAlt1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.f2DerivIter_eq_f2Deriv_succAbove' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.f2DerivIter_comp_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.f2DerivIter_eq_zero_of_isDegLe_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.f2DerivIter_base_indep' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.topFormOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.topFormOn_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.topFormOn_two_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.topFormOn_one_eq_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.f2DerivIter_mul_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.f2DerivIter_mul_eq_wedgeAlt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.exists_isDegLe_with_topFormOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.linear_quad_sum_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.downward_koszul_collapse_to_deg3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.IsGoodDeg3Gate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.nonDeg3GateCount' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.IsDeg3OrUnstructured2DProgram' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.unstructured_const_deg_D_collapse_to_deg3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track39.track39_const_deg_D_unstructured_mm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track39.track39_const_deg_D_unstructured_matsq_quarter_nsq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track39.f2DerivIter_six_cubic_mul_cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.wedgeLeftAlt3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.contractAlt3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.wedgeAlt_self_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.cubic_wedge_cubic_wall_4_to_9' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.ag23_cartan_isotropic_4dim_f2_9' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.contractAlt3_wedge33_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.cubic_wedge_cubic_koszul_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track39.cubic_mul_cubic_deg5_koszul_rigidity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track39.galois_det3_contraction_rank_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track39.galois_det3_koszul_rigidity_all_m_ge_11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

---

## 4. Complete Verbatim Python Verification Output (`verify_track39.py`)

Executed via `taskset -c 4 python3 -W error -B rhofloor/sketches/frontier_tracks/track39_universal_exterior_koszul_all_k_s/verify_track39.py` (exit code `0`, zero warnings):

```text
[Check A.1] s = 1 universal all-k exterior Koszul exactness & alternating dim formula
  k=1: rank=2 -> ker=2 > triv=0 (gap=2); rank=4 -> ker=triv=alt_sum=0
  k=2: rank=4 -> ker=5 > triv=1 (gap=4); rank=6 -> ker=triv=alt_sum=1
  k=3: rank=6 -> ker=14 > triv=6 (gap=8); rank=8 -> ker=triv=alt_sum=8
  k=4: rank=8 -> ker=43 > triv=27 (gap=16); rank=10 -> ker=triv=alt_sum=44
  k=5: rank=10 -> ker=142 > triv=110 (gap=32); rank=12 -> ker=triv=alt_sum=208
[Check A.2] s = 2 universal all-k threshold (4k + 2 vs 4k) for k = 1, 2, 3
  k=1: rank=4 -> ker=4 > triv=0 (gap=4); rank=6 -> ker=triv=0
  k=2: rank=8 -> ker=11 > triv=3 (gap=8); rank=10 -> ker=triv=3
  k=3: rank=12 -> ker=52 > triv=36 (gap=16); rank=14 -> ker=triv=42
[Check A.3] Pointwise-sharp Galois obstruction family (F_{2^s})^{2k} for all (s, k)
  (s=1, k=1): n=2, all 1 combos rank=2, syzygy=0, Lagrangian witness=1 (non-Koszul)
  (s=1, k=2): n=4, all 1 combos rank=4, syzygy=0, Lagrangian witness=1 (non-Koszul)
  (s=1, k=3): n=6, all 1 combos rank=6, syzygy=0, Lagrangian witness=1 (non-Koszul)
  (s=1, k=4): n=8, all 1 combos rank=8, syzygy=0, Lagrangian witness=1 (non-Koszul)
  (s=2, k=1): n=4, all 3 combos rank=4, syzygy=0, Lagrangian witness=1 (non-Koszul)
  (s=2, k=2): n=8, all 3 combos rank=8, syzygy=0, Lagrangian witness=1 (non-Koszul)
  (s=2, k=3): n=12, all 3 combos rank=12, syzygy=0, Lagrangian witness=1 (non-Koszul)
  (s=3, k=1): n=6, all 7 combos rank=6, syzygy=0, Lagrangian witness=1 (non-Koszul)
  (s=3, k=2): n=12, all 7 combos rank=12, syzygy=0, Lagrangian witness=1 (non-Koszul)
[Check A.4] Master q-fold symplectic Koszul rigidity Star(q, m) at q=2, m=1 (threshold 4s + 2)
  Star(s=2, q=2, m=1) at exact threshold min_rank=10 (= 2(q+m-1)s + 2): all 3 combos rank=10, ker_dim=0 (100% rigid!)
  Star(s=3, q=2, m=1) at exact threshold min_rank=14 (= 2(q+m-1)s + 2): all 7 combos rank=14, ker_dim=0 (100% rigid!)
[Check B.1] Exact all-degree (p, q) Boolean derivative product law
  (p=1, q=2, n=5): 30 random tests matched f2DerivIter(f*g) == top_p(f) ^ top_q(g)
  (p=2, q=2, n=6): 30 random tests matched f2DerivIter(f*g) == top_p(f) ^ top_q(g)
  (p=2, q=3, n=6): 30 random tests matched f2DerivIter(f*g) == top_p(f) ^ top_q(g)
  (p=2, q=4, n=7): 30 random tests matched f2DerivIter(f*g) == top_p(f) ^ top_q(g)
  (p=3, q=3, n=7): 30 random tests matched f2DerivIter(f*g) == top_p(f) ^ top_q(g)
[Check B.2] Non-vacuous degree-6 (2, 4) zero-cut downward Koszul collapse (6 -> 5 -> 4 -> 3)
  s=1, n=10: deg(P)=4 -> P1(deg 3) -> P2(deg 1), exact match on all 1024 inputs; budget(D=6, t=2)=22
[Check C.1] Universal 4 <= N <= 9 wall, N=3 boundary, and AG(2,3) 4-dim Cartan space
  4 <= N <= 8 combinatorial gap >= 2; 15 random N=9 forms all have even ker_dim >= 2; AG(2,3) 4-dim subspace verified isotropic (16/16 pairs zero)
[Check C.2] Minimal N=10 rigid 3-form (ker_dim=1) and Galois coord_0(det) family on F_2^{3m}
  m=1 (N=3): uniform contraction rank=2 exhaustively verified on all 7 nonzero vectors; ker_dim=1
  m=2 (N=6): uniform contraction rank=4 exhaustively verified on all 63 nonzero vectors; ker_dim=19
  m=3 (N=9): uniform contraction rank=6 exhaustively verified on all 511 nonzero vectors; ker_dim=28
  m=4 (N=12): uniform contraction rank=8 exhaustively verified on all 4095 nonzero vectors; ker_dim=1
  N=10 explicit 9-term witness: ker_dim=1 (sharp N=9 -> 10 rigidity transition!)

ALL TRACK 39 VERIFICATION CHECKS PASSED!
```
