# Track 42 Lean 4 Formalization Status (Multi-Form Cubic × Cubic Koszul Rigidity `Λ³ ∧ Λ³ → Λ⁶`, Sharp `N = 9 → 10` Transition, Universal `6s` Galois Obstruction, Zero-Cut `(3, 3) → 3` & Hybrid `(2, 2) + (3, 3)` `MM_n` / `f2MatSq` Collapse, and Rim Wall 42A)

**Formalization modules (`4` modular files, `6,804` total lines, `112` total declarations: `63` public — `26` public `theorem`s, `30` public `lemma`s, `7` public `def`s — plus `49` private helpers):**
- [`RhoFloor/Frontier/Track42SingleForm.lean`](Track42SingleForm.lean) — `1,181` lines (`19` public: `5` theorems, `14` lemmas; `19` private)
- [`RhoFloor/Frontier/Track42MultiForm.lean`](Track42MultiForm.lean) — `3,498` lines (`22` public: `7` theorems, `12` lemmas, `3` defs; `24` private)
- [`RhoFloor/Frontier/Track42Deg6MM.lean`](Track42Deg6MM.lean) — `2,009` lines (`21` public: `13` theorems, `4` lemmas, `4` defs; `6` private)
- [`RhoFloor/Frontier/Track42.lean`](Track42.lean) — `116` lines (`1` public: `1` master capstone theorem; `0` private)

**Verification commands & results:**
```bash
cd rhofloor && \
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 \
  taskset -c 4 env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true RhoFloor/Frontier/Track42SingleForm.lean
# Exit code: 0 (ZERO errors, ZERO warnings under -DwarningAsError=true)

cd rhofloor && \
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 \
  taskset -c 4 env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true RhoFloor/Frontier/Track42MultiForm.lean
# Exit code: 0 (ZERO errors, ZERO warnings under -DwarningAsError=true)

cd rhofloor && \
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 \
  taskset -c 4 env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true RhoFloor/Frontier/Track42Deg6MM.lean
# Exit code: 0 (ZERO errors, ZERO warnings under -DwarningAsError=true)

cd rhofloor && \
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 \
  taskset -c 4 env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true RhoFloor/Frontier/Track42.lean && \
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 \
  taskset -c 4 env LEAN_NUM_THREADS=1 lake build RhoFloor.Frontier.Track42
# Exit code: 0 (Build completed successfully (6387 jobs))
```

**Integrity audit:**
- **Imports (zero heavy shards):** Pure Mathlib4 + lightweight frontier modules (`RhoFloor.Frontier.Track23`, `Track30`, `Track35`, `Track36`, `Track39`, and internal `Track42*` modules). ZERO Era-1/2 shard imports.
- **File size discipline:** Every file strictly `< 4,500` lines (`1,181`, `3,498`, `2,009`, `116`).
- **Forbidden-token audit (raw case-insensitive scan across ALL lines — code + comments + docstrings):** `0` occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `maxHeartbeats`, `maxRecDepth`, or `linter.` across all four `.lean` files. `0` literal URI schemes across all Track 42 files.
- **Compiler hygiene:** Strict `set_option autoImplicit false` and `set_option relaxedAutoImplicit false` in all four files; strictly `0` warnings under `-DwarningAsError=true`; default `200000` heartbeats throughout.
- **Axiom audit:** All **63/63** public declarations (`26` public `theorem`s, `30` public `lemma`s, `7` public `def`s) were independently verified via `#print axioms` on Core 4 (`systemd-run ... lake env lean`); every single declaration depends strictly on a subset of `[propext, Classical.choice, Quot.sound]` (`0` violations; full verbatim transcript in Section 3 below).
- **Companion Python verification:** [`sketches/frontier_tracks/track42_multiform_cubic_koszul_deg6_mm/verify_track42.py`](../../sketches/frontier_tracks/track42_multiform_cubic_koszul_deg6_mm/verify_track42.py) passed under `taskset -c 4 python3 -W error -B` with exit code `0` and zero warnings (including all 6 `𝔽₁₆` `det₃` pairs, exhaustive `s = 1` obstruction checks, sampled `s = 2, 3` obstruction checks, small-space `𝔽₂^{12}` ANF/Mobius illustration, and a genuine theorem-threshold `s = 2` cascade on `(𝔽_{2^{28}})³ = 𝔽₂^{84}` at rank `56`; full verbatim transcript in Section 4 below).

---

## 1. Master Inventory of All 63 Public Declarations (Exact Verified Line Anchors)

### Module 1 — `Track42SingleForm.lean` (Front A: Sufficient `s = 1` Rank `14` & Exact `N = 9 → 10` Transition)

| Tag | Kind | Declaration Name | Location | Role / Statement Summary |
|---|---|---|---|---|
| `[INFRA]` | `lemma` | `mod2_add_self` | [Track42SingleForm.lean:L48](Track42SingleForm.lean#L48) | Characteristic-2 self-cancellation `x + x = 0` in any `ZMod 2`-module. |
| `[INFRA]` | `lemma` | `orderEmbOfFin_eq_of_strictMono'` | [Track42SingleForm.lean:L53](Track42SingleForm.lean#L53) | Uniqueness of strictly monotone `Fin k → Fin n` image into a `k`-element `Finset`. |
| `[INFRA]` | `lemma` | `orderEmbOfFin_congr'` | [Track42SingleForm.lean:L59](Track42SingleForm.lean#L59) | Proof-irrelevance congruence for `Finset.orderEmbOfFin`. |
| `[ENGINE]` | `lemma` | `wedgeAlt_alt2_alt3_cons_of_ker` | [Track42SingleForm.lean:L66](Track42SingleForm.lean#L66) | Contraction identity `(ω ∧ τ)(v, x₀, x₁, x₂, x₃) = (ω ∧ ι_v τ)(x₀, x₁, x₂, x₃)` when `ι_v ω = 0`. |
| `[INFRA]` | `lemma` | `wedgeAlt_alt2_comm` | [Track42SingleForm.lean:L189](Track42SingleForm.lean#L189) | Commutativity `ω₁ ∧ ω₂ = ω₂ ∧ ω₁` for `Alt2FormOn E` over `𝔽₂`. |
| `[ENGINE]` | `lemma` | `contractAlt3_double_wedge33_eq_zero` | [Track42SingleForm.lean:L236](Track42SingleForm.lean#L236) | Double-contraction identity on `H = ker(ι_w ι_v τ) ∩ ker(ι_w ι_v u)`: `(ι_v τ)|_H ∧ (ι_w u)|_H + (ι_w τ)|_H ∧ (ι_v u)|_H = 0`. |
| `[INFRA]` | `lemma` | `contractAlt3_add_vec`, `contractAlt3_smul_vec`, `contractAlt3_zero_vec`, `contractAlt3_sum_form`, `contractAlt3_smul_form` | [L270](Track42SingleForm.lean#L270), [L281](Track42SingleForm.lean#L281), [L291](Track42SingleForm.lean#L291), [L298](Track42SingleForm.lean#L298), [L306](Track42SingleForm.lean#L306) | Bilinearity of `contractAlt3` in both the vector and the 3-form arguments. |
| `[INFRA]` | `lemma` | `finrank_range_add_le`, `finrank_range_le_two_mul_codim_of_restrict_zero`, `codim_iInf_ker_le` | [L312](Track42SingleForm.lean#L312), [L324](Track42SingleForm.lean#L324), [L334](Track42SingleForm.lean#L334) | Subadditivity of range rank, rank bound from vanishing on a subspace, and `codim(⋂_{i : Fin k} ker ℓ_i) ≤ k`. |
| `[FLAGSHIP]` | `theorem` | `cubic_wedge_cubic_koszul_rigidity_14` | [Track42SingleForm.lean:L358](Track42SingleForm.lean#L358) | **Sharpened Single-Form `Λ³ ∧ Λ³ → Λ⁶` Rigidity (`22 → 14`):** `τ ≠ 0 ∧ (∀ v ≠ 0, 14 ≤ rank(ι_v τ)) ⇒ (τ ∧ u = 0 → u = 0 ∨ u = τ) ∧ dim ker = 1`. |
| `[COROLLARY]` | `theorem` | `cubic_mul_cubic_deg5_koszul_rigidity_14` | [Track42SingleForm.lean:L706](Track42SingleForm.lean#L706) | Boolean degree-6 corollary at sufficient threshold `14`: `IsDegLe 5 (c₁ * c₂) → IsDegLe 2 c₂ ∨ IsDegLe 2 (c₁ + c₂)`. |
| `[WITNESS]` | `theorem` | `galois_det3_koszul_rigidity_all_m_ge_7` | [Track42SingleForm.lean:L725](Track42SingleForm.lean#L725) | Infinite non-vacuous `s = 1` Galois `det₃` family for EVERY `m ≥ 7` (`N = 3m ≥ 21`, rank `2m ≥ 14`, `dim ker = 1`). |
| `[WITNESS]` | `theorem` | `exists_rigid_alt3_f2_10` | [Track42SingleForm.lean:L1035](Track42SingleForm.lean#L1035) | Kernel-certified explicit 9-term rigid 3-form `τ₁₀ ∈ Λ³(𝔽₂^{10})` via 119-step unit upper-triangular elimination (`dim ker = 1`). |
| `[HEADLINE]` | `theorem` | `cubic_wedge_cubic_exact_min_dim_10` | [Track42SingleForm.lean:L1171](Track42SingleForm.lean#L1171) | **Sharp `N = 9 → 10` Minimal Rigid Dimension Theorem:** `4 ≤ N ≤ 9 ⇒ dim ker ≥ 2` AND `∃ τ ∈ Λ³(𝔽₂^{10}), dim ker = 1`. |

---

### Module 2 — `Track42MultiForm.lean` (Front B: Universal All-`s` Multi-Form `Λ³ ∧ Λ³ → Λ⁶` & Galois `6s` Obstruction)

| Tag | Kind | Declaration Name | Location | Role / Statement Summary |
|---|---|---|---|---|
| `[INFRA]` | `lemma` | `wedgeAlt_comm_eq`, `wedgeAlt_assoc_eq`, `wedgeAlt_self_eq_zero` | [L48](Track42MultiForm.lean#L48), [L73](Track42MultiForm.lean#L73), [L104](Track42MultiForm.lean#L104) | General `(p, q)` commutativity, associativity, and self-vanishing (`m ≥ 1`) for coordinate-free `wedgeAlt` over `𝔽₂`. |
| `[INFRA]` | `def`/`lemma` | `finSuccAbove1`, `wedgeAlt_linToAlt1_apply` | [L120](Track42MultiForm.lean#L120), [L145](Track42MultiForm.lean#L145) | Explicit expansion `(linToAlt1 p ∧ α)(x) = ∑_r p(x_r) · α(x ∘ finSuccAbove1 r)`. |
| `[ENGINE]` | `lemma` | `restrict_ker_zero_of_wedge1_zero`, `restrict_iInf_ker_zero_of_sum_wedge1_zero` | [L183](Track42MultiForm.lean#L183), [L218](Track42MultiForm.lean#L218) | Extraction lemmas: `∑ q_b ∧ α_b = 0` with linearly independent `q_b` forces `α_b|_{⋂ ker q_c} = 0`. |
| `[ENGINE]` | `lemma` | `exists_wedge1_of_restrict_ker_zero`, `exists_sum_wedge1_of_restrict_iInf_ker_zero` | [L307](Track42MultiForm.lean#L307), [L477](Track42MultiForm.lean#L477) | Exact hyperplane lifting: `α|_{⋂ ker q_b} = 0 ⇒ α = ∑ q_b ∧ β_b`. |
| `[INFRA]` | `lemma` | `wedgeAlt_alt1_alt3_cons_of_ker`, `alt2_bilin_symm` | [L547](Track42MultiForm.lean#L547), [L616](Track42MultiForm.lean#L616) | Contraction of `Λ¹ ∧ Λ³` on `ker ℓ` and symmetry of alternating `𝔽₂`-bilinear forms. |
| `[ENGINE]` | `theorem` | `multiform_lin_wedge_cubic_rigidity` | [Track42MultiForm.lean:L571](Track42MultiForm.lean#L571) | **Zero-Cut `Λ¹ ∧ Λ³ → Λ⁴` Rigidity (`2s + 2`):** uniform contraction rank `≥ 2s + 2` forces `∑ ℓ_i ∧ τ_i = 0 ⇒ ∀ i, ℓ_i = 0`. |
| `[ENGINE]` | `theorem` | `multiform_quad_wedge_cubic_rigidity` | [Track42MultiForm.lean:L627](Track42MultiForm.lean#L627) | **Zero-Cut `Λ² ∧ Λ³ → Λ⁵` Rigidity (`6s + 2`):** uniform contraction rank `≥ 6s + 2` forces `∑ ω_i ∧ τ_i = 0 ⇒ ∀ i, (ω_i).bilin = 0` (ZERO rank cap on `ω_i`!). |
| `[ENGINE]` | `lemma` | `hyperplane_collapse_step2_on_ker` | [Track42MultiForm.lean:L1183](Track42MultiForm.lean#L1183) | Abstract-space degree-4 `(2, 2) + (1, 3)` syzygy contraction bound: yields `K ≤ V` (`codim ≤ k`) and `0 ≠ w ∈ K` with `rank((ι_w σ'_0)|_K) ≤ 2s` (reused in both Front B peeling and Front C hybrid decoupling). |
| `[DEF]` | `def` | `multiWedgeAlt3` | [Track42MultiForm.lean:L2117](Track42MultiForm.lean#L2117) | Multi-form wedge linear map `(Fin s → AltFormOn E 3) →ₗ[𝔽₂] AltFormOn E 6`, `u ↦ ∑_i τ_i ∧ u_i`. |
| `[FLAGSHIP]` | `theorem` | `multiform_cubic_wedge_cubic_koszul_rigidity` | [Track42MultiForm.lean:L2634](Track42MultiForm.lean#L2634) | **Universal All-`s` Multi-Form `Λ³ ∧ Λ³ → Λ⁶` Rigidity (`9 s² + 9 s + 2`):** for `τ ≠ 0` satisfying uniform contraction rank `≥ 9 s² + 9 s + 2`, every syzygy `∑ τ_i ∧ u_i = 0` is Koszul-trivial (`u_i = ∑ C_{ij} τ_j`, `C_{ij} = C_{ji}`), with exact `finrank (ker (multiWedgeAlt3 τ)) = s (s + 1) / 2`. |
| `[WITNESS]` | `def`/`lemma` | `galoisDet3AltForm`, `det3_contraction_rank_exact_of_functional` | [L2796](Track42MultiForm.lean#L2796), [L2815](Track42MultiForm.lean#L2815) | For ANY `m ≥ 1` and ANY nonzero `𝔽₂`-functional `lam : GaloisField 2 m →ₗ 𝔽₂`, `lam ∘ det₃` has exact uniform contraction rank `2m`. |
| `[WITNESS]` | `theorem` | `galois_det3_multiform_contraction_rank_exact`, `galois_det3_multiform_koszul_rigidity` | [L2890](Track42MultiForm.lean#L2890), [L2942](Track42MultiForm.lean#L2942) | Infinite non-vacuous multi-form `s`-tuple family on `(GaloisField 2 m)³ ≅ 𝔽₂^{3m}` for EVERY `s ≥ 1` (`9 s² + 9 s + 2 ≤ 2 m`), exact rank `2m`, exact `dim ker = s(s + 1)/2`. |
| `[SHARPNESS]` | `theorem` | `galois_cubic_obstruction_family_all_s` | [Track42MultiForm.lean:L3005](Track42MultiForm.lean#L3005) | **Universal All-`s` Galois `6s` Obstruction Family on `(𝔽_{2^{3s}})³ ≅ 𝔽₂^{9s}`:** exact uniform contraction rank `6s` for all `c ≠ 0, v ≠ 0`, exact syzygy `∑ τ_i ∧ u_i = 0`, strictly non-Koszul (`¬ ∃ C, ∀ i, u_i = ∑ C_{ij} τ_j`). |
| `[HEADLINE]` | `theorem` | `multiform_cubic_koszul_bounds_all_s` | [Track42MultiForm.lean:L3473](Track42MultiForm.lean#L3473) | Unified Front B upper/lower threshold summary (sufficient `14` at `s = 1`, `9 s² + 9 s + 2` for all `s ≥ 1`, matched below by `6 s` for all `s ≥ 1`). |

---

### Module 3 — `Track42Deg6MM.lean` (Front C: Zero-Cut `(3, 3) → 3`, Hybrid `(2, 2) + (3, 3)`, `MM_n` / `f2MatSq`, & Rim Wall 42A)

| Tag | Kind | Declaration Name | Location | Role / Statement Summary |
|---|---|---|---|---|
| `[DEF]` | `def`/`lemma` | `cubicKoszulRankBound`, `cubicKoszulRankBound_mono`, `six_mul_add_two_le_cubicKoszulRankBound`, `two_mul_add_two_le_cubicKoszulRankBound`, `hybridCubicRankBound`, `hybridCubicRankBound_zero_left` | [L68](Track42Deg6MM.lean#L68), [L71](Track42Deg6MM.lean#L71), [L83](Track42Deg6MM.lean#L83), [L91](Track42Deg6MM.lean#L91), [L99](Track42Deg6MM.lean#L99), [L102](Track42Deg6MM.lean#L102) | Unified sufficient threshold `cubicKoszulRankBound s` (`14` if `s ≤ 1`, `9 s² + 9 s + 2` if `s ≥ 2`), hybrid threshold `hybridCubicRankBound t₂ t₆`, monotonicity, and `t₂ = 0` reduction. |
| `[ENGINE]` | `theorem` | `multiform_cubic_mul_cubic_deg5_collapse` | [Track42Deg6MM.lean:L114](Track42Deg6MM.lean#L114) | **Stage 1 (`6 → (2, 3)`):** `∑ c_i d_i ∈ IsDegLe 5 ⇒ ∑ c_i d_i = ∑ C_{ii} c_i + ∑ q_i c_i` (`q_i ∈ IsDegLe 2`, support preserved). |
| `[ENGINE]` | `theorem` | `multiform_quad_mul_cubic_deg4_collapse` | [Track42Deg6MM.lean:L268](Track42Deg6MM.lean#L268) | **Stage 2 (`(2, 3) → (1, 3)` at `6s + 2`):** `∑ q_i c_i ∈ IsDegLe 4 ⇒ ∀ i, IsDegLe 1 (q_i)`. |
| `[ENGINE]` | `theorem` | `multiform_lin_mul_cubic_deg3_collapse` | [Track42Deg6MM.lean:L296](Track42Deg6MM.lean#L296) | **Stage 3 (`(1, 3) → 3` at `2s + 2`):** `∑ ℓ_i c_i ∈ IsDegLe 3 ⇒ ∀ i, ℓ_i` is constant. |
| `[FLAGSHIP]` | `theorem` | `multiform_cubic_mul_cubic_deg3_zero_cut_collapse` | [Track42Deg6MM.lean:L329](Track42Deg6MM.lean#L329) | **Zero-Cut 3-Stage Boolean Cascade (`(3, 3) → 3`):** `∑ c_i d_i ∈ IsDegLe 3 ⇒ ∃ coeff, ∑ c_i d_i = ∑ coeff_i c_i` globally on `E` (0 cuts, 0 linear multipliers, `d_i = 0 → coeff_i = 0`). |
| `[ENGINE]` | `theorem` | `hybrid_lin_cubic_plus_quad_quad_decoupling` | [Track42Deg6MM.lean:L371](Track42Deg6MM.lean#L371) | **Hybrid `(1, 3) + (2, 2)` Degree-4 Decoupling:** `∑ ω_i ∧ η_i + ∑ L_a ∧ τ_a = 0 ⇒ ∀ a, L_a = 0` under `rank(ω) ≥ 4 s₂ + 2 s₆ + 2` and `contractRank(τ) ≥ 2 s₂ + 2 s₆ + 2`. |
| `[ENGINE]` | `theorem` | `hybrid_deg6_cubic_and_deg4_quad_collapse` | [Track42Deg6MM.lean:L465](Track42Deg6MM.lean#L465) | Simultaneous Boolean collapse of `∑ q_i p_i + ∑ c_a d_a ∈ IsDegLe 3` into `∑ coeff_a c_a` + `∑ (L_i + e_i) q_i`. |
| `[DEF]` | `def` | `IsDeg3OrHighRankCubicCubicProgram` | [Track42Deg6MM.lean:L579](Track42Deg6MM.lean#L579) | Existential earlier-wire `IsDegLe 3` factorizations for all non-good gates whose chosen left cubic operands satisfy uniform contraction rank `≥ cubicKoszulRankBound |G|` across every nonzero linear combination. |
| `[FLAGSHIP]` | `theorem` | `deg6_cubic_cubic_zero_cut_collapse_to_deg3` | [Track42Deg6MM.lean:L598](Track42Deg6MM.lean#L598) | **Zero-Cut `(3, 3)` Program Collapse:** rebuilds pure `IsDegLe 3` program `P'` on ALL of `𝔽₂^N` (`0` cuts, `degQuotDim P' 2 ≤ degQuotDim P 2`), re-expressing every globally `IsDegLe 3` affine wire combination (zeroing non-good gates). |
| `[HEADLINE]` | `theorem` | `track42_deg6_cubic_cubic_mm` | [Track42Deg6MM.lean:L880](Track42Deg6MM.lean#L880) | **Zero-Cut `(3, 3)` `MM_n` Headline:** `f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize`. |
| `[HEADLINE]` | `theorem` | `track42_deg6_cubic_cubic_matsq_quarter_nsq` | [Track42Deg6MM.lean:L916](Track42Deg6MM.lean#L916) | **Zero-Cut `(3, 3)` `f2MatSq n` Headline at Sharp `5/4 n²`:** `f2MMTensorRank (n / 2 - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize`. |
| `[DEF]` | `def` | `IsDeg3OrHybridDeg4AndHighRankDeg6Program` | [Track42Deg6MM.lean:L955](Track42Deg6MM.lean#L955) | Hybrid circuit class: non-good gates partitioned into `G₂` (`|G₂| ≤ t₂`, existential earlier-wire `(2, 2)` factorizations, zero rank cap) and `G₆` (`|G₆| ≤ t₆`, existential earlier-wire `(3, 3)` factorizations with left cubics of uniform contraction rank `≥ hybridCubicRankBound t₂ t₆` across every nonzero linear combination). |
| `[FLAGSHIP]` | `theorem` | `hybrid_deg6_cubic_and_deg4_collapse_to_deg3` | [Track42Deg6MM.lean:L1654](Track42Deg6MM.lean#L1654) | **Hybrid `(2, 2) + (3, 3)` Program Collapse:** collapses to pure `IsDegLe 3` on `W₂` of codimension `≤ 3 t₂² + 2 t₂ t₆ + 2 t₂` (`degQuotDimOn P' 2 W₂ ≤ degQuotDim P 2`, re-expressing every globally `IsDegLe 3` affine wire combination on `W₂`). |
| `[HEADLINE]` | `theorem` | `track42_hybrid_deg6_deg4_mm` | [Track42Deg6MM.lean:L1776](Track42Deg6MM.lean#L1776) | **Hybrid `(2, 2) + (3, 3)` `MM_n` Headline:** `f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + (3 * t₂ ^ 2 + 2 * t₂ * t₆ + 2 * t₂))) ≤ 3150 * C.mcSize`. |
| `[HEADLINE]` | `theorem` | `track42_hybrid_deg6_deg4_matsq_quarter_nsq` | [Track42Deg6MM.lean:L1811](Track42Deg6MM.lean#L1811) | **Hybrid `(2, 2) + (3, 3)` `f2MatSq n` Headline at `5/4 n²`:** `f2MMTensorRank (n / 2 - Nat.sqrt (degQuotDim C.program 2 + (3 * t₂ ^ 2 + 2 * t₂ * t₆ + 2 * t₂))) ≤ 3150 * C.mcSize`. |
| `[WALL]` | `theorem` | `low_contraction_rank_cubic_unbounded_kill_codim` | [Track42Deg6MM.lean:L1857](Track42Deg6MM.lean#L1857) | **Rim Wall 42A:** for every `m ≥ 1`, explicit `τ ∈ Λ³(𝔽₂^{3 + 3m})` with `rank(ι_{v₀} τ) = 2` yet `∀ W, codim W < m → τ|_W ≠ 0` (disproving any universal `O(1)`-codimension annihilation guarantee for cubics with a rank-2 contraction). |

---

### Module 4 — `Track42.lean` (Umbrella & Master Capstone)

| Tag | Kind | Declaration Name | Location | Role / Statement Summary |
|---|---|---|---|---|
| `[CAPSTONE]` | `theorem` | `track42_master_capstone` | [Track42.lean:L53](Track42.lean#L53) | Zero-hypothesis umbrella capstone packaging Fronts A, B, and C (single-form `m ≥ 7` rigidity at rank `14`, exact `N = 9 → 10` transition, all-`s` `9s² + 9s + 2` rigidity & `6s` Galois obstruction, zero-cut `(3, 3)` & hybrid `(2, 2) + (3, 3)` `MM_n` / `f2MatSq` headlines, and Rim Wall 42A). |

---

## 2. Honest Scope Matrix & Non-Claims

| Front | Exact Proved Scope | Explicit Boundaries & Open Gaps |
|---|---|---|
| **Front A (`s = 1`)** | Universal `Λ³ ∧ Λ³ → Λ⁶` Koszul rigidity for `τ ≠ 0` with `∀ v ≠ 0, rank(ι_v τ) ≥ 14` (capturing Galois `det₃` for all `m ≥ 7`, `N ≥ 21`), plus exact minimal rigid dimension `N = 9 → 10` certified by explicit 9-term `τ₁₀` (119-step kernel elimination). | The remaining `s = 1` contraction-rank gap `(6, 14]` is open: `m = 3` (`rank = 6`) fails (`dim ker = 28`), `m = 4` (`rank = 8`) is empirically rigid (`dim ker = 1`), and `14` is our proved sufficient bound (not proved sharp). |
| **Front B (All `s ≥ 1`)** | Zero-cut `Λ¹ ∧ Λ³ → Λ⁴` (`2s + 2`) & `Λ² ∧ Λ³ → Λ⁵` (`6s + 2`); universal all-`s` `Λ³ ∧ Λ³ → Λ⁶` rigidity (`dim ker = s(s + 1)/2`) for `τ ≠ 0` at sufficient bound `9 s² + 9 s + 2` with infinite Galois `det₃` witnesses; matching all-`s` Galois `6s` obstruction on `(𝔽_{2^{3s}})³ ≅ 𝔽₂^{9s}`. | The `τ ≠ 0` hypothesis excludes the 0-dimensional space (where the rank bound holds vacuously while `ker = 0`). The true multi-form threshold `R*(s)` lies in `(6 s, 9 s² + 9 s + 2]`; closing the quadratic-vs-linear gap between `6s` and `9s² + 9s + 2` for `s ≥ 2` remains open. |
| **Front C (`MM_n` / `f2MatSq`)** | Zero-cut 3-stage Boolean cascade `(3, 3) → (2, 3) → (1, 3) → 3`; pure `(3, 3)` `MM_n` / `f2MatSq` collapse with `0` extra cuts (`degQuotDim P' 2 ≤ degQuotDim P 2`); simultaneous hybrid `(2, 2) + (3, 3)` collapse (`codim ≤ 3 t₂² + 2 t₂ t₆ + 2 t₂`, `degQuotDimOn P' 2 W₂ ≤ degQuotDim P 2`, zero rank cap on `(2, 2)` gates); Rim Wall 42A (`low_contraction_rank_cubic_unbounded_kill_codim`). | Both pure and hybrid circuit predicates require existential earlier-wire factorizations and uniform contraction rank across every nonzero linear combination of the chosen left cubic operands; rebuilt programs preserve globally `IsDegLe 3` affine wire combinations via re-expression (zeroing individual non-good gates). Rim Wall 42A disproves any universal `O(1)`-codimension annihilation guarantee for cubics with a rank-2 contraction (while decomposable cubics like `e₀ ∧ e₁ ∧ e₂` do vanish on a hyperplane); completely unstructured `(3, 3)` circuit peeling remains open. |

---

## 3. Complete Verbatim `#print axioms` Verification Output (All 63/63 Public Declarations)

Verified via `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 4 env LEAN_NUM_THREADS=1 lake env lean` (exit code `0`). Every single one of the **63/63** public declarations depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`:

```text
'RhoFloor.Frontier.Track42.mod2_add_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track42.orderEmbOfFin_eq_of_strictMono'' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track42.orderEmbOfFin_congr'' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track42.wedgeAlt_alt2_alt3_cons_of_ker' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track42.wedgeAlt_alt2_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track42.contractAlt3_double_wedge33_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track42.contractAlt3_add_vec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track42.contractAlt3_smul_vec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track42.contractAlt3_zero_vec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track42.contractAlt3_sum_form' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track42.contractAlt3_smul_form' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track42.finrank_range_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track42.finrank_range_le_two_mul_codim_of_restrict_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track42.codim_iInf_ker_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track42.cubic_wedge_cubic_koszul_rigidity_14' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track42.cubic_mul_cubic_deg5_koszul_rigidity_14' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track42.galois_det3_koszul_rigidity_all_m_ge_7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track42.exists_rigid_alt3_f2_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track42.cubic_wedge_cubic_exact_min_dim_10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track42.wedgeAlt_comm_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track42.wedgeAlt_assoc_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track42.wedgeAlt_self_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track42.finSuccAbove1' depends on axioms: [Quot.sound]
'RhoFloor.Frontier.Track42.wedgeAlt_linToAlt1_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track42.restrict_ker_zero_of_wedge1_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track42.restrict_iInf_ker_zero_of_sum_wedge1_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track42.exists_wedge1_of_restrict_ker_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track42.exists_sum_wedge1_of_restrict_iInf_ker_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track42.wedgeAlt_alt1_alt3_cons_of_ker' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track42.multiform_lin_wedge_cubic_rigidity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track42.alt2_bilin_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track42.multiform_quad_wedge_cubic_rigidity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track42.hyperplane_collapse_step2_on_ker' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track42.multiWedgeAlt3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track42.multiform_cubic_wedge_cubic_koszul_rigidity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track42.galoisDet3AltForm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track42.det3_contraction_rank_exact_of_functional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track42.galois_det3_multiform_contraction_rank_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track42.galois_det3_multiform_koszul_rigidity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track42.galois_cubic_obstruction_family_all_s' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track42.multiform_cubic_koszul_bounds_all_s' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track42.cubicKoszulRankBound' depends on axioms: [propext]
'RhoFloor.Frontier.Track42.cubicKoszulRankBound_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track42.six_mul_add_two_le_cubicKoszulRankBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track42.two_mul_add_two_le_cubicKoszulRankBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track42.hybridCubicRankBound' depends on axioms: [propext]
'RhoFloor.Frontier.Track42.hybridCubicRankBound_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track42.multiform_cubic_mul_cubic_deg5_collapse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track42.multiform_quad_mul_cubic_deg4_collapse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track42.multiform_lin_mul_cubic_deg3_collapse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track42.multiform_cubic_mul_cubic_deg3_zero_cut_collapse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track42.hybrid_lin_cubic_plus_quad_quad_decoupling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track42.hybrid_deg6_cubic_and_deg4_quad_collapse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track42.IsDeg3OrHighRankCubicCubicProgram' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track42.deg6_cubic_cubic_zero_cut_collapse_to_deg3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track42.track42_deg6_cubic_cubic_mm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track42.track42_deg6_cubic_cubic_matsq_quarter_nsq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track42.IsDeg3OrHybridDeg4AndHighRankDeg6Program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track42.hybrid_deg6_cubic_and_deg4_collapse_to_deg3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track42.track42_hybrid_deg6_deg4_mm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track42.track42_hybrid_deg6_deg4_matsq_quarter_nsq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track42.low_contraction_rank_cubic_unbounded_kill_codim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track42.track42_master_capstone' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 4. Verbatim Independent Python Verifier Transcript (`verify_track42.py`)

Command: `taskset -c 4 python3 -W error -B rhofloor/sketches/frontier_tracks/track42_multiform_cubic_koszul_deg6_mm/verify_track42.py` (exit code `0`, zero warnings):

```text
=== FRONT A: Single-Form Cubic x Cubic (Rank 14 & Sharp N=9 -> 10 Transition) ===
  [PASS] Galois det_3 (m=3, N=9): uniform contraction rank = 6 (exhaustive (511 vectors))
  [PASS] Galois det_3 (m=4, N=12): uniform contraction rank = 8 (exhaustive (4095 vectors))
  [PASS] Galois det_3 (m=5, N=15): uniform contraction rank = 10 (180 vectors)
  [PASS] Galois det_3 (m=6, N=18): uniform contraction rank = 12 (186 vectors)
  [PASS] Galois det_3 (m=7, N=21): uniform contraction rank = 14 (192 vectors)
  [PASS] Galois det_3 (m=3, N=9, rank=6): dim ker(tau ^ .) = 28 (> 1, N=9 wall)
  [PASS] Galois det_3 (m=4, N=12, rank=8): dim ker(tau ^ .) = 1 (exact Koszul rigidity)
  [PASS] Sharp N=10 witness tau_10 (9 terms): dim ker = 1 (rank 119/120), contraction-rank histogram = {4: 13, 6: 202, 8: 808}
=== FRONT B: Multi-Form Lambda^1^3, Lambda^2^3, Lambda^3^3 Rigidity & All-s 6s Galois Obstruction ===
  [PASS] Lambda^1 ^ Lambda^3 -> Lambda^4 (s=1, F_2^12, rank=8): dim ker = 0
  [PASS] Lambda^1 ^ Lambda^3 -> Lambda^4 (s=2, F_2^12, rank=8): dim ker = 0
  [PASS] Lambda^1 ^ Lambda^3 -> Lambda^4 (s=3, F_2^12, rank=8): dim ker = 0
  [PASS] Lambda^2 ^ Lambda^3 -> Lambda^5 (s=1, F_2^12, rank=8): dim ker = 0
  [PASS] Lambda^2 ^ Lambda^3 -> Lambda^5 (s=2, F_2^12, rank=8): dim ker = 0
  [PASS] Lambda^3 ^ Lambda^3 -> Lambda^6 (s=2, ALL 6 F_16 det_3 pairs, F_2^12, rank=8 < 12): dim ker = 111 for every pair (> 3, confirming threshold MUST grow with s!)
  [PASS] Lambda^3 ^ Lambda^3 -> Lambda^6 (s=2, rigid pair on F_2^12): dim ker = 3 = s(s+1)/2
  [PASS] Galois 6s Obstruction (s=1, L=GF(2^3), K=GF(2^1), N=9): uniform rank = 6 [exhaustive (1 comb x 511 nonzero vectors)], syzygy = 0 [exhaustive (84 basis 6-tuples)], strict non-Koszul witness verified
  [PASS] Galois 6s Obstruction (s=2, L=GF(2^6), K=GF(2^2), N=18): uniform rank = 12 [sampled (3 combs x 24 nonzero vectors)], syzygy = 0 [sampled (40 6-tuples)], strict non-Koszul witness verified
  [PASS] Galois 6s Obstruction (s=3, L=GF(2^9), K=GF(2^3), N=27): uniform rank = 18 [sampled (7 combs x 24 nonzero vectors)], syzygy = 0 [sampled (40 6-tuples)], strict non-Koszul witness verified
=== FRONT C: Zero-Cut 3-Stage Boolean Cascade, Hybrid (1,3)+(2,2) Decoupling & Rim Wall 42A ===
  [PASS] Small-space exact ANF/Mobius illustration on F_2^{12} (4096 pts, rank=8 < 56): deg(c_i*d_i)=6, deg(sum)=3, exact global identity sum c_i*d_i = c_0 + c_1 (0 cuts!)
  [PASS] Theorem-threshold s=2 zero-cut Boolean cascade on (GF(2^{28}))^3 = F_2^{84}: uniform rank = 56 (= 9*2^2+9*2+2, 3 combs x 12 vecs), Delta_6(c_i*d_i)=1 witnessed, sum = c_0 + c_1 (2000 pts, Delta_4=0 on 40 4-tuples)
  [PASS] Hybrid (1,3)+(2,2) degree-4 decoupling on F_2^{12} (rank(omega)=12 >= 8, rank(tau)=8 >= 6): dim ker = 1 (forces L = 0!)
  [PASS] Rim Wall 42A (m=2, N=9): rank(iota_e0 tau) = 2, tau|_W != 0 across all 25 random subspaces of codim <= 1
  [PASS] Rim Wall 42A (m=3, N=12): rank(iota_e0 tau) = 2, tau|_W != 0 across all 25 random subspaces of codim <= 2
  [PASS] Rim Wall 42A (m=4, N=15): rank(iota_e0 tau) = 2, tau|_W != 0 across all 25 random subspaces of codim <= 3

ALL TRACK 42 INDEPENDENT VERIFICATION CHECKS PASSED (0 warnings, 0 failures).
```
