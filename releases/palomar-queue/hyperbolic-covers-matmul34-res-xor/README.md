# `hyperbolic-covers-matmul34-res-xor`: Exact `minAvoidCodim(3, 4, K) = 4`, Exact `cover_linear(Q_5⁻¹(0), 𝔽₂) = 20` & All-Affine Odd-`b` Covers, and Non-Vacuous `𝔽₄`-Sound `Res(⊕)` First-Capture Seam Conservation

> **Lean Toolchain:** `leanprover/lean4:v4.36.0` · **Mathlib4:** `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
> **Verification Standard:** Self-contained, pure-Mathlib4 Lean 4 (`module`) package (`Challenge.lean`, `Solution.lean`, `Audit.lean`, `comparator.json`, `formalization.yaml`, plus independent verifier `verify_track31.py`). In `Solution.lean`, `HyperbolicResXor.lean`, and `HyperbolicResXor/`, there are zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `maxHeartbeats` overrides, and zero `RhoFloor` imports (`Challenge.lean` contains only the 34 intentional headline theorem `sorry` stubs verified against `Solution.lean` by `Audit.lean`, with zero `sorry` in definitions and zero witness leaks). All 34 headline theorems in `Solution.lean` depend strictly on `[propext, Classical.choice, Quot.sound]` and pass `lake build Challenge`, `lake build --wfail HyperbolicResXor Solution Audit`, and `lake env lean -DwarningAsError=true Audit.lean`.
> **Author & Methodology Disclosure:** Authored by Paul Miller with AI assistance and mechanically verified in the Lean 4.36.0 kernel (`Audit.lean`). Prior literature and foundational components are credited explicitly below. Prior to external peer review, results are stated as *proved and verified here* rather than claimed as peer-reviewed priority results.

---

## Abstract

This standalone pure-Mathlib4 Lean 4 package exports **34 headline theorems** in [`Solution.lean`](./Solution.lean) against [`Challenge.lean`](./Challenge.lean) (alongside 5 `F4` field-law theorems and 14 supporting / embedded foundational theorems under `HyperbolicResXor.Proofs`), advancing three coupled fronts while sealing each structural boundary with an exact, kernel-verified rim wall:

### 1. Front A — Zero-Shard `𝔽₄`-Sound `Res(⊕)` First-Capture Seam Conservation & Sheet-Cover Lower Bounds
1. **Universal `K`-Sound `Res(⊕)` / `Sem-Lin` First-Capture Seam Conservation (`sheet_mono_of_bool_sheet_mono`, `leak_res_eq`, `leak_lin_eq`, `leak_sem2_eq`, `seam_conservation_cover`, `refutation_inputClauses_cover_bool`, `sheet_eq_affine_and_codim_invariance`):**
   Over every field extension `K / 𝔽₂`, every ghost point `z ∈ V_K(F)` in a `K`-sound `GhostRefutation` (5-rule fragment + Itsykson–Sokolov semantic weakening `semWeak` + binary semantic-linear inference `sem2`) is first captured at a unique earliest line `u`, which must be a leaking binary step (`res`/`lin`/`sem2`; semantic weakening never leaks). Independently, input clauses cover all of `𝔽₂^n` and enjoy base-change codimension invariance `finrank_K(clauseDir K C) = finrank_{𝔽₂}(clauseDir 𝔽₂ C)`.
2. **Exact `Q_3` `𝔽₄` Cover (`= 20`), Non-Vacuous First-Capture Seam Lower Bound, Kernel-Certified Non-Vacuity, & Unconfined 1-Step Wall (`f4_hyperbolic_b3_exact_cover_20`, `res_xor_f4_q3_seam_cover_ge_20`, `exists_satisfiable_confined_tblock_seam_refutation`, `exists_satisfiable_confined_q3_seam_refutation`, `res_xor_f4_q3_unconfined_wall`):**
   - Exact **`cover(Q_3⁻¹(0), 𝔽₄) = 4² + 4 = 20`** (matching Eisfeld–Storme–Sziklai 2001, Thm 2.3 / Cor. 2.4), yielding **`≥ 20`** distinct first-capture variety seam steps (`IsFirstCaptureSeamStep`) for fiber-confined `𝔽₄`-sound `Res(⊕)` refutations.
   - **100% kernel-certified non-vacuity:** Explicit satisfiable witnesses for ALL `t ≥ 1, b ≥ 1` (`n = 4tb + 1`) and specialized at `t = 1, b = 3` (`n = 13`), proving inside Lean that Boolean UNSAT, `KSoundEncoding`, surjective projection onto `(Q_b⁻¹(0))^t`, and first-capture confinement `hconf` are simultaneously satisfiable.
   - **Sealed Unconfined Wall:** Without first-capture confinement, the Boolean-UNSAT 7-variable system `{Q_3(X_0..X_5), X_6² + X_6 + 1}` admits a 3-line `𝔽₄`-sound `Res(⊕)` refutation with ONLY **1** first-capture seam step (`≤ 1` binary step total) violating `hconf`.
3. **Unconditional Rectangular `X * Yᵀ` `𝔽₄`-Sound `Res(⊕)` Bounds & `m = 2` Specialization (`res_xor_f4_rect_matmul_unconditional_width_and_count`, `res_xor_f4_rect_matmul_f4_cover_ge_four_pow`, `f4_matmul_m2_exact_threshold`):**
   For all `2 ≤ m < b`: every `𝔽₄`-sound input clause with nonempty falsifier sheet `(sheet F4 C).Nonempty` for `rectMatmulUnsatPoly` has codimension and literal width **`≥ b - m + 2`**; every refutation contains **`≥ 2^{b - m + 2}`** input-clause line indices; and every `𝔽₄`-domain cover by `𝔽₂`-defined linear clauses where each clause avoids at least one (possibly clause-dependent) target matrix `T_α` has size **`≥ 4^{b - m + 2}`** (`≥ 4^b` at `m = 2`, paired with exact `minAvoidCodim(2, b, 𝔽₄) = b`).
4. **Tensorized `t`-Block Lower Bounds (`≥ 20 · 17^{t - 1}`, `≥ 267 · 257^{t - 1}`) & `33 < 36` Submultiplicativity Wall (`affine_sheet_in_prod_decouples`, `hyperbolic_prod_cover_lb_general`, `res_xor_f4_tblock_q3_seam_cover_ge`, `res_xor_f4_tblock_q5_seam_cover_ge`, `hyperbolic_b3_prod_submultiplicative_wall_f2`):**
   Coupled affine sheets decouple cleanly on direct products (`affine_sheet_in_prod_decouples`), yielding `≥ L · (|K|^{b - 1} + 1)^{t - 1}` for all `|K| ≥ 3` (`≥ 20 · 17^{t - 1}` on `Q_3^t`, `≥ 267 · 257^{t - 1}` on `Q_5^t`). Conversely, naive exact multiplicativity on `Q_3⁻¹(0)²` over `𝔽₂` is refuted by the kernel-verified **33-sheet** product cover `pg32SqCover33` (`33 < 36 = 6²`, zero `native_decide`).

### 2. Front B1 — Odd-`b` Hyperbolic Zero-Fiber & Full-Cube Cover Breakthroughs
5. **Arbitrary-Field Two-Family Parity & Universal `𝔽_q` Odd-`b` Quadratic Bound (`hyperbolic_max_ts_inter_parity`, `hyperbolic_odd_fq_linear_cover_ineq`, `hyperbolic_odd_fq_affine_cover_ineq`, `hyperbolic_b5_f3_cover_ge_88`, `hyperbolic_b5_f4_cover_ge_267`):**
   Proved over every field `K` (including char 2) via even rank of alternating bilinear forms, giving `N(N - 2)(q - 1) ≤ 2(N - q^{2k})(N - q^{2k} - 1)(q^{2k + 1} - 1)` for all linear covers (and all affine covers when `q ≥ 3`), upgrading `Q_5⁻¹(0)` over `𝔽₃` to **`≥ 88`** (`[88, 91]`) and over `𝔽₄` to **`≥ 267`** (`[267, 274]`).
6. **Exact Linear Cover `cover_linear(Q_5⁻¹(0), 𝔽₂) = 20` (`ip_f2_b5_linear_cover_exact_20`):**
   Eliminates `N = 19` via concentration-subspace extraction `W*`, exact 4-case Diophantine classification, and Fano-plane closure on `S_0 ⊆ W* \ {0}`, matching the 20-sheet linear witness.
7. **Unconditional All-Affine `𝔽₂` Odd-`b` Upgrade `≥ 2^{2k} + 3` (`hyperbolic_no_dim_b_sheet_in_nonzero_fiber`, `ip_f2_odd_affine_cover_ge_2pow2k_add_3`, `ip_f2_b5_affine_cover_bracket_19_20`, `ip_f2_b5_full_cube_cover_bracket_50_51`):**
   Via shift-isometry parity transfer, all-affine directional multiplicity ceilings `2^{b - 1} + c(v) ≤ |I|`, `hyperbolic_dim_b_sheets_nonempty_inter_general`, and `phiWeight` convex-slope bounds, narrows `cover(Q_5⁻¹(0), 𝔽₂)` unconditionally to **`[19, 20]`** and the full 10-bit cube `cover(Q_5, 𝔽₂)` unconditionally to **`[50, 51]`**.

### 3. Front B2 — Exact Field-Universal `minAvoidCodim(3, 4, K) = 4`
8. **Field-Universal Codim-3 Surjectivity, Exact `minAvoidCodim(3, 4, K) = 4`, & Upgraded `(3, 4)` `Res(⊕)` Bounds (`matmul_34_surjective_of_codim_le_3`, `matmul_34_exact_min_avoid_codim`, `matmul_34_sheet_cover_lb`, `res_xor_f4_matmul_34_upgraded_lb`):**
   Over **every** field `K` (finite or infinite, arbitrary characteristic), every affine sheet of codimension `≤ 3` (`finrank K W ≥ 21`) in `(K^{3×4})²` maps surjectively onto `K^{3×3}` under `(X, Y) ↦ X * Yᵀ`. Combined with the zero-row codim-4 witness, this establishes exact **`minAvoidCodim(3, 4, K) = 4`**, finite-field avoiding sheet-cover bound **`≥ |K|⁴`**, and upgraded `(3, 4)` `𝔽₄`-sound `Res(⊕)` bounds: width **`≥ 4`** (for nonempty-sheet input clauses), **`≥ 16`** Boolean input-clause line indices, and **`≥ 256`** `𝔽₄`-domain sheets.

---

## Literature Positioning & Exact Scope Qualifications

| Prior Work | Contribution Credited | Relationship to `hyperbolic-covers-matmul34-res-xor` |
|---|---|---|
| Jörg Eisfeld, Leo Storme, & Péter Sziklai (2001), *Minimal Covers of the Klein Quadric*, *J. Combin. Theory Ser. A* **95**(1), pp. 145–157 ([DOI](https://doi.org/10.1006/jcta.2000.3157), [UGent Biblio](https://biblio.ugent.be/publication/169241)), Thm 2.3 & Cor. 2.4 | Exact minimum 2-cover cardinality $q^2 + q$ of the Klein quadric $Q^+(5, q)$ | Independently proved from scratch for all affine covers in `HyperbolicResXor/Track20Hyperbolic.lean` (`hyperbolic_b3_exact_cover_general`), instantiated at $q = 4$ (`= 20`) in `f4_hyperbolic_b3_exact_cover_20`, and wired into `𝔽₄`-sound `Res(⊕)` seam conservation |
| Dmitry Itsykson & Dmitry Sokolov (2020), *Resolution over linear equations modulo two*, *Annals of Pure and Applied Logic* **171**(1), 102722 ([DOI](https://doi.org/10.1016/j.apal.2019.102722)), §6 | `Res(⊕)` proof system and semantic weakening calculus | Formalized in `GhostRefStep` (`semWeak` never leaks over any extension `K / 𝔽₂` by `sheet_mono_of_bool_sheet_mono`); first-capture seam conservation proved universally in `seam_conservation_cover` |
| R. C. Bose & R. C. Burton (1966), *A characterization of flat spaces in a finite geometry and the uniqueness of the Hamming and the MacDonald codes*, *J. Combin. Theory* **1**(1), pp. 96–104 ([DOI](https://doi.org/10.1016/S0021-9800(66)80007-8)) | Classical one-family projective flat-space cover theorem | Classical finite-geometry backdrop for generator covers of hyperbolic quadrics |

### Exact Scope Qualifications & Sealed Boundaries

1. **Nonempty-Sheet Qualification on Clause Width:**
   The width lower bounds (`≥ b - m + 2` in `res_xor_f4_rect_matmul_unconditional_width_and_count` and `≥ 4` in `res_xor_f4_matmul_34_upgraded_lb`) apply to input clauses with **nonempty falsifier sheet** `(sheet F4 C).Nonempty`. The singleton tautology `[0 = 0]` has empty falsifier sheet, is trivially `𝔽₄`-sound, and has width `1`.
2. **Input-Clause Line-Index Counts vs. Distinct Clauses & Monochromatic Cube Comparison:**
   The Boolean refutation counts (`≥ 2^{b - m + 2}` and `≥ 16`) count **input-clause line indices** in `pf.lines` (not deduplicated distinct clauses) and are derived purely from rectangular avoiding codimension. On the specific polynomial `rectMatmulUnsatPoly` (which depends only on the zeroth rows `(X * Yᵀ)_{0,0}`), `𝔽₄`-soundness makes every Boolean input sheet monochromatic for the `2b`-bit inner product, where Track 14's monochromatic cube-cover bound gives the stronger `≥ 3 · 2^{b - 1}` (e.g. `24` at `(3, 4)`).
3. **Clause-Dependent Avoided Targets & Non-Attainability of `= 4^b`:**
   The `𝔽₄`-domain clause-cover bounds (`≥ 4^{b - m + 2}`, `≥ 4^b` at `m = 2`, `≥ 256` at `(3, 4)`) allow each clause `C_α` to avoid its own (clause-dependent) target matrix `T_α`. At `m = 2`, equality `= 4^b` is unattainable for `𝔽₂`-defined linear clauses covering `(𝔽₄^{2×b})²`, because `4^b` disjoint codim-`b` `𝔽₂`-defined sheets would require `4^b · 2^{3b} = 2^{5b} > 2^{4b}` Boolean points.
4. **First-Capture Seam Confinement, Non-Vacuity, & Unconfined Wall:**
   The `≥ 20`, `≥ 20 · 17^{t - 1}`, and `≥ 267 · 257^{t - 1}` bounds confine **first-capture variety seam steps** (`IsFirstCaptureSeamStep`, excluding later steps such as `[]` once all variety points are captured). Simultaneous satisfiability of all hypotheses is certified inside the Lean kernel for every `t ≥ 1, b ≥ 1` (`exists_satisfiable_confined_tblock_seam_refutation`) and specialized to `n = 13` (`exists_satisfiable_confined_q3_seam_refutation`), while `res_xor_f4_q3_unconfined_wall` proves that omitting confinement drops the seam count to `1`.
5. **Submultiplicativity Wall & Remaining Open Rims:**
   `hyperbolic_b3_prod_submultiplicative_wall_f2` refutes naive exact multiplicativity on `Q_3⁻¹(0)²` over `𝔽₂` (`33 < 36 = 6²` via `pg32SqCover33`). Open rims remaining for future work: determining whether a genuinely non-linear affine 19-sheet cover of `Q_5⁻¹(0)` over `𝔽₂` exists (closing `[19, 20]` and full-cube `[50, 51]`), closing `[88, 91]` (`𝔽₃`) and `[267, 274]` (`𝔽₄`) at `b = 5`, and exact `minAvoidCodim(m, b, K)` for higher rectangular pairs such as `(3, 5)`, `(4, 5)`, and `(6, 7)`.
6. **Scoped Axiom & `sorry` Guarantee:**
   The zero-`sorry` and `[propext, Classical.choice, Quot.sound]` guarantee applies strictly to `Solution.lean`, `HyperbolicResXor.lean`, and `HyperbolicResXor/` (`Challenge.lean` carries only the 34 intentional headline theorem `sorry` stubs verified against `Solution.lean` by `Audit.lean`, with zero `sorry` in definitions).

For complete mathematical proofs and theorem concordance, see [`PROOF.md`](./PROOF.md).

---

## Package Layout

| File | Role |
|---|---|
| [`Challenge.lean`](./Challenge.lean) | Standalone pure-Mathlib4 statement interface (40 audited definitions/instances/projections and 34 `sorry`-stubbed headline theorems, zero `sorry` in definitions, zero witness leaks) |
| [`Solution.lean`](./Solution.lean) | Comparator solution root exporting complete kernel-checked proofs of all 34 headline theorems from `HyperbolicResXor` with zero `sorry` |
| [`Audit.lean`](./Audit.lean) | `#print axioms` and programmatic `Challenge` vs. `Solution` kernel equality, inductive-constructor, and foundation audit matching `comparator.json` 1-to-1 |
| [`HyperbolicResXor.lean`](./HyperbolicResXor.lean) | Library umbrella re-exporting all seven submodules |
| [`HyperbolicResXor/Defs.lean`](./HyperbolicResXor/Defs.lean) | Shared `affineSheetSet`, `hyperbolicQ`, `stdW0`, concrete `F4` field + instances, `LinLit`, `evalLin`, `sheet`, `variety`, `KSoundEncoding`, `GhostRefStep`, `IsFirstCaptureSeamStep`, `GhostRefutation`, `clauseDir`, `vecToMatPairEquiv`, and `rectMatmulUnsatPoly` definitions matching `Challenge.lean` identically |
| [`HyperbolicResXor/Track20Rect.lean`](./HyperbolicResXor/Track20Rect.lean) | Embedded pure-Mathlib4 rectangular `X * Yᵀ` codimension `b - m + 1` surjectivity, avoiding sheet-cover bounds, zero-row witnesses, and exact `m = 2` avoiding codimension |
| [`HyperbolicResXor/Track20Hyperbolic.lean`](./HyperbolicResXor/Track20Hyperbolic.lean) | Embedded pure-Mathlib4 hyperbolic polar form, orthocomplement, `hyperbolic_dim_b_sheets_nonempty_inter_general`, zero-fiber cardinality, affine-to-linear lifting (`|K| ≥ 3`), and exact `cover(Q_3⁻¹(0), 𝔽_q) = q² + q` |
| [`HyperbolicResXor/Track20OddCovers.lean`](./HyperbolicResXor/Track20OddCovers.lean) | Embedded pure-Mathlib4 spread-extension recursion and odd-`b` cover upper bounds (`91` over `𝔽₃`, `274` over `𝔽₄`, `20` and `51` over `𝔽₂` at `b = 5`) |
| [`HyperbolicResXor/F4ResXorSeam.lean`](./HyperbolicResXor/F4ResXorSeam.lean) | Universal `K`-sound `Res(⊕)` seam conservation, exact `Q_3` `𝔽₄` cover `= 20`, first-capture seam lower bounds, kernel-certified non-vacuity witnesses, unconfined 1-step wall, rectangular `X * Yᵀ` `Res(⊕)` bounds, `t`-block decoupling & lower bounds, and `33 < 36` `pg32SqCover33` submultiplicativity wall |
| [`HyperbolicResXor/OddHyperbolicCovers.lean`](./HyperbolicResXor/OddHyperbolicCovers.lean) | Arbitrary-field two-family intersection parity, universal `𝔽_q` odd-`b` quadratic bound (`𝔽₃ Q_5 ≥ 88`, `𝔽₄ Q_5 ≥ 267`, `t`-block `Q_5 ≥ 267 · 257^{t-1}`), exact `cover_linear(Q_5⁻¹(0), 𝔽₂) = 20`, and unconditional all-affine `𝔽₂ ≥ 2^{2k} + 3` (`Q_5 ∈ [19, 20]`, full cube `∈ [50, 51]`) |
| [`HyperbolicResXor/Matmul34Exact.lean`](./HyperbolicResXor/Matmul34Exact.lean) | Field-universal `GL_3` trace-inverse surjectivity, rank-1 rigidity, exact `minAvoidCodim(3, 4, K) = 4`, finite-field `≥ |K|⁴` sheet-cover bound, and upgraded `(3, 4)` `𝔽₄`-sound `Res(⊕)` lower bounds |
| [`verify_track31.py`](./verify_track31.py) | Standalone executable verifier (`python3 -W error -B verify_track31.py`) auditing package hygiene, `F4` field laws, `pg32SqCover33` (`1,296/1,296` pairs), odd-`b` arithmetic & `phiWeight` contradictions, exhaustive `GL_3(𝔽₂)` (all `262,143` nonzero pairs) + sampled `GL_3(𝔽₃)` (`300` structured/seeded pairs) trace surjectivity, and `(3, 4)` codim-4 avoiding subspace |
| [`comparator.json`](./comparator.json) & [`formalization.yaml`](./formalization.yaml) | `lake comparator` config (`enable_nanoda: true`, matching `Audit.lean` 1-to-1) and Palomar v0.4 metadata |

---

## Reproducible Verification

```bash
# 1. Build standalone Challenge interface (only the 34 expected sorry warnings on headline theorems; 0 in definitions)
lake build Challenge

# 2. Build library, Solution, and Audit with warnings-as-errors (ZERO warnings)
lake build --wfail HyperbolicResXor Solution Audit

# 3. Run full kernel equality & axiom audit (strictly [propext, Classical.choice, Quot.sound])
lake env lean -DwarningAsError=true Audit.lean

# 4. Run standalone executable verifier (zero warnings)
python3 -W error -B verify_track31.py
```
