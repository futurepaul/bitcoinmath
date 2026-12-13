# Track 10 Lean 4 Formalization Status (Adaptive Bilinear Surjectivity at Sharp Width `b = m + 2r`, Separation Walls & `2^{r+1}` Sheet Cover)

**Formalization file:** [`RhoFloor/Frontier/Track10.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track10.lean) (`2,898` lines, `49` proved `theorem`/`lemma` declarations, `14` primary `theorem`s + `3` zero-target subcase lemmas indexed below)

**Verification command & result:**
```bash
cd /home/futurepaul/.t3/projects/rhofloor && lake env lean RhoFloor/Frontier/Track10.lean
# Exit code: 0 (ZERO errors, ZERO warnings, ZERO output)
```

**Integrity audit:**
- Imports: 100% self-contained, importing **only Mathlib4** (`Mathlib.LinearAlgebra.*`, `Mathlib.Data.ZMod.Basic`, `Mathlib.Tactic`).
- `sorry`: **0** (only mentioned in header docstring)
- Custom `axiom`: **0**
- `native_decide`: **0**
- `unsafe` / `admit` / `set_option`: **0**
- Axiom dependencies: Every primary theorem and subcase lemma was audited via `#print axioms` through `lake env lean --stdin`; every single declaration depends strictly on `[propext, Classical.choice, Quot.sound]`.

---

## 1. Master Index of Formalized `[ADVANCE]` and `[WALL]` Theorems

### Block 1 — `[ADVANCE 1]`: Adaptive Bilinear Surjectivity at Sharp Width `b ≥ m + 2r` (Closing the `⌈log_q m⌉` Gap Over Every Field `K`)

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[ADVANCE]` | `adaptive_bilinear_surjective_zero_infinite` | [Track10.lean:L479](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track10.lean#L479) | Zero-target closure (`T = 0`) at `b ≥ m + 2r` over any **infinite field** `K`, via an `r`-step inductive subspace `W` transverse to all `U_i` and disjoint from all `V_j⊥`. |
| `[ADVANCE]` | `adaptive_bilinear_surjective_zero_small` | [Track10.lean:L590](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track10.lean#L590) | Zero-target closure (`T = 0`) at `b ≥ m + 2r` over any **finite field** `𝔽_q` for `m ≤ 3` (all `r ≥ 0`), via greedy `0 ∈ L_k` vs `0 ∉ L_k` avoidance (`m < q²`). |
| `[ADVANCE]` | `adaptive_bilinear_surjective_zero_large` | [Track10.lean:L858](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track10.lean#L858) | Zero-target closure (`T = 0`) at `b ≥ m + 2r` over any **finite field** `𝔽_q` for `m ≥ 4` (all `r ≥ 0`), via elementary counting over `Ω = (Fin d → E)` with `d = r + ⌊m/2⌋` (`m(q^{c-a}+1) ≤ q^{c+1}` + strict `q^d - 1 < q^d`). |
| `[ADVANCE]` | `adaptive_bilinear_surjective_zero` | [Track10.lean:L1222](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track10.lean#L1222) | Unified zero-target closure (`T = 0` at `b ≥ m + 2r`) over **every field `K`** (finite or infinite) and all `m, r : ℕ`. |
| `[ADVANCE]` | `adaptive_bilinear_surjective_pairing` | [Track10.lean:L1303](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track10.lean#L1303) | **Main Pairing Theorem:** Over **every field `K`**, for all `m, r, b : ℕ` with `b ≥ m + 2r` and any nondegenerate bilinear pairing `B : E × F → K` (`dim = b`), adaptive Schur-complement peeling reduces `T ≠ 0` to `T = 0` with zero width loss, achieving full surjectivity onto all `T ∈ K^{m × m}`. |
| `[ADVANCE]` | `adaptive_matrix_surjective_sharp` | [Track10.lean:L1612](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track10.lean#L1612) | **Main Matrix Theorem:** Over **every field `K`**, at `b ≥ m + 2r`, independent row-affine constraints `L_i, R_j ⊆ K^b` of codimension `≤ r` map surjectively via `(X, Y) ↦ X * Yᵀ` onto all of `K^{m × m}`. |
| `[ADVANCE]` | `global_affine_bilinear_surjective_sharp` | [Track10.lean:L1712](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track10.lean#L1712) | **Coupled Global Affine System Theorem:** Any nonempty global affine system `A(X, Y) = c` over `K` whose individual left/right row column-blocks all have rank `≤ r` maps surjectively via `(X, Y) ↦ X * Yᵀ` onto all of `K^{m × m}` whenever `b ≥ m + 2r`. |
| `[ADVANCE]` | `f2_global_affine_ext_surjective_sharp` | [Track10.lean:L1764](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track10.lean#L1764) | **`𝔽₂ → K` Base-Change Theorem:** Any nonempty binary affine system `A(X, Y) = c` over `ZMod 2` with individual row-block `𝔽₂`-ranks `≤ r` maps surjectively over **every** field extension `K / 𝔽₂` (including `𝔽₂` and `𝔽₄`) onto all of `K^{m × m}` whenever `b ≥ m + 2r`. |

### Block 2 — `[ADVANCE 2]`: Target-Independent (Fixed-`X`) Upper Bound at `b ≥ m + 2r + ⌈log_q m⌉` & `m ≤ q`

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[ADVANCE]` | `fixed_left_surjective_of_union_bound` | [Track10.lean:L1809](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track10.lean#L1809) | Over any finite field `K` (`|K| = q`), whenever `b ≥ m + 2r` and `m ≤ q^{b - (m + 2r) + 1}`, a **single target-independent** `X` works simultaneously for all targets `T ∈ K^{m × m}`. |
| `[ADVANCE]` | `fixed_left_surjective_of_le_card` | [Track10.lean:L2078](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track10.lean#L2078) | At sharp width `b ≥ m + 2r`, target-independent `X` suffices whenever `m ≤ q`. |
| `[ADVANCE]` | `fixed_left_surjective_of_log_slack` | [Track10.lean:L2100](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track10.lean#L2100) | Explicit logarithmic-slack formulation: if `m ≤ q^s` and `b ≥ m + 2r + s`, target-independent `X` suffices. |

### Block 3 — `[WALL 1]` & `[WALL 2]`: Exact Width Sharpness & Adaptive-vs-Fixed-`X` Separation

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[WALL]` | `sharp_width_wall_below_m_add_two_r` | [Track10.lean:L2127](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track10.lean#L2127) | **`[WALL 1]` Sharpness at `b = m + 2r - 1`:** Over every field `K`, for all `m ≥ 1, r ≥ 0`, killing the first `r` left coordinates and last `r` right coordinates gives codimension-`r` spaces where every `X * Yᵀ` has rank `≤ m - 1`, missing `I_m`. |
| `[WALL]` | `nonadaptive_fixed_left_wall_general` | [Track10.lean:L2266](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track10.lean#L2266) | **`[WALL 2A]` Universal Adaptive-vs-Fixed-`X` Separation (`𝔽_q`):** For every finite field `𝔽_q` at `m = q + 1, r = 1, b = q + 3`, the projective line `PG(1, q)` inside a 2-plane blocks **every** fixed target-independent `X`, while adaptive `X(T)` hits **every** `T ∈ K^{m × m}`. |
| `[WALL]` | `nonadaptive_fixed_left_wall_f2_m3_r1_b5` | [Track10.lean:L2524](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track10.lean#L2524) | **`[WALL 2B]` Concrete `𝔽₂` Test-10 Witness (`m = 3, r = 1, b = 5`):** Explicit `U = {x₄ = 0}` and right normals `{e₀, e₁, e₀ + e₁}` witness separating fixed-`X` failure from adaptive surjectivity. |

### Block 4 — `[ADVANCE 3]`: `2^{r + 1}` Encoding-Density & Sheet-Cover Lower Bound

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[ADVANCE]` | `bilinear_ksound_sheet_rank_and_card` | [Track10.lean:L2763](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track10.lean#L2763) | At `b ≥ m + 2r`, any nonempty binary affine sheet `A(X, Y) = c` avoiding a target fiber `{X * Yᵀ = T}` over any extension `K / 𝔽₂` has some row block of rank `≥ r + 1`, total rank `≥ r + 1`, and Boolean cardinality `≤ 2^{2mb - (r+1)}`. |
| `[ADVANCE]` | `bilinear_ksound_cover_card_ge_two_pow` | [Track10.lean:L2833](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track10.lean#L2833) | Any finite cover of the Boolean cube `((Fin m × Fin b) ⊕ (Fin m × Fin b)) → 𝔽₂` by sheets of size `≤ 2^{2mb - (r+1)}` requires at least `2^{r+1}` sheets. |
| `[ADVANCE]` | `bilinear_ksound_affine_cover_lower_bound` | [Track10.lean:L2868](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track10.lean#L2868) | End-to-end `2^{⌊(b - m)/2⌋ + 1}` sheet-cover lower bound (for `m ≥ 1`, taking the maximal admissible `r = ⌊(b - m)/2⌋`, over a fixed extension `K / 𝔽₂` with possibly sheet-dependent target fibers `T_α`; note that this lower bound is not pointwise tight, e.g., at `m = 1, r = 1, b = 3, K = 𝔽₂`, isotropic-subspace dimension forces `≥ 8` sheets while the bound gives `4`). |

---

## 2. `#print axioms` Verification Output

Verified directly against [`RhoFloor/Frontier/Track10.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track10.lean) via `lake env lean --stdin` (exit code `0`):

```text
'RhoFloor.Frontier.Track10.adaptive_bilinear_surjective_zero_infinite' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track10.adaptive_bilinear_surjective_zero_small' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track10.adaptive_bilinear_surjective_zero_large' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track10.adaptive_bilinear_surjective_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track10.adaptive_bilinear_surjective_pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track10.adaptive_matrix_surjective_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track10.global_affine_bilinear_surjective_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track10.f2_global_affine_ext_surjective_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track10.fixed_left_surjective_of_union_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track10.fixed_left_surjective_of_le_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track10.fixed_left_surjective_of_log_slack' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track10.sharp_width_wall_below_m_add_two_r' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track10.nonadaptive_fixed_left_wall_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track10.nonadaptive_fixed_left_wall_f2_m3_r1_b5' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track10.bilinear_ksound_sheet_rank_and_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track10.bilinear_ksound_cover_card_ge_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track10.bilinear_ksound_affine_cover_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```
