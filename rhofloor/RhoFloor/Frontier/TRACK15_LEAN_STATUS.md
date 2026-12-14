# Track 15 Lean 4 Formalization Status (`det₃` & `TruncMul₅`)

## Verification Summary

| Metric | Value |
|---|---|
| Lean file | [`RhoFloor/Frontier/Track15.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track15.lean) |
| Line count | `20,481` lines (pure Lean 4 kernel, self-contained in `RhoFloor.Frontier.Track15`) |
| Standalone check | `cd /home/futurepaul/.t3/projects/rhofloor && time lake env lean RhoFloor/Frontier/Track15.lean` |
| Standalone result | **PASS** — exit code `0`, `real 3m28.109s`, **0 errors, 0 warnings** (silent stdout/stderr) |
| Independent `#print axioms` check | `lake env lean --stdin` on full file + all 18 headline theorems: **PASS** — exit code `0`, `3m55s`, **0 warnings** |
| Axioms used | Strictly `[propext, Classical.choice, Quot.sound]` across all 18 headline theorems |
| Forbidden-token audit | **0 executable code matches** for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `maxHeartbeats` (only 4 benign occurrences across 3 comment lines at lines 10, 7357, 9555) |

---

## Headline Theorems (18 Kernel-Verified Theorems)

### Target A — Unrestricted `MC(det₃)` and All 3 `GL₃(𝔽₂) × GL₃(𝔽₂)` Hyperplane Orbits

Here `det3 : (Fin 9 → ZMod 2) → ZMod 2` is the `3×3` binary determinant (= permanent over `𝔽₂`). Its three nonzero `GL₃(𝔽₂) × GL₃(𝔽₂)` linear-functional orbits are represented by:
- Orbit 1 (rank 1): `a₀₀ = 0` (`det3_rk1_a0`) and `a₀₀ = 1` (`det3_rk1_a1`)
- Orbit 2 (rank 2): `a₀₀ + a₁₁ = 0` (`det3_rk2_a0`) and `a₀₀ + a₁₁ = 1` (`det3_rk2_a1`)
- Orbit 3 (rank 3): `tr(A) = a₀₀ + a₁₁ + a₂₂ = 0` (`det3_rk3_tr0`) (Note: `tr = 0` has truth-table weight `80` while `tr = 1` has weight `88`, so the two cosets are NOT equivalent; there are 3 nonzero linear-mask orbits and 6 affine hyperplane orbits under `GL₃(𝔽₂) × GL₃(𝔽₂)`, and `mc_det3_ge_7` only needs one strategically chosen coset per mask rank: `a = 0`, `a + e = 1`, `tr = 0`).

| Theorem | Line | Mathematical Statement (Unrestricted Boolean `MC` over `𝔽₂`) | Status |
|---|---|---|---|
| `mc_det3_le_8` | [L5107](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track15.lean#L5107) | `MC(det₃) ≤ 8` (explicit 8-AND cofactor/cross-product circuit) | Verified |
| `mc_det3_ge_7` | [L20382](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track15.lean#L20382) | **`MC(det₃) ≥ 7`** (unrestricted arbitrary-depth circuit lower bound; together with `mc_det3_le_8`, **`7 ≤ MC(det₃) ≤ 8`**) | Verified |
| `mc_det3_rk1_a0_le_6` | [L5211](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track15.lean#L5211) | `MC(det₃|_{a=0}) ≤ 6` | Verified |
| `mc_det3_rk1_a0_ge_6` | [L14347](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track15.lean#L14347) | **`MC(det₃|_{a=0}) ≥ 6`** (exact **`MC(det₃|_{a=0}) = 6`**) | Verified |
| `mc_det3_rk1_a1_le_6` | [L5280](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track15.lean#L5280) | `MC(det₃|_{a=1}) ≤ 6` (Schur-complement `quad × quad` circuit `(e+bd)(i+cg) + (f+cd)(h+bg)`) | Verified |
| `mc_det3_rk2_a0_le_7` | [L5360](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track15.lean#L5360) | `MC(det₃|_{a+e=0}) ≤ 7` | Verified |
| `mc_det3_rk2_a1_le_7` | [L5477](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track15.lean#L5477) | `MC(det₃|_{a+e=1}) ≤ 7` | Verified |
| `mc_det3_rk2_a1_ge_6` | [L20305](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track15.lean#L20305) | **`MC(det₃|_{a+e=1}) ≥ 6`** (`6 ≤ MC(det₃|_{a+e=1}) ≤ 7`) | Verified |
| `mc_det3_rk3_tr0_le_7` | [L5593](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track15.lean#L5593) | `MC(det₃|_{tr=0}) ≤ 7` | Verified |
| `mc_det3_rk3_tr0_ge_6` | [L10383](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track15.lean#L10383) | **`MC(det₃|_{tr=0}) ≥ 6`** (`6 ≤ MC(det₃|_{tr=0}) ≤ 7`) | Verified |

### Target B — `TruncMul₅` (`𝔽₂[t]/(t⁵)`) and the Infinite Family `TruncMulₙ`

Here `truncMul n : Fin n → (Fin (2 * n) → ZMod 2) → ZMod 2` is polynomial multiplication modulo `t^n` over `𝔽₂`.

| Theorem | Line | Mathematical Statement (Unrestricted Boolean `MC` over `𝔽₂`) | Status |
|---|---|---|---|
| `mc_truncMul5_le_11` | [L6060](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track15.lean#L6060) | `HasDepth1QMC (truncMul 5) 11` (explicit 11-AND separated bilinear circuit; hence `MC(TruncMul₅) ≤ qMC(TruncMul₅) ≤ R(TruncMul₅) ≤ 11`) | Verified |
| `mc_truncMul_step` | [L6182](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track15.lean#L6182) | For all `n ≥ 1`: **`MC(TruncMul_{n+1}) ≥ MC(TruncMul_n) + 2`** (unrestricted 2-gate substitution via `circuit_elim_subspace`; cf. Obuchi's substitution lemma) | Verified |
| `mc_truncMul_ge_of_base` | [L6348](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track15.lean#L6348) | Multi-step lift: `MC(TruncMul_k) ≥ B` (`k ≥ 1`) ⇒ `MC(TruncMul_{k+d}) ≥ B + 2d` | Verified |
| `mc_truncMul5_ge_10_of_truncMul4` | [L6362](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track15.lean#L6362) | **Conditional on `h4`** (`MC(TruncMul₄) ≥ 8` in `Track15.MCCircuit`): **`MC(TruncMul₅) ≥ 10`** (bridging from `Track13.mc_truncMul4_ge_8` requires translating both separate circuit namespaces `Track13.MCCircuit` vs. `Track15.MCCircuit` and explicit 4-coefficient `Track13.truncMul4` vs. parameterized finite-sum `Track15.truncMul 4`; verified via stdin and queued for combined package) | Verified (conditional) |
| `mc_truncMul_ge_two_mul_of_truncMul4` | [L6368](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track15.lean#L6368) | **Conditional on `h4`** (`MC(TruncMul₄) ≥ 8` in `Track15.MCCircuit`): **`MC(TruncMul_n) ≥ 2n`** for all `n ≥ 4` (same `Track13.MCCircuit` vs. `Track15.MCCircuit` and `Track13.truncMul4` vs. `Track15.truncMul 4` translation note) | Verified (conditional) |
| `mc_truncMul3_ge_5` | [L6399](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track15.lean#L6399) | Standalone base case: **`MC(TruncMul₃) ≥ 5`** | Verified |
| `mc_truncMul_ge_two_mul_sub_one` | [L6664](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track15.lean#L6664) | Standalone (zero Track 13 dependency): **`MC(TruncMul_n) ≥ 2n - 1`** for all `n ≥ 3` | Verified |
| `mc_truncMul5_ge_9` | [L6671](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track15.lean#L6671) | Standalone: **`MC(TruncMul₅) ≥ 9`** | Verified |

---

## Verbatim `#print axioms` Output

Executed independently via `(cat RhoFloor/Frontier/Track15.lean; ...) | lake env lean --stdin` (exit code `0`, `3m55s`):

```text
'RhoFloor.Frontier.Track15.mc_det3_le_8' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track15.mc_det3_ge_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track15.mc_det3_rk1_a0_le_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track15.mc_det3_rk1_a0_ge_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track15.mc_det3_rk1_a1_le_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track15.mc_det3_rk2_a0_le_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track15.mc_det3_rk2_a1_le_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track15.mc_det3_rk2_a1_ge_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track15.mc_det3_rk3_tr0_le_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track15.mc_det3_rk3_tr0_ge_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track15.mc_truncMul5_le_11' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track15.mc_truncMul_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track15.mc_truncMul_ge_of_base' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track15.mc_truncMul5_ge_10_of_truncMul4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track15.mc_truncMul_ge_two_mul_of_truncMul4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track15.mc_truncMul3_ge_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track15.mc_truncMul_ge_two_mul_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track15.mc_truncMul5_ge_9' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Strict Separation: Kernel-Proved vs. C++ Empirical Probes

- **Kernel-Proved (Lean 4):** Every theorem in the tables above (all 18 headline bounds) is 100% formally verified by the Lean 4 kernel with no `native_decide` and no external solver trust.
- **Empirical C++ Probes ONLY (NOT Lean-proved; see [`BRIEF.md`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track15_det3_and_truncmul5/BRIEF.md)):**
  - Heuristic/FWHT/simulated-annealing searches found **no** 7-AND circuit for `det₃`, **no** 6-AND circuit for `det₃|_{a+e=1}` or `det₃|_{tr=0}`, and **no** 10-AND bilinear or depth-1 qMC circuit for `TruncMul₅`. These are non-exhaustive heuristic probes and do not constitute lower bounds.
  - Exhaustive C++ algebraic counts (e.g., `det₃` has `539` commuting 2-planes and `0` constant-1 2-planes; `det₃|_{tr=0}` has `8` constant-1 2-planes; `det₃|_{a+e=1}` has `16` constant-1 2-planes) guided proof discovery; only the witnesses and algebraic certificates encoded inside `Track15.lean` are kernel-verified.

---

## Sharpest Remaining Fences

1. **`7 ≤ MC(det₃) ≤ 8` (and `6 ≤ MC(det₃|_{a+e=1}), MC(det₃|_{tr=0}) ≤ 7`):**
   - **Why one-step single-slice Gate-0 elimination stops at 7:** For Orbit 1, `MC(det₃|_{a=0}) = 6` (`mc_det3_rk1_a0_ge_6`, `mc_det3_rk1_a0_le_6`) and `MC(det₃|_{a=1}) ≤ 6` (`mc_det3_rk1_a1_le_6`). Thus any single-slice gate-elimination argument that kills Gate 0 by setting one affine input to a constant hits a ceiling of `6 + 1 = 7` on Orbit 1.
   - Under the currently proved bounds (`Orbits 2 & 3 ∈ [6, 7]`), a hypothetical 7-AND circuit for `det₃` could still have a rank-1, rank-2, or rank-3 first mask. Lifting Orbits 2 and 3 to `≥ 7` and analyzing simultaneous `(a = 0, a = 1)` slice coupling on Orbit 1 is a promising next strategy (though not proved necessary).
2. **`10 ≤ MC(TruncMul₅) ≤ 11` (Conditional on `h4` in `Track15.lean`; Slack-5 Frontier):**
   - Inside standalone `Track15.lean`, `mc_truncMul5_ge_9` and `mc_truncMul_ge_two_mul_sub_one` are unconditional (`9 ≤ MC(TruncMul₅) ≤ 11`), while `mc_truncMul5_ge_10_of_truncMul4` and `mc_truncMul_ge_two_mul_of_truncMul4` are conditional on `h4` (the cross-namespace translation from `Track13.mc_truncMul4_ge_8` was independently verified via stdin and is queued for the combined standalone `truncmul` package).
   - While Yu Yoshimuta showed a 4-output separation (`MC = 6 < qMC = 7`) at slack 2, `d = 5` is the first output dimension permitting a **slack-one** separation (`MC < qMC`, Obuchi's `F₅`: `MC = 6 < qMC = 7`). Note also that `R(TruncMul₅) = 11` (Cenk–Özbudak 2011; Covanov 2019) does NOT yet establish `qMC(TruncMul₅) = 11`, so `(MC, qMC, R) ∈ {(10, 10, 11), (10, 11, 11), (11, 11, 11)}` all remain open; single-output `q₄` correlation thresholds are exceeded at slack 5 (`10 - 5 = 5`), making proposed external Walsh/partition tools (such as the sibling project's `Tower.normal_form` and `Factor.quartet_iff`, not declarations in this repository) or multi-slice coupling natural next directions (without claiming necessity for all proofs).

---

## Related Track 15 Files

- [`RhoFloor/Frontier/Track15.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track15.lean) — Full Lean 4 formalization (`20,481` lines)
- [`sketches/frontier_tracks/track15_det3_and_truncmul5/BRIEF.md`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track15_det3_and_truncmul5/BRIEF.md) — Executive summary, literature attribution, empirical vs. formal separation, and Walls vs. Fences
- [`sketches/frontier_tracks/track15_det3_and_truncmul5/PROOF_DRAFT.md`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track15_det3_and_truncmul5/PROOF_DRAFT.md) — Detailed mathematical proof architecture for Parts I (`det₃`) and II (`TruncMul₅` / `TruncMulₙ`)
