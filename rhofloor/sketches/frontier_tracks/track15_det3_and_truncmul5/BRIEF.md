# Track 15 (`Track 13B`) Brief — Unrestricted `MC(det₃)` & `MC(TruncMul₅)`

## 1. Executive Summary & Headline Discoveries

Track 15 attacked two open unrestricted Boolean multiplicative complexity (`MC` over `𝔽₂`: arbitrary depth, arbitrary nonlinear gate reuse, free XOR/NOT/constants) targets immediately beyond Track 13's `MC(𝔽₂[t]/(t⁴)) = 8`:

1. **Target A (Primary) — `det₃` (`3×3` Binary Determinant = Permanent over `𝔽₂`, 9 inputs, 1 cubic output):**
   - **Proved unconditionally in pure Lean 4 (`RhoFloor/Frontier/Track15.lean`, zero `sorry`, zero `native_decide`):**
     - **`7 ≤ MC(det₃) ≤ 8`** (`mc_det3_ge_7`, `mc_det3_le_8`) — to the best of our knowledge, a new unrestricted Boolean multiplicative complexity lower bound on a 9-variable cubic benchmark.
     - Complete **`GL₃(𝔽₂) × GL₃(𝔽₂)` linear hyperplane-orbit landscape** (3 nonzero linear-mask orbits, 6 affine hyperplane orbits on `M₃(𝔽₂)`):
       | Orbit | Hyperplane slice | Lean Lower Bound | Lean Upper Bound | Exact Status |
       |---|---|---|---|---|
       | Rank-1 (`a = 0`) | `det3_rk1_a0` | **`≥ 6`** (`mc_det3_rk1_a0_ge_6`) | **`≤ 6`** (`mc_det3_rk1_a0_le_6`) | **Exact `MC = 6`** |
       | Rank-1 (`a = 1`) | `det3_rk1_a1` | `≥ 4` *(independently inferred from derivative ranks; no dedicated Lean theorem in `Track15.lean`)* | **`≤ 6`** (`mc_det3_rk1_a1_le_6`, Schur complement `quad × quad`) | `≤ 6` (heuristic probe suggests `6`) |
       | Rank-2 (`a + e = 1`) | `det3_rk2_a1` | **`≥ 6`** (`mc_det3_rk2_a1_ge_6`) | **`≤ 7`** (`mc_det3_rk2_a1_le_7`, non-bilinear 4-AND cofactors) | **`6 ≤ MC ≤ 7`** |
       | Rank-2 (`a + e = 0`) | `det3_rk2_a0` | — | **`≤ 7`** (`mc_det3_rk2_a0_le_7`) | `≤ 7` |
       | Rank-3 (`tr = 0`, `sl₃(𝔽₂)`) | `det3_rk3_tr0` | **`≥ 6`** (`mc_det3_rk3_tr0_ge_6`) | **`≤ 7`** (`mc_det3_rk3_tr0_le_7`) | **`6 ≤ MC ≤ 7`** |
     - Every Gate-0 affine hyperplane `w · A = c` (`w ≠ 0`) reduces under `GL₃(𝔽₂) × GL₃(𝔽₂)` to one of the 3 canonical mask-rank orbits; choosing one strategic coset per rank (`a = 0`, `a + e = 1`, `tr = 0`) eliminates Gate 0 and lands on an 8-variable cubic slice kernel-proved to require `≥ 6` AND gates, yielding **`MC(det₃) ≥ 7`** unconditionally.

2. **Target B (Secondary) — `TruncMul₅` (`𝔽₂[t]/(t⁵)`, 10 inputs → 5 outputs) & Infinite Family `TruncMulₙ`:**
   - **Proved unconditionally inside standalone `RhoFloor/Frontier/Track15.lean`:**
     - Explicit 11-AND bilinear upper bound **`MC(TruncMul₅) ≤ qMC(TruncMul₅) ≤ R(TruncMul₅) ≤ 11`** (`mc_truncMul5_le_11`).
     - General unrestricted inductive `+2` step **`MC(TruncMul_{n+1}) ≥ MC(TruncMul_n) + 2`** (`mc_truncMul_step`, `n ≥ 1`), an application of unrestricted nonlinear variable-substitution machinery (cf. Yuki Obuchi's substitution lemma, formalized here in general output-retaining form as `circuit_elim_subspace`).
     - Standalone unconditional **`MC(TruncMul₃) ≥ 5`** (`mc_truncMul3_ge_5`), **`MC(TruncMul_n) ≥ 2n - 1`** for all `n ≥ 3` (`mc_truncMul_ge_two_mul_sub_one`), and **`MC(TruncMul₅) ≥ 9`** (`mc_truncMul5_ge_9`).
   - **Proved conditionally on `h4 : ∀ C, C.computes (truncMul 4) → 8 ≤ C.mcSize` inside standalone `Track15.lean`:**
     - `mc_truncMul5_ge_10_of_truncMul4` (`MC(TruncMul₅) ≥ 10`, hence `10 ≤ MC(TruncMul₅) ≤ 11`) and `mc_truncMul_ge_two_mul_of_truncMul4` (`MC(TruncMul_n) ≥ 2n` for all `n ≥ 4`).
     - *Honest formalization boundary:* Because `Track15.lean` stays standalone (zero import of `Track13.lean`), `Track13.mc_truncMul4_ge_8` lives in a separate namespace (`Track13.MCCircuit` + explicit 4-coefficient `truncMul4` vs. `Track15.MCCircuit` + finite-sum `truncMul 4`), so the committed `Track15.lean` file alone exposes the `2n` and `10` bounds conditionally on `h4` (while independent `lake env lean --stdin` review verified that a small model-and-coefficient translation bridge composes them unconditionally; that bridge will be committed in the combined standalone `truncmul` package).

---

## 2. Honest Literature Attribution & Priority Context

- **Multiplicative complexity (`MC`) foundations & low-variable Boolean bounds:**
  - **Schnorr (AAECC-6, 1988; proceedings 1989)** studied multiplicative complexity and the dimension of the dual domain; **Mirwald & Schnorr (FOCS 1987; *Theoretical Computer Science*, 1992)** established the exact polar-rank characterization for quadratic Boolean functions (`MC(f) = rank(M_f) / 2`).
  - **Boyar & Peralta (*TCS*, 2008)** established tight bounds for symmetric Boolean functions; **Boyar & Find (2014)** studied vector-valued Boolean multiplicative complexity; **Boyar, Find, & Peralta (2015/2016)** studied nonlinearity measures; **Turan & Peralta (2015)** determined 4- and 5-variable MC; **Çalık, Turan, & Peralta (2018)** completed the 6-variable Boolean MC census; **Find & Peralta (2018/2019)** studied circuits for binary polynomial multiplication; **Turan & Peralta (2021)** gave upper bounds on cubic Boolean functions; **Gregory Morse (2026, arXiv:2608.30238)** studied the full 7-output 4-term binary polynomial product. Notice `det₃` has `9` variables and degree `3` — well above the `n ≤ 6` census boundary.
  - For algebraic/bilinear background on determinants and tensors, see **Strassen** and **Bürgisser–Clausen–Shokrollahi (1997)**; over characteristic `2`, **Krishna & Makam (2018, arXiv:1801.00496)** explicitly analyze the tensor rank of the `3×3` permanent/determinant (`Cross₃` rank `5` over `𝔽₂`, yielding the `5 + 3 = 8`-AND circuit `mc_det3_le_8`). The Schur-complement identity at `a₀₀ = 1` gives `(e + bd)(i + cg) + (f + cd)(h + bg)` in `6` ANDs over `𝔽₂` (`2 bcdg = 0`).
  - To the best of our knowledge, our Target A results — the machine-checked unrestricted Boolean lower bound **`MC(det₃) ≥ 7`**, the exact 8-variable slice **`MC(det₃|_{a=0}) = 6`**, and the supporting `[6, 7]` bounds on `det3_rk2_a1` and `det3_rk3_tr0` — are new, supported by our five-way **Penultimate-Gate Kernel Dichotomy** (`penultimate_gate_kernel_dichotomy`) and pure-algebra 5-variable `F₀`/`Q₁` refutation.
- **`TruncMulₙ` (`𝔽₂[t]/(tⁿ)`), Bilinear Rank `R` vs. `qMC` vs. `MC`, & Prior Art:**
  - **Winograd** established the classical `2n - 1` bilinear lower bound for multiplication modulo an irreducible polynomial (with **Lempel–Seroussi–Winograd 1983** and **Montgomery 2005** as related background on finite-field and ordinary polynomial multiplication).
  - For the exact bilinear rank **`R_{𝔽₂}(TruncMul₅) = 11`**: the upper bound `≤ 11` is due to **Cenk & Özbudak (2011)** and the matching lower bound `≥ 11` to **Covanov (2019, §7.4)** (also tabulated in **Chengu Wang 2026, arXiv:2603.07280, Table 6**). Our `mc_truncMul5_le_11` independently constructs and formalizes a valid 11-AND separated bilinear circuit.
  - **Critical distinction (`MC ≤ qMC ≤ R = 11`):** Neither `R(TruncMul₅) = 11` nor our heuristic searches prove `qMC(TruncMul₅) = 11` — all three profiles `(MC, qMC, R) ∈ {(10, 10, 11), (10, 11, 11), (11, 11, 11)}` remain consistent with current proofs. Finding a 10-AND unrestricted circuit would separate `MC < R`; separating `MC < qMC` would additionally require proving `qMC(TruncMul₅) ≥ 11`.
  - **Prior art on `MC < qMC` separations:** **Yu Yoshimuta** constructed a **4-output** quadratic map separating `MC = 6 < qMC = 7` at **slack 2** (`four-output-gap`), while **Yuki Obuchi** (*Six AND Gates Beat Seven*, Nov 2026; extended in `small-open-problems`) established `F₅` (`MC = 6 < qMC = 7`) at `d = 5` — the minimum output dimension permitting a **slack-one** separation given rigidity for `d ≤ 4`.
  - **Prior art on the `+2` substitution step:** **Yuki Obuchi's** unrestricted substitution lemma (`vector-matrix-product-and-count` and `matmul-2x2-by-2xc-and-count`) already applies directly to `(aₙ, bₙ)` in `TruncMul_{n+1}` to yield `MC(TruncMul_{n+1}) ≥ MC(TruncMul_n) + 2`. Our formalization proves a stronger output-retaining form (`circuit_elim_subspace`) in Lean 4; the substantive lift from `2n - 1` to `2n` (`n ≥ 4`, to the best of our knowledge a new family application) relies critically on Track 13's exact `MC(TruncMul₄) = 8` base case.

---

## 3. Lean-Proved Theorems vs. C++ Empirical Probes (Strict Separation)

### Machine-Checked in Pure Lean 4 Kernel (`RhoFloor/Frontier/Track15.lean`)
- **Zero executable `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, or `maxHeartbeats` overrides; zero compiler warnings.**
- All 18 headline theorems (plus 5 core lemmas) depend strictly on `[propext, Classical.choice, Quot.sound]` (verified via `lake env lean --stdin` `#print axioms`; verbatim log in `RhoFloor/Frontier/TRACK15_LEAN_STATUS.md`).
- Exact list:
  - Target A (all unconditional): `mc_det3_le_8`, `mc_det3_ge_7`, `mc_det3_rk1_a0_le_6`, `mc_det3_rk1_a0_ge_6`, `mc_det3_rk1_a1_le_6`, `mc_det3_rk2_a0_le_7`, `mc_det3_rk2_a1_le_7`, `mc_det3_rk2_a1_ge_6`, `mc_det3_rk3_tr0_le_7`, `mc_det3_rk3_tr0_ge_6`.
  - Target B (unconditional in `Track15.lean`): `mc_truncMul5_le_11`, `mc_truncMul_step`, `mc_truncMul_ge_of_base`, `mc_truncMul3_ge_5`, `mc_truncMul_ge_two_mul_sub_one`, `mc_truncMul5_ge_9`.
  - Target B (conditional on `h4` in `Track15.lean`; Track 13 bridge verified via stdin and queued for combined package): `mc_truncMul5_ge_10_of_truncMul4`, `mc_truncMul_ge_two_mul_of_truncMul4`.

### C++ Probes & Heuristic Searches (NOT Lean-Proved — Experimental Observations Only)
All C++ probe sources live in `/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track15_det3_and_truncmul5/`:
- **`det3_explore.cpp`, `det3_fwht_hunt.cpp`, `det3_calibrated_hunt.cpp`, `det3_deep_hunt2.cpp`:** Heuristic simulated-annealing / FWHT searches did not locate a 7-AND circuit for `det₃` or 6-AND circuits for `det3_rk2_a1` / `det3_rk3_tr0` (while finding the 6-AND Orbit-1 and 7-AND Orbit-2/3 circuits later formalized in Lean). These are heuristic experimental observations only, NOT lower-bound proofs.
- **`det3_algebra.cpp`:** Computed exact first-derivative polar-rank spectra and 2-plane `D_{h₁} D_{h₂} f ∈ {0, 1}` counts for `det₃` and all 6 affine hyperplane slices (`det3`: `539` zero-planes, `0` constant-1 planes; `det3_rk3_tr0`: `8` constant-1 planes all `(6,6,6)`; `det3_rk2_a1`: `16` constant-1 planes: `4` of type `(4,4,4)` and `12` of type `(4,6,6)`).
- **`truncmul5_probe.cpp`:** Found the explicit 11-AND bilinear circuit formalized in `mc_truncMul5_le_11`; 256-restart heuristic runs at `k = 10` bilinear and `k = 10` depth-1 `qMC` did not find a 10-AND circuit (experimental negative observation only, NOT a proof that `qMC(TruncMul₅) = 11`).

---

## 4. Walls vs. Fences (Sharpest Remaining Frontiers)

1. **Fence #1 — Exact `MC(det₃) ∈ {7, 8}` (and `MC(det₃|_{a+e=1}), MC(det₃|_{tr=0}) ∈ {6, 7}`):**
   - **Why one-step single-slice Gate-0 elimination hits a ceiling at 7:** On Orbit 1, `MC(det₃|_{a=0}) = 6` (`mc_det3_rk1_a0_ge_6`, `mc_det3_rk1_a0_le_6`) and `MC(det₃|_{a=1}) ≤ 6` (`mc_det3_rk1_a1_le_6`). Thus any proof strategy that simply eliminates Gate 0 on a single affine slice cannot exceed `6 + 1 = 7` on Orbit 1.
   - **Current open status:** Under the currently proved bounds (`Orbits 2 & 3 ∈ [6, 7]`), a hypothetical 7-AND circuit for `det₃` could still have a rank-1, rank-2, or rank-3 Gate-0 mask. One promising next strategy for proving `MC(det₃) = 8` (not proved to be the only possible approach) is to lift Orbits 2 and 3 to `≥ 7` and attack the rank-1 Gate-0 case via simultaneous `(a = 0, a = 1)` slice coupling across the remaining 6 gates.

2. **Fence #2 — Exact `MC(TruncMul₅) ∈ {10, 11}` (and `qMC(TruncMul₅) ∈ {10, 11}`):**
   - **What is established:** Standalone `Track15.lean` proves `9 ≤ MC(TruncMul₅) ≤ 11` and `MC(TruncMul_n) ≥ 2n - 1` (`n ≥ 3`), plus conditional `10 ≤ MC(TruncMul₅) ≤ 11` and `MC(TruncMul_n) ≥ 2n` (`n ≥ 4`) given `MC(TruncMul₄) ≥ 8` (with the Track 13 bridge queued for the combined package).
   - **What remains open:** Whether `MC(TruncMul₅) = 10` (which would strictly separate `MC < R = 11`; separating `MC < qMC` additionally requires `qMC = 11`) or `MC(TruncMul₅) = 11`. At 10 gates for 5 outputs (`slack 5`), single-output correlation thresholds on `q₄` alone are exceeded (`k = 4` covers 9-AND circuits); proposed external Walsh/partition tools (such as the sibling Track 3 project's `Tower.normal_form` and `Factor.quartet_iff` — not declarations in this repository) or multi-gate elimination could provide promising next angles, though no single technique is proved necessary.
