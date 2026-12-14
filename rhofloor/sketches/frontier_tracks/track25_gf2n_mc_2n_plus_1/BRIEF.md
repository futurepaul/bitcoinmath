# Track 25 Brief — Unrestricted Bias-Sharing Lower Bounds (`MC ≥ d + m + 1` for `m ≥ 5`) & Kernel-Verified `GF(2^n)` Corollaries

## 1. Headline Result — General Unrestricted Non-Quadratic Bias-Sharing Theorem

Track 25 formally proves (in pure Mathlib4 Lean 4, 100% analytic with **zero finite replay** even at `m = 5`) an **unrestricted arbitrary-depth** multiplicative-complexity sharing theorem for **arbitrary (not necessarily quadratic) vector-valued Boolean maps**:

Let `F : {0, 1}^N → {0, 1}^d` (`d ≥ 2`) be **any** Boolean map whose `d` output coordinates are **linearly independent modulo affine functions** (`affSubspace N`, i.e., `dim_𝔽₂((affSubspace N + span(F)) / affSubspace N) = d`), and suppose every word `w ∈ (affSubspace N + span(F)) \ affSubspace N` satisfies the uniform Walsh bias cap `|∑_x (-1)^{w(x)}| ≤ 2^N · 2^{-m}` (`HasBiasBound`). Then every unrestricted arbitrary-depth AND/XOR/1 circuit (`MCCircuit`) — and every full 16-gate `B₂` circuit (`B2Circuit`, counting nonlinear gates) — computing `F` requires:

- **`≥ d + m - 1`** nonlinear gates for all `d ≥ 2, m ≥ 1` (`sharing_program_ge_d_add_m_sub_1`);
- **`≥ d + m`** nonlinear gates for **all `d ≥ 2, m ≥ 3`** (`sharing_program_ge_d_add_m`, `sharing_mcCircuit_ge_d_add_m`, `sharing_b2Circuit_nl_ge_d_add_m`);
- **`≥ d + m + 1`** nonlinear gates for **all `d ≥ 2, m ≥ 5`** (`sharing_program_ge_d_add_m_add_1`, `sharing_mcCircuit_ge_d_add_m_add_1`, `sharing_b2Circuit_nl_ge_d_add_m_add_1`).

Both cutoff thresholds (`m ≥ 3` and `m ≥ 5`) are **formally proved sharp** for the abstract bias-sharing theorem:
- `sharpness_m2_d2_three_ands` (`m = 2, d = 2`): an explicit `3`-AND `MCCircuit 6 2` (`3 = d + m - 1 < d + m`) whose nonzero output combinations have **maximum absolute Walsh bias `≤ 2^{-2}`** (attained, with vanishing Walsh coefficients on inactive variables; non-bent, which suffices for `HasBiasBound`).
- `sharpness_m4_d2_six_ands` (`m = 4, d = 2`): an explicit `6`-AND `MCCircuit 12 2` (`6 = d + m < d + m + 1`) whose nonzero output combinations have **maximum absolute Walsh bias `≤ 2^{-4}`** (attained, with vanishing Walsh coefficients on inactive variables; non-bent).

## 2. Compelling Cryptographic Corollaries — Unrestricted `GF(2^n)` Multiplication

Because every nonzero `𝔽₂`-linear combination of the `n` output bits of multiplication over any finite field `K ≅ GF(2^n)` is a bent quadratic form of polar rank `2n` (`fieldMulQuad_quadRank_eq_two_n`, `fieldMulQuad_walsh_exact`), its normalized Walsh bias is identically `2^{-n}` (`fieldMulBool_walsh_exact`), immediately giving `d = m = n` linear independence modulo affine functions (`fieldMulBool_indep_and_bias`) and upgrading the repo's previous `gf2n-aes-gcm-mc` unrestricted bounds (`2n - 1` for all `n`, `2n` only for `3 ≤ n ≤ 9`) across **any `𝔽₂`-basis** (polynomial, normal, dual, tower-field) and **any irreducible degree-`n` modulus**:

| Target | Previous `gf2n-aes-gcm-mc` Unrestricted Floor | Track 25 Kernel-Verified Unrestricted Floor (`MCCircuit` & `B2Circuit`) |
|---|---|---|
| General `GF(2^n)`, `n ≥ 3` | `2n` (`3 ≤ n ≤ 9`); `2n - 1` (`n ≥ 10`) | **`2n`** for **all `n ≥ 3`** (`n ≤ 9` cap removed) |
| General `GF(2^n)`, `n ≥ 5` | `2n - 1` (general) / `2n` (`5 ≤ n ≤ 9`) | **`2n + 1`** for **all `n ≥ 5`** |
| `GF(2^5)` (`X^5 + X^2 + 1`) | `10` | **`11`** |
| **AES `GF(2^8)`** (`X^8 + X^4 + X^3 + X + 1`) | `16` | **`17`** |
| **GCM `GF(2^{128})`** | `255` | **`257`** |
| **NIST B-233 `GF(2^{233})`** | `465` | **`467`** |
| **NIST B-283 `GF(2^{283})`** | `565` | **`567`** |

## 3. Literature Context & Honest Reconciliation with MF-147 / Mirwald–Schnorr

### Reconciliation with MF-147 and Mirwald–Schnorr (1992)
- **MF-147** (`https://slopdealer.com/research/papers/mf-147/`, Sep 4, 2026; alongside related notes `MF-144`, `MF-145`, `MF-146`) publicly claimed an unrestricted lower bound `MC(GF(2^n)) ≥ ⌈5n/2⌉ - 2` by invoking **Mirwald & Schnorr (1992)**, *"The multiplicative complexity of quadratic Boolean forms"*, Theoretical Computer Science 102(2):307–328 (DOI `10.1016/0304-3975(92)90235-8`), Theorem 4.6 (pp. 323–324).
- Two substantive qualifications prevent treating MF-147 as a settled benchmark without reconciliation:
  1. MF-147's archived evidence bundle contains an unrelated report rather than the cited proof; and
  2. Mirwald–Schnorr Theorem 4.6 appears to assume that eliminating variables from a second residual quadratic form leaves the first quadratic form unchanged — a step that is problematic when the first form has full polar rank `2n` (as every nonzero `GF(2^n)` output functional does).
- **Positioning of Track 25:** Accordingly, we do **not** claim an uncontested new unrestricted `GF(2^n)` world record until MF-147 and Mirwald–Schnorr Theorem 4.6 are reconciled. Instead, Track 25's distinctive strengths are:
  1. **100% kernel-verified in Lean 4** (zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`);
  2. **Completely independent of Mirwald–Schnorr** (using backward expansion + simultaneous flips); and
  3. **Applies to arbitrary non-quadratic Boolean maps** satisfying a uniform Walsh bias cap, not merely quadratic forms!

### Verified Prior Literature (Exact Scopes)
- **Winograd (1979)** (and **Fiduccia–Zalcstein 1977** / **Winograd 1977**): Bilinear multiplicative complexity lower bound `2n - 1` for multiplication modulo an irreducible degree-`n` polynomial, with Winograd (1979) characterizing exact `2n - 1` equality over extension fields. Bilinear complexity restricts gates to bilinear products `L(x) · R(y)`, whereas unrestricted Boolean `MC` permits arbitrary non-bilinear ANDs of arbitrary depth (`x_i x_j`, `y_i y_j`, higher-degree intermediates).
- **Boyar, Peralta & Pochuev (2000)** (*"On the multiplicative complexity of Boolean functions over the basis `(∧, ⊕, 1)`"*, TCS 235(1):43–57): Foundational lower bounds for unrestricted `(∧, ⊕, 1)` multiplicative complexity (degree bound, quadratic functions, symmetric/predicate bounds).
- **Find, Golovnev, Hirsch & Kulikov (2016)** (FOCS 2016, DOI `10.1109/FOCS.2016.19`): Proves a `(3 + 1/86)n - o(n)` **total gate-count** lower bound over the full binary basis `B₂` for an explicit single-output affine disperser (not an `MC` lower bound for `GF(2^n)` multiplication).
- **Boyar & Find (2018)** (*"Multiplicative complexity of vector valued Boolean functions"*, TCS 720:36–46, DOI `10.1016/j.tcs.2018.02.023`): Develops vector-valued `MC` bounds, where its coding-theoretic bounds apply to **restricted** (degree-2 / depth-1 multiplicative) circuits and its general explicit unrestricted lower bound is `2n - 3` for another vector-valued function (establishing the unrestricted `GF(2^n)` field baseline `2n - 1` / `2n` / `2n + 1` requires additional arguments).
- **Cenk & Hasan (2014, 2015)** and **Find & Peralta (2019)** (*"Better circuits for binary polynomial multiplication"*, IEEE Trans. Computers 68(4):624–630, DOI `10.1109/TC.2018.2874662`): Subquadratic upper-bound circuits for binary polynomial / `GF(2^n)` multiplication (e.g., `GF(2^8)` upper bound `24` ANDs in `gf2n-aes-gcm-mc/Challenge.lean`).
- **Obuchi (`quadratic-mc-gap`):** Investigates the multiplicative-complexity gap between restricted quadratic/bilinear constructions and unrestricted Boolean circuits for quadratic systems.
- **Primary Proof Lineage (`cave-math`):** The helper/terminal scan, modified backward expansion, Key Count formula, rank-`≤ 3` classification, and simultaneous-flip pairing argument are credited to the unrefereed `cave-math` notes (`cave-math/stability/rank/README.md` and `cave-math/stability/sharing/README.md`, audited strictly read-only).
- **Existing `gf2n-aes-gcm-mc` package in this repo:** Proved unrestricted `2n - 1` (`n ≥ 1`), unrestricted `2n` (`3 ≤ n ≤ 9`, `AES ≥ 16`), and `deg ≤ 2`-restricted coding bounds (`AES ≥ 20`, `GCM ≥ 425`, `B-233 ≥ 790`, `B-283 ≥ 964`). `gf2n-aes-gcm-mc/` is left untouched; `Track25.lean` Section 1 matches `gf2n-aes-gcm-mc/ChallengeModel.lean` verbatim.

## 4. Adversarial Audit Summary (`verify_track25.py`)

Independent Python verification (`python3 -W error -B verify_track25.py`, exit `0`) verified:
1. **Zero finite replay needed even at `m = 5`:** All `7,650` canonical `h = 5` maps (`5,681` survivors, `40,206` pairs) are closed analytically (`short_nonexc_CS: 38,255`, `short_exc_overlap: 966`, `long_short_outside_flip: 686`, `long_long_flip: 244`, `short_exc_indep: 55`, `long_short_inside_pair: 0`), with structural `is_exc` branching making the `m2 ≤ 53/8` check non-tautological and `audit_long_short_inside_branch()` actively exercising the `L ⊆ U_short` (`|U_short| = 3`) bound (`E_indep = 51/16, E_worst = 6 ≤ 8 - 4 p₁(0) < 8`).
2. **Tightening 1 — Post-first-terminal helpers (`a < h`):** Exhaustive audit over ALL `7,650` canonical `h = 5` maps and all `2,608,650` coset evaluations supported on `< a` (`a ∈ {0, 1, 2, 3, 4}`) confirmed `a ≤ 3` ALWAYS has `score ≤ 1/4 < 1/2` (`0` survivors) and ALL `51` survivors at `a = 4` are deterministically `Y₁ = e_4` (automatically handled as `ExprClass.nonExcShort` in Lean, with zero `a = h` assumption!).
3. **Tightening 2 — Strengthened `r = 3` short-support lemma (`r3_short_not_two_singletons`):** Under `r = 3`, `p(0) > 0`, no reachable long mask, **and combined singleton multiplicity `M₁ ≥ 5` (forced by `score ≥ 1/2`, since `2 M₂ ≤ 4 ⇒ M₂ ≤ 2` and `1 + M₁ + M₂ = 8`)**, `|I| = 2` is impossible; hence every `r = 3` short survivor has `|I| = 3` (verified on all `84` survivors at `h = 4` and all `336` at `h = 5`). Without the `score ≥ 1/2` / `M₁ ≥ 5` hypothesis, `|I| = 2` can occur (e.g., at `h = 5, r = 3, score = 13/32`).

## 5. Deliverables

1. `rhofloor/RhoFloor/Frontier/Track25.lean` (`8,158` lines, 60 public theorems, pure Mathlib4, zero warnings, `[propext, Classical.choice, Quot.sound]`).
2. `rhofloor/RhoFloor/Frontier/TRACK25_LEAN_STATUS.md` (complete 60-theorem index & audit ledger).
3. `rhofloor/sketches/frontier_tracks/track25_gf2n_mc_2n_plus_1/PROOF_DRAFT.md` (self-contained proof matching Lean step-by-step).
4. `rhofloor/sketches/frontier_tracks/track25_gf2n_mc_2n_plus_1/verify_track25.py` (independent Python audit script).
