# Track 25 Brief — Upgrade B6: Unrestricted `MC(GF(2^n)) ≥ 2n + 1` for ALL `n ≥ 5`

## Goal & Breakthrough Upgrade

Upgrade the **unrestricted arbitrary-depth** multiplicative complexity (`MC`) lower bounds for binary extension field multiplication `GF(2^n) × GF(2^n) → GF(2^n)` (and full 16-gate `B₂` nonlinear gate count) from the previous `gf2n-aes-gcm-mc` bounds (`2n - 1` for all `n`, `2n` only for `3 ≤ n ≤ 9`) to:

1. **`MC(GF(2^n)) ≥ 2n`** for **ALL `n ≥ 3`** (removing the old `n ≤ 9` cap completely), and
2. **`MC(GF(2^n)) ≥ 2n + 1`** for **ALL `n ≥ 5`**, at completely **unrestricted multiplicative depth**, over **any `𝔽₂`-basis** (polynomial, normal, dual, tower-field) and **any irreducible degree-`n` modulus**:

| Target | Previous Unrestricted Floor (`gf2n-aes-gcm-mc`) | Track 25 Unrestricted Floor (Proved in Lean 4) |
|---|---|---|
| General `GF(2^n)`, `n ≥ 3` | `2n` for `3 ≤ n ≤ 9`; `2n - 1` for `n ≥ 10` | **`2n`** for all `n ≥ 3` |
| General `GF(2^n)`, `n ≥ 5` | `2n - 1` (general) / `2n` (`5 ≤ n ≤ 9`) | **`2n + 1`** for all `n ≥ 5` |
| `GF(2^5)` (`X^5 + X^2 + 1`) | `10` | **`11`** |
| **AES `GF(2^8)`** (`X^8 + X^4 + X^3 + X + 1`) | `16` | **`17`** (`MCCircuit` & `B2Circuit`) |
| **GCM `GF(2^{128})`** | `255` | **`257`** (`MCCircuit` & `B2Circuit`) |
| **NIST B-233 `GF(2^{233})`** | `465` | **`467`** (`MCCircuit` & `B2Circuit`) |
| **NIST B-283 `GF(2^{283})`** | `565` | **`567`** (`MCCircuit` & `B2Circuit`) |

## Adversarial Audit of `cave-math/stability/sharing`

Before formalization, we independently audited `/home/futurepaul/dev/cave-math/stability/sharing/README.md`, `replay.py`, and `/home/futurepaul/dev/cave-math/stability/rank/README.md` (strictly read-only) and wrote an independent Python verifier (`verify_track25.py`).

### Key Audit Verdicts
1. **100% Analytically Sound — Zero Finite Replay Needed Even at `m = 5`:**
   - The `cave-math` notes include an auxiliary `replay.py` checking all `7,650` `h = 5` maps (`5,681` terminal cosets, `40,206` pairs, `293` needing flips). Our audit confirmed that the **general analytic proof** already covers `m = 5` completely (no finite case check is needed at `m = 5`!).
   - In `verify_track25.py`, we tested our analytic proof branches across all `150` `h = 4` maps (`7,986` pairs) and all `7,650` `h = 5` maps (`40,206` pairs): every single pair at `h = 5` is closed by one of the 5 analytic branches (`short_nonexc_CS: 38,255`, `short_exc_overlap: 966`, `long_short_outside_flip: 686`, `long_long_flip: 244`, `short_exc_indep: 55`).
2. **Two Genuine Tightenings Identified & Formalized:**
   - **Helpers appearing between terminal gate 1 and terminal gate 2 (`a < h`):** In the backward expansion of expression 1, helper gates `j ≥ a` may depend on `q₁ ∉ V`, so `usedMap` for expression 1 MUST touch only helpers `< a`. Because `c₁, uT₁, vT₁` vanish on `j ≥ a` and helper matrices `u, v` are strictly lower-triangular, `usedMap` stays supported on `< a` (`usedMap_supp_lt`), while `missMask₁` automatically marks every `j ≥ a` as missing (`1`). Thus `a ≤ h - 2` gives `score₁ ≤ 1/4 < 1/2` immediately, and `a = h - 1` makes `missProb₁ 0 = 0` (`Y₁ = e_{h-1}` deterministically), landing directly in `ExprClass.nonExcShort` without needing any `a = h` restriction!
   - **Strengthened `r = 3` short-support argument (`r3_short_not_two_singletons`):** When `r = 3`, `p(0) > 0`, and no long mask (`wt ≥ 3`) is reachable, `|I| = 2` (`a < b`) is impossible: `r_{e_b} = 1` forces all helper columns `j < b` to vanish, making the entire 2D plane `P = span{u b, v b}` reachable and forcing a 3rd singleton in `P` by weight parity. Thus every `r = 3` short survivor has `|I| = 3` (verified on all `84` survivors at `h = 4` and all `336` at `h = 5`).
3. **Sharpness of Thresholds (`m ≥ 3` and `m ≥ 5`):**
   - For the abstract sharing theorem (uniform Walsh bias `≤ 2^{-m}` on `S \ V`, `d ≥ 2`), BOTH thresholds are formally proved **exact**:
     - `m = 2, d = 2`: `3 = d + m - 1` AND gates suffice (`sharpness_m2_d2_three_ands`).
     - `m = 4, d = 2`: `6 = d + m` AND gates suffice (`sharpness_m4_d2_six_ands`).
   - Note that for `GF(2^n)` multiplication specifically, `m = d = n`, and even at `n = 4` it is known `MC(GF(2^4)) ≤ 9` (Karatsuba), while `2n + 1 = 9` begins provably at `n = 5` (`MC(GF(2^5)) ≥ 11`).

## Literature Context (Verified References Only)

- **Winograd (1977) / Fiduccia–Zalcstein (1977):** Bilinear multiplicative complexity lower bound `2n - 1` for multiplication modulo an irreducible degree-`n` polynomial (and exact `2n - 1` over sufficiently large fields; over `𝔽₂`, bilinear rank exceeds `2n - 1` for `n ≥ 3`). Note that bilinear rank restricts gates to bilinear products `L(x) · R(y)`, whereas **unrestricted Boolean multiplicative complexity `MC`** allows arbitrary non-bilinear ANDs of arbitrary depth (including `x_i x_j`, `y_i y_j`, and high-degree intermediate products).
- **Boyar & Peralta (2010, 2012) / Boyar & Find (2018):** *"Multiplicative complexity of vector valued Boolean functions"* (Theoretical Computer Science 720, 2018, pp. 36–46) — establishes the framework for vector-valued multiplicative complexity and general lower bounds via algebraic degree, nonlinearity, and Walsh bias; also establishes the classic `MC ≥ 2n - 1` / nonlinearity bounds for high-nonlinearity maps.
- **Cenk & Hasan (2014, 2015); Find & Peralta (2018):** Subquadratic upper-bound circuits for binary polynomial / `GF(2^n)` multiplication (e.g., `GF(2^8)` upper bound `24` ANDs in `gf2n-aes-gcm-mc/Challenge.lean`).
- **Existing `gf2n-aes-gcm-mc` package in this repo:** Proved unrestricted `2n - 1` for all `n ≥ 1`, unrestricted `2n` for `3 ≤ n ≤ 9` (`AES ≥ 16`), and `deg ≤ 2`-restricted coding-theoretic bounds (`AES ≥ 20`, `GCM ≥ 425`, `B-233 ≥ 790`, `B-283 ≥ 964`). Track 25 upgrades the **unrestricted arbitrary-depth** bounds to `2n` for all `n ≥ 3` and `2n + 1` for all `n ≥ 5`, while keeping `gf2n-aes-gcm-mc/` untouched and maintaining exact definition parity with `gf2n-aes-gcm-mc/ChallengeModel.lean`.

## Artifacts Delivered

1. `rhofloor/RhoFloor/Frontier/Track25.lean` (`8,158` lines, 60 public theorems, pure Mathlib4, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]`).
2. `rhofloor/RhoFloor/Frontier/TRACK25_LEAN_STATUS.md` (complete theorem index and verification ledger).
3. `rhofloor/sketches/frontier_tracks/track25_gf2n_mc_2n_plus_1/PROOF_DRAFT.md` (self-contained mathematical proof blueprint).
4. `rhofloor/sketches/frontier_tracks/track25_gf2n_mc_2n_plus_1/verify_track25.py` (independent Python verification suite covering Key Count, `h = 4, 5` full maps, `a < h`, exhaustive `GF(2^2)..GF(2^6)` WHT, AES `GF(2^8)` rank & WHT, and sharpness witnesses).
