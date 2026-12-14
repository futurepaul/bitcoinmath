# Track 38 Brief — Beyond Degree Filtration & Unary Bitcoin `secp256k1` / `NIST P-521` `MC` & Full-`B₂` Lower Bounds (Blueprint B3.1: `Army 1 × Army 2`)

## 1. Mission & Executive Summary

Track 38 advances **Blueprint B3.1 (`Army 1 × Army 2`)** along two complementary, strictly non-natural arbitrary-depth lower-bound fronts for literal Bitcoin `secp256k1` (`p = 2^{256} - 2^{32} - 977`) and literal `NIST P-521` (`p = 2^{521} - 1`) prime-field & elliptic-curve arithmetic, formalized unconditionally inside the pure Lean 4.36 kernel (`[propext, Classical.choice, Quot.sound]` only; zero heavy Era-2 shards, zero custom recursion/heartbeat overrides, every `.lean` file strictly `< 6,000` lines):

### Front A — Strictly Past Boyar–Find (`D + r - 2`) & New Modular Multiplication Records

1. **Universal Structural Beyond-Boyar–Find Obstructions (`MC ≥ D + r - 1` & `B₂ NL ≥ D + r - 1`):**
   - At exact equality `MC = D + r - 2` (Boyar–Find 2018, *TCS* 720:36–46, §3.1 Theorem 5, DOI `10.1016/j.tcs.2018.02.023`, including its explicit `2n - 3` precedent), prefix extraction yields a nonzero output combination `c` computed by a `(D - 1)`-AND circuit whose top-degree `D`-homogeneous part is a **single decomposable `D`-blade** (`D × N` determinant over `𝔽₂`), proved via first-gate peeling induction (`mcProgram_affine_topDegree_blade`).
   - We prove two universal algebraic obstructions to decomposable `D`-blades:
     - **3-Term Plücker Obstruction:** Every `D × N` matrix over `𝔽₂` satisfies the 3-term Plücker identity on any `(D - 2)` common columns + `4` varying columns; any function whose nonzero output combinations violate 3-term Plücker requires `MC ≥ D + r - 1` and `B₂ NL ≥ D + r - 1`.
     - **Hodge-Dual Cross-Matrix `rank ≤ 2` Obstruction (`D = N - 2`):** For any `(N - 2) × N` matrix over `𝔽₂`, the complementary `(N - 2) × (N - 2)` minor matrix has `𝔽₂`-rank `≤ 2`, so every `3 × 3` cross-minor vanishes (`det3Z2 = 0`). Exhibiting a `3 × 3` minor of determinant `1` for every nonzero `c` forces `MC ≥ (N - 2) + r - 1` and `B₂ NL ≥ (N - 2) + r - 1`.
   - **Infinite Sharp Separation Family (`∀ D ≥ 2, r ≥ 2`):** `beyondSharpTarget D r` (`(⋀_{t < D-2} x_t) ∧ (u ·_{GF(2^r)} v)`) has ANF degree `≤ D` (hard-capping Boyar–Find at `D + r - 2`), yet forces `MC, B₂ NL ≥ D + r - 1` for every `D ≥ 2, r ≥ 2`.
   - **Literal Modular Multiplication Strictly Past Boyar–Find (Promised Valid Pairs `0 ≤ x, y < p`):**
     - `p = 253` (`n = 8, D = 14, r = 8`): **`MC, B₂ NL ≥ 21`** (strictly past Boyar–Find `20`, certified across all `255` nonzero `c`).
     - `p = 509` (`n = 9, D = 16, r = 9`): **`MC, B₂ NL ≥ 24`** (strictly past Boyar–Find `23`, certified across all `511` nonzero `c`).

2. **New Unconditional Modular Multiplication Records Strictly Past Track 28 (Promised Canonical Valid Pairs `0 ≤ x, y < p`):**
   - **Literal `NIST P-521` (`p = 2^{521} - 1`):** Pushing `k = 14 → k = 15` (`x < 2^{519}, y < 2^{15}`, `D = 534`, `r = 521`) certifies a single `534`-dim quarter-face parity word `p521QuarterVal15` (weight `263`) whose `521` cyclic bit-rotations are directly certified invertible over `𝔽₂` via the explicit inverse mask `p521RotInvMask15` (`a · a⁻¹ ≡ 1 (mod X^{521} - 1)`), yielding **`MC ≥ 1,053`** and **`B₂ NL ≥ 1,053`** (`+1` past Track 28's `1,052`).
   - **Literal Bitcoin `secp256k1` (`p = 2^{256} - 2^{32} - 977`):** Pushing `k = 10 → k = 12` (`252` faces at `w = 255` + `4` faces at `w = 254`, every face `D ≥ 264`, full `256 × 256` certified `𝔽₂` inverse) yields **`MC ≥ 518`** and **`B₂ NL ≥ 518`** (`+3` past Track 28's `515`).

### Front B — Unconditional Arbitrary-Depth `MC`, Full-`B₂`, & `MAJ ∘ XOR` Lower Bounds for Literal Unary Bitcoin `secp256k1` & `NIST P-521` Operations

Combining Track 34's 2-term Riesz–Weil / Lyapunov engine, pure-Mathlib4 quadratic Gauss sums (`|G| = √p`), Track 18's unconditional Weil exponential sums on literal `secp256k1` and `NIST P-521` curves (`P521UnconditionalWeil`), Track 25's analytic `d + m + 1` bias-sharing theorem, direct affine-independence (`mc_ge_d_of_indep_mod_aff`), and a pointwise `|sin(2πy/p)| ≤ 2^{-220}` tiny-band lemma for literal `bit_255` on `secp256k1`, we prove the first unconditional arbitrary-depth `MC`, full-`B₂`, and `MAJ ∘ XOR` lower bounds for **unary** Bitcoin `secp256k1` and `NIST P-521` field & curve primitives:

| Unary Operation | Target Output(s) | Bitcoin `secp256k1` (`MC` & `B₂`) | Bitcoin `secp256k1` (`MAJ ∘ XOR`) | `NIST P-521` (`MC` & `B₂`) | `NIST P-521` (`MAJ ∘ XOR`) |
| :--- | :--- | :---: | :---: | :---: | :---: |
| Modular squaring `x ↦ x² mod p` | Single-bit LSB (`bit 0`) & literal MSB (`bit 255` / `bit 520`) | `≥ 22` | `≥ 3,900,000` | `≥ 47` | `≥ 1.8 × 10^{14}` |
| Modular squaring `x ↦ x² mod p` | Low `d` bits (`d = 32` / `d = 95`) **and** canonical full-width `0 ≤ x < p` | `≥ 32` | — | `≥ 95` | — |
| Modular squaring `x ↦ x² mod p` | Track 25 bias-sharing beyond output rank (`d = 27 → 30` / `d = 88 → 91`) | `≥ 30` (`d = 27`) | — | `≥ 91` (`d = 88`) | — |
| `QR_p` modular square root (promise-only) | `y ↦ bit_{255/520}(even-√y)` & `y ↦ LSB(small-√y)` | `≥ 21` | `≥ 1,900,000` | `≥ 46` | `≥ 9.0 × 10^{13}` |
| Forward BIP-340 `lift_x` / `P-521` decompression (promise-only) | `x ↦ bit_{255/520}(y_even(x))` & `x ↦ LSB(y_small(x))` | `≥ 19` | `≥ 480,000` | `≥ 44` | `≥ 2.2 × 10^{13}` |

## 2. Architecture & File Layout

All Lean modules live under `rhofloor/RhoFloor/Frontier/Track38/` plus the thin umbrella module `rhofloor/RhoFloor/Frontier/Track38.lean`:

- `Track38/ExteriorCert.lean`: `0`-import pure-kernel `rfl` certificate for `p = 253` and `p = 509` cross-matrices and rank-3 minor witnesses.
- `Track38/P521Cert15A.lean`, `Track38/P521Cert15B.lean`: Pure-kernel `rfl` certificate for `NIST P-521` `k = 15` (`p521QuarterVal15`, weight `263`, and certified circulant inverse `p521RotInvMask15`; Part A is `0`-import, Part B imports only `P521Cert15A`).
- `Track38/SecpCert12A.lean`, `Track38/SecpCert12B.lean`: Pure-kernel `rfl` certificate for Bitcoin `secp256k1` `k = 12` (`6,144` strips, `256` faces of `D ≥ 264`, and `256 × 256` `𝔽₂` left inverse; Part A is `0`-import, Part B imports only `SecpCert12A`).
- `Track38/BeyondDegreeCore.lean`: `MCCircuit`, `B2Circuit`, `D + r - 2` filtration, universal `D`-blade decomposability, 3-term Plücker, Hodge-dual cross-matrix `rank ≤ 2`, infinite `beyondSharpTarget` separation (`∀ D ≥ 2, r ≥ 2`), and literal `p = 253` (`≥ 21`) & `p = 509` (`≥ 24`) theorems.
- `Track38/StripEngine.lean`: Shared `rectFace` projection, Euclidean floor-sum reciprocity, `buildA`/`suffXor`/`prefXor`/`oddMaskRev`, and exact zero-parity top-down `D`-vector recurrence (`evalOddD12_sound`).
- `Track38/P521Record1053.lean`: Unconditional proof of `MC, B₂ NL ≥ 1,053` for literal `NIST P-521` modular multiplication on `0 ≤ x, y < 2^{521} - 1`.
- `Track38/SecpRecord518.lean`: Unconditional proof of `MC, B₂ NL ≥ 518` for literal Bitcoin `secp256k1` modular multiplication on `0 ≤ x, y < 2^{256} - 2^{32} - 977`.
- `Track38/UnaryFieldMC.lean`: Pure-Mathlib4 quadratic Gauss sum, Track 34 Riesz–Weil + Track 18 Weil bridge, tiny-band `bit_255` bound, direct affine-independence + Track 25 bias-sharing, and all Front B unary `secp256k1` & `NIST P-521` flagships.
- `Track38.lean`: Public umbrella module + `track38_master_capstone`.

## 3. Scope Boundaries & Attribution

- **Exact scope:** Front A modular multiplication bounds hold on the **promised canonical valid operand domain** `0 ≤ x, y < p` (hence automatically for any total circuit agreeing on valid inputs). Front B unary bounds hold for all unrestricted arbitrary-depth `MCCircuit` and full 16-gate `B2Circuit` models (and `MAJ ∘ XOR` depth-2 unweighted majority-of-parities circuits) on the stated input domains (`[0, 2^{255})` / `[0, 2^{520})` total for single-bit & low-`d` squaring, **promise-only** on nonzero `QR_p` / valid curve `x`-coordinates for `MC`, `B₂`, and promise-masked `MAJ ∘ XOR` on square root & elliptic decompression, and **all canonical inputs `0 ≤ x < p`** for full-width squaring via 0-AND last-bit restriction).
- **Non-claims:** Track 38 does not prove super-linear (`ω(n)`) unrestricted circuit lower bounds; all bounds are explicit constant-factor or `Θ(n)` / `Ω(n)` arbitrary-depth lower bounds (up to `1,053` AND gates on `P-521`, `518` on `secp256k1`, and `95` / `32` for unary squaring) together with super-polynomial/exponential `MAJ ∘ XOR` thresholds (`≥ 1.8 × 10^{14}` on `P-521`).
- **Attribution:** Boyar–Find (2018, *TCS* 720:36–46, §3.1 Theorem 5, DOI `10.1016/j.tcs.2018.02.023`) for the `D + r - 2` repeated-degree quotient-rank bound and explicit `2n - 3` precedent; sibling exterior-obstruction discovery in `cave-math/geometry/product/README.md` starting at commit `1baba66` (after `a6ccaa8`); Track 28 for the prior `1,052`/`515` strip-reciprocity baseline; and Track 18 (`P521UnconditionalWeil`), Track 25, Track 33 (`Track33Core`), and Track 34 for the Weil exponential sum, analytic bias-sharing, and 2-term Riesz–Weil infrastructure.
