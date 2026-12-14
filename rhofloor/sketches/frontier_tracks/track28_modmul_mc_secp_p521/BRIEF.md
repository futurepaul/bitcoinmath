# Track 28 Brief — Unrestricted Modular Multiplication AND Lower Bounds (`NIST P-521 ≥ 1,052` & Bitcoin `secp256k1 ≥ 515`)

## 1. Headline Results (100% Pure-Mathlib4 Lean 4 Kernel Formalization)

Track 28 formalizes **100% inside the Lean 4.36 kernel** (pure Mathlib4 plus Track 28's own pure-Core-Lean certificate modules `Track28.P521Cert` and `Track28.SecpCert`, **zero pre-existing `RhoFloor.*` imports**, zero `sorry`, zero `admit`, zero `native_decide`, zero custom `axiom`, zero `unsafe`/`extern`, zero `maxHeartbeats` overrides; all 854 public declarations depend strictly on `⊆ [propext, Classical.choice, Quot.sound]`) two flagship unrestricted arbitrary-depth multiplicative-complexity (`MC`) lower bounds for **canonical unsigned little-endian modular multiplication** `(x, y) ↦ (x * y) mod p`, valid even for circuits guaranteed correct **only on canonical valid operand pairs `0 ≤ x, y < p`** (hence automatically for total Boolean circuits too), and transferred to **full 16-gate `B₂` circuits** (counting nonlinear AND-type gates):

| Cryptographic Target | Modulus `p` | Promise Domain `P` | Face Dim `D` | Certified Binary Rank `r` | Unrestricted Lower Bound `D + r - 2` (`MCCircuit` & `B₂`) |
|---|---|---|---|---|---|
| **NIST `P-521` Modular Multiplication** | `2^521 - 1` (Mersenne prime `M_521`) | `0 ≤ x, y < 2^521 - 1` | `533` (521 rotated faces) + `534` (1 half face) | **`521`** (full output dim!) | **`1,052` ANDs** (`533 + 521 - 2`) |
| **Bitcoin `secp256k1` Modular Multiplication** | `2^256 - 2^32 - 977` | `0 ≤ x, y < p_secp` | `261` (`w ∈ {255, 254}`, `w + popcount(m) ≥ 261`) | **`256`** (full output dim!) | **`515` ANDs** (`261 + 256 - 2`) |

In addition, Track 28 proves **exact sharpness** (`MC = D + r - 2`, matching lower and upper bounds) of the general promise-domain degree-filtration lower bound for all `D ≥ 2, r ≥ 1` via the explicit benchmark `F(x, y)_j = (∏_{i=0}^{D-2} x_i) ∧ y_j`.

## 2. Mathematical Architecture & Key Innovations

1. **Self-Contained Promise-Domain Degree Filtration (`MC ≥ D + r - 2`):**
   - Unrestricted arbitrary-depth `MCCircuit` (AND/XOR/1 with free affine wiring & constants) and full 16-gate `B2Circuit` with exact pointwise simulation `b2Circuit_to_mcCircuit`.
   - Exact Boyar–Find / Schnorr ANF prefix-gate degree bound (`deg(gate_t) ≤ t + 2` for 0-indexed gate `t`), proved cleanly by peeling the first AND gate and substituting a quadratic form into multilinear monomials (`PolyLe N d`).
   - Direct involution-pairing proof that XORing over any `d`-dimensional coordinate face `F` inside `P` annihilates `PolyLe N (d - 1)`, forcing the face-parity matrix `M` over any family of faces of dimension `≥ D` inside `P` to factor through the final `k - (D - 2)` AND gates.
   - Hence whenever the face-parity rows have `𝔽₂`-rank `r ≥ 1`, unconditionally `k ≥ D + r - 2`.

2. **Zero-Parity Top-Down `D`-Vector Recurrence (Enabling Pure Kernel Verification Without `native_decide`):**
   - Direct evaluation of Euclidean floor sums (`fs`) across all `8,536,064` `(y, bit)` pairs for P-521 or `69,369,344` `(strip, bit)` pairs for secp256k1 (`67,239,680` for `w = 255` + `2,129,664` for `w = 254`) would be prohibitive inside a pure kernel reducer without `native_decide`.
   - We derive and formally prove sound a **unified exact mathematical collapse** (strip partition → threshold-crossing reciprocity with unified upper bound `M` → odd-modulus quotient elimination → reciprocal `D`-vector polynomial recurrence `D_i = D_{i+1} ⊕ rotMod(D_{i+1}, 2^i mod u)`):
     - **For NIST `P-521` `row₀` (`x < 2^519, y < 2^14`):** collapses `wComp` and `wLast` into **one single branch-free `D`-loop** over all `521` bits with **zero `fs` calls** and **zero popcount/parity calls**, evaluating all `8,192` odd `u < 2^14` (expanded to all `16,384` `y < 2^14` by exact Mersenne cyclic bit-rotation) directly by pure kernel `rfl`!
     - **For NIST `P-521` `half` (`x < 2^520, 2^14 ≤ y < 2^15`):** proves every `1 ≤ y < 32768` is coprime to `2^521 - 1` using primality of `521` + `orderOf` (reducing coprimality to just **31** candidate divisors `1042 * k + 1 < 32768`!), proves by `±` pairing modulo `2^521 - 1` that all 521 bits of the half-face row are identical, and certifies bit `0` equals `1` via kernel-verified `fsRaw`!
     - **For Bitcoin `secp256k1` (`w ∈ {255, 254}`, `256` faces of dimension `≥ 261`):** divides out `2^e` (`y = 2^e u`, `u` odd), evaluates all high bits `b > e` via the exact same zero-parity `D`-vector recurrence, evaluates `1 ≤ b ≤ e` via an exact `O(1)` closed-form block-mask parity formula, evaluates bit `0` via `fsRaw`, and checks all `256` face-parity rows and the `256 × 256` `𝔽₂` left-inverse directly by pure kernel `rfl`!

## 3. Attribution & Precedents

- **Track 3 (`cave-math/geometry/product`, commit `1baba66`):** Credited for the computational proof and discovery of the high-degree modular-multiplication faces (`x < 2^519, y < 2^14` + `x < 2^520, 2^14 ≤ y < 2^15` for `P-521 ≥ 1,052`; `w ∈ {255, 254}, y < 1024` for `secp256k1 ≥ 515`), the Mersenne cyclic bit-rotation reduction, the strip-partition / threshold-crossing reciprocity shortcut, and the `±`-pairing coprimality shortcut.
- **Boyar & Find (2018) & Schnorr degree bound:** Boyar & Find, *"Multiplicative Complexity of Vector Valued Boolean Functions"*, TCS 720:36–46, §3.1 Theorem 5 (credited for the repeated-degree `D + r - 2` quotient-rank precedent) and Schnorr's classical ANF prefix-gate degree bound (`deg(gate_t) ≤ t + 2`).
- **Refereed Rank Witnesses (`cave-math/geometry/product/rank_witnesses.json`, commit `7656288`; working snapshot `modmul_1baba66_ranks.json`):** Credited for the compact 243-rotation `1 + X` witness for `P-521` and the `256 × 256` left-inverse witness for `secp256k1`, both independently re-verified 100% inside the Lean 4 kernel from first principles.

## 4. Deliverables

1. `rhofloor/RhoFloor/Frontier/Track28/P521Cert.lean` — pure Core Lean 4 kernel certificate for `NIST P-521`.
2. `rhofloor/RhoFloor/Frontier/Track28/SecpCert.lean` — pure Core Lean 4 kernel certificate for Bitcoin `secp256k1`.
3. `rhofloor/RhoFloor/Frontier/Track28.lean` — pure Mathlib4 formalization of the circuit model, promise-domain `MC ≥ D + r - 2` theorem + sharpness, soundness of all strip/reciprocity/`D`-loop reductions, and headline `NIST P-521 ≥ 1,052` and `secp256k1 ≥ 515` theorems (`MCCircuit` and `B2Circuit`).
4. `rhofloor/RhoFloor/Frontier/TRACK28_LEAN_STATUS.md` — verification ledger and selected/headline public theorem index (59 of 116 main-module declarations, with full 854-declaration audit across all three modules).
5. `rhofloor/sketches/frontier_tracks/track28_modmul_mc_secp_p521/PROOF_DRAFT.md` — full self-contained mathematical proof write-up.
6. `rhofloor/sketches/frontier_tracks/track28_modmul_mc_secp_p521/verify_track28.py` — independent Python verification & cross-check script (`python3 -W error -B`).
