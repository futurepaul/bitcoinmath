# `modmul-mc-secp-p521`: Pure-Kernel Unrestricted `MC(x * y mod (2^521 - 1)) ≥ 1,052` & `MC(x * y mod Secp256k1.p) ≥ 515`, Full 16-Gate `B₂` Transfer, & Exact `D + r - 2` Sharpness

> **Lean Toolchain:** `leanprover/lean4:v4.36.0` · **Mathlib4:** `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
> **Verification Standard:** Self-contained, pure-Mathlib4 / pure-Core-Lean-4 (`module`) package (`Challenge.lean`, `Solution.lean`, `Audit.lean`, `comparator.json`, `formalization.yaml`, plus independent verifier `verify_track28.py`). In `Solution.lean` and `ModMulMC/`, there are **zero `sorry`**, **zero `admit`**, **zero custom `axiom`**, **zero `native_decide`** (**zero `Lean.ofReduceBool`**), **zero `unsafe`/`implemented_by`/`extern`**, and **zero `maxHeartbeats` overrides** (`Challenge.lean` contains only the 18 intentional `sorry` statement stubs verified against `Solution.lean` by `Audit.lean`, with zero `sorry` in definitions). All 18 headline theorems in `Solution.lean` depend strictly on `[propext, Classical.choice, Quot.sound]` and pass `lake build Challenge`, `lake build --wfail ModMulMC Solution Audit`, and `lake env lean -DwarningAsError=true Audit.lean`.
> **Transparent Option & Memory Note:** `set_option maxRecDepth 65536` is used in `ModMulMC/P521Cert.lean`, `ModMulMC/SecpCert.lean`, `ModMulMC/EngineAndSharpness.lean`, `ModMulMC/P521Bounds.lean`, and `ModMulMC/Secp256k1Bounds.lean` so pure-kernel 521-bit and 256-bit arithmetic reduction succeeds directly via `rfl` without `native_decide` (zero `Lean.ofReduceBool`), and `ModMulMC/P521Cert.lean` sets `Elab.async false` to keep peak RSS strictly **`< 1 GiB`** (`P521Cert.lean` peaks at `~711 MiB` under `MemoryMax=8G`, `LEAN_NUM_THREADS=1`). Zero `maxHeartbeats` overrides appear anywhere.
> **Author & Methodology Disclosure:** Formalized by Paul Miller with AI assistance and mechanically verified inside the Lean 4.36.0 kernel (`Audit.lean`). Prior computational and theoretical precedents are credited explicitly below.

---

## Abstract

This standalone pure-Mathlib4 Lean 4 package proves **100% inside the Lean 4.36.0 kernel** — with **no `native_decide`**, **no `Lean.ofReduceBool`**, and **no `maxHeartbeats` overrides** — two flagship unrestricted arbitrary-depth Boolean circuit lower bounds for **two-input unsigned little-endian modular multiplication** $(x, y) \mapsto (x \cdot y) \bmod p$, valid even for circuits guaranteed correct **only on canonical valid operand pairs $0 \le x, y < p$** (and hence automatically for total Boolean circuits on the full hypercube), across both **unrestricted `MCCircuit`** (AND/XOR/1 with arbitrary depth, arbitrary fan-out, and free affine wiring) and **full 16-gate `B₂` circuits** (counting nonlinear AND-type gates):

| Cryptographic Target | Modulus $p$ | Promise Domain $P$ | Min Face Dim $D$ | Certified Binary Rank $r$ | Unrestricted Lower Bound $D + r - 2$ (`MCCircuit` & `B₂`) |
|---|---|---|---|---|---|
| **NIST `P-521` Modular Multiplication** | $2^{521} - 1$ (Mersenne prime $M_{521}$) | $0 \le x, y < 2^{521} - 1$ | $533$ ($521$ rotated faces) & $534$ ($1$ half-face) | **$521$** (full output dim) | **`1,052`** (`533 + 521 - 2`) |
| **Bitcoin `secp256k1` Modular Multiplication** | $2^{256} - 2^{32} - 977$ | $0 \le x, y < p_{\mathrm{secp}}$ | $261$ ($252$ faces at $w = 255$, $4$ at $w = 254$) | **$256$** (full output dim) | **`515`** (`261 + 256 - 2`) |

In addition, the package proves the self-contained **promise-domain ANF degree-filtration engine** (`MC ≥ D + r - 2`), the **exact full 16-gate `B₂` → `MCCircuit` pointwise simulation**, and **exact sharpness** (`MC = D + r - 2`, matching lower and upper bounds) for every $D \ge 2$ and $r \ge 1$ via the explicit benchmark $F(x, y)_j = \bigl(\prod_{i=0}^{D-2} x_i\bigr) \wedge y_j$.

The package exports **18 headline theorems** in [`Solution.lean`](./Solution.lean) against [`Challenge.lean`](./Challenge.lean) across four pillars:

### 1. Full 16-Gate `B₂` Transfer, ANF Degree Filtration (`MC ≥ D + r - 2`), & Exact Sharpness
1. **`b2_to_mc_simulation`:** Every full 16-gate `B2Circuit n m` admits a pointwise-equivalent unrestricted `MCCircuit n m` with `C.mcSize = B.nonlinearGateCount`, where the 16 binary operations of `B₂` are partitioned cleanly into **8 affine operations** (2 constants, 4 unary projections/negations, `XOR`, `XNOR`) and **8 nonlinear AND-type operations** via `isAndTypeB2Op op := isEssentialB2Op op && !isLinearB2Op op`.
2. **`mcProgram_wire_mem_polyLe` & `mcProgram_gate_mem_polyLe`:** Self-contained Boyar–Find / Schnorr ANF prefix-gate degree bound: every wire of a $g$-AND `MCProgram` lies in `PolyLe n (g + 1)`, and 0-indexed gate $t$ lies in `PolyLe n (t + 2)`, proved by peeling the first AND gate and substituting a quadratic into multilinear monomials.
3. **`faceSum_eq_zero_of_mem_polyLe`, `mc_ge_of_face_rowSpan_finrank`, `mc_ge_add_sub_two_of_face_rank`, `mc_ge_of_face_full_span`, `b2_nl_ge_of_face_full_span`:** Direct involution-pairing proof that every $d$-dimensional coordinate face annihilates `PolyLe N (d - 1)`. Consequently, on any promise domain $P$ containing faces of dimension $\ge D$ ($D \ge 2$) whose face-parity rows have $\mathbb{F}_2$-rank $r \ge 1$, every unrestricted `MCCircuit` (and every full-`B₂` circuit) computing the map on $P$ satisfies $\mathrm{MC} \ge D + r - 2$.
4. **`sharpness_degree_filtration_exact`:** For every $D \ge 2$ and $r \ge 1$, `sharpTarget D r` on $(D - 1) + r$ inputs is computed by an explicit `(D + r - 2)`-AND `MCCircuit` and requires at least `D + r - 2` AND gates.

### 2. Flagship Target 1 — Literal NIST `P-521` Modular Multiplication (`MC ≥ 1,052`, `B₂ ≥ 1,052`)
5. **`p521_modMul_mc_ge_1052_on_valid`, `p521_modMul_mc_ge_1052`, `p521_modMul_b2_nl_ge_1052_on_valid`, `p521_modMul_b2_nl_ge_1052`:**
   - **Single-`D`-loop zero-parity collapse (`ModMulMC.Proofs.p521OddU_sound`):** Collapses all `8,192` odd $u < 2^{14}$ (expanded via exact Mersenne cyclic bit-rotation to all `16,384` $y < 2^{14}$, avoiding `8,536,064` direct `(y, bit)` Euclidean floor sums) into a single branch-free `D`-vector loop with zero `fs` calls and zero popcount/parity calls, including the complete 4-term bit-0 derivation
     $$\operatorname{bit}_0 = (D_0 \mathbin{\&} 1) \oplus \operatorname{exBit} \oplus \operatorname{loOdd} \oplus (k \mathbin{\&} 1).$$
   - **Exact quarter-face row & 243-rotation `1 + X` witness (`ModMulMC.Proofs.p521_quarter_faceRow_eq`):** Certifies the exact 521-bit row $r_0$ (Hamming weight `274`) on the 533-dim face $x < 2^{519}, y < 2^{14}$; combining 243 cyclic rotations yields $3 = e_0 + e_1$, generating the 520-dim even-weight subspace.
   - **Order-argument coprimality + `±`-pairing half-face (`ModMulMC.Proofs.p521_coprime_of_lt_32768`, `mersenne_half_all_bits_eq`, `p521_half_faceRow_eq_ones`):** Primality of $521$ forces every prime divisor $q \mid 2^{521} - 1$ to satisfy $1042 \mid q - 1$, reducing coprimality of all $1 \le y < 32{,}768$ to just 31 kernel-checked candidates. `±`-pairing proves all 521 bits of the 534-dim half-face $x < 2^{520}, 2^{14} \le y < 2^{15}$ coincide, and pure-kernel `fsRaw` certifies bit `0` equals `1`, giving the all-ones row $\mathbf{1}$ and full rank `521` (`ModMulMC.Proofs.p521_faces_full_span`).

### 3. Flagship Target 2 — Literal Bitcoin `secp256k1` Modular Multiplication (`MC ≥ 515`, `B₂ ≥ 515`)
6. **`secp256k1_modMul_mc_ge_515_on_valid`, `secp256k1_modMul_mc_ge_515`, `secp256k1_modMul_b2_nl_ge_515_on_valid`, `secp256k1_modMul_b2_nl_ge_515`:**
   - **Unified zero-parity `D`-vector + closed-form low-bit collapse (`ModMulMC.Proofs.secpStripFast_sound`):** Replaces all **`69,369,344`** `(strip, bit)` pairs (`67,239,680` for $w = 255$ plus `2,129,664` for $w = 254$) by factoring $y = 2^e u$ ($u$ odd), evaluating high bits $b > e$ via `evalOddD`, low bits $1 \le b \le e$ via the exact $O(1)$ closed-form `lowBitFromA`, and bit `0` via `fsRaw`.
   - **Kernel-certified `256` faces & `256 × 256` inverse (`ModMulMC.Proofs.secp256k1_faces_full_span`):** Certifies all `1,024` $w = 255$ strips and `256` $w = 254$ strips, all `256` faces ($252$ at $w = 255$, $4$ at $w = 254$, every face satisfying $w + \operatorname{popcount}(m) \ge 261$ and strictly inside $0 \le x, y < p_{\mathrm{secp}}$), and the exact `256 × 256` $\mathbb{F}_2$ left inverse directly inside the pure Lean 4 kernel by `rfl`.

### 4. Unified Master Capstone
7. **`track28_modmul_mc_master`:** Bundles all four valid-pair cryptographic lower bounds (`P-521` `MCCircuit ≥ 1,052`, `P-521` `B₂ NL ≥ 1,052`, `secp256k1` `MCCircuit ≥ 515`, `secp256k1` `B₂ NL ≥ 515`) together with exact `MC = D + r - 2` sharpness for all $D \ge 2, r \ge 1$.

---

## Attribution, Literature Lineage, & Honest Scope Disclosure

| Prior Work / Origin | Contribution Credited | Relationship to `modmul-mc-secp-p521` |
|---|---|---|
| **Track 3** (`cave-math/geometry/product`, commit `1baba66` & durable `rank_witnesses.json` at commit `7656288`) | Originator of the degree-filtration face constructions and computational proof: the 533/534-dim Mersenne faces for NIST `P-521` ($\ge 1{,}052$), the dimension $\ge 261$ ($261$–$264$) $w \in \{255, 254\}$ faces for Bitcoin `secp256k1` ($\ge 515$), Mersenne cyclic bit-rotation, strip-partition / threshold-crossing reciprocity, `±`-pairing coprimality, and the compact 243-rotation `1 + X` and `256 × 256` left-inverse witnesses | Formalized 100% inside the pure Lean 4.36.0 kernel here; Track 28 further derives and proves sound the zero-parity single-`D`-loop recurrence (`evalOddD`, `p521OddU`, `secpStripFast`) so every witness reduces purely via kernel `rfl` without `native_decide` |
| **Joan Boyar & Magnus Gausdal Find** (2018), *Multiplicative Complexity of Vector Valued Boolean Functions*, *Theoretical Computer Science* 720:36–46, §3.1 Theorem 5 ([DOI](https://doi.org/10.1016/j.tcs.2018.02.023)) | Repeated-degree quotient-rank lower-bound precedent $\mathrm{MC}(F) \ge d + r - 2$ for vector-valued Boolean functions | Formalized self-containedly on arbitrary promise domains $P$ via coordinate-face annihilation (`mc_ge_add_sub_two_of_face_rank`), transferred to full 16-gate `B₂` (`b2_nl_ge_of_face_full_span`), and matched with exact sharpness (`sharpness_degree_filtration_exact`) |
| **Claus-Peter Schnorr** (1989), *The Multiplicative Complexity of Boolean Functions*, *AAECC-6*, LNCS 357, pp. 45–58 ([DOI](https://doi.org/10.1007/3-540-51083-4_47)) | Arbitrary-depth Boolean multiplicative-complexity circuit model (`MCCircuit`) and classical ANF prefix-gate degree bound $\deg(\mathrm{gate}_t) \le t + 2$ | Formalized cleanly in `ModMulMC/EngineAndSharpness.lean` (`mcProgram_wire_mem_polyLe`, `mcProgram_gate_mem_polyLe`) |

### Honest Scope & Explicit Boundaries

1. **Two-Input Unsigned Binary Modular Multiplication (NOT Unary `x³ + 7` or ECDLP):**
   - Both cryptographic lower bounds apply specifically to **two-input unsigned little-endian binary modular multiplication** $(x, y) \mapsto (x \cdot y) \bmod p$, valid even when correctness is promised only on canonical valid operand pairs $0 \le x, y < p$ (and hence automatically on the full Boolean hypercube $\{0, 1\}^{2n}$).
   - They are **not** lower bounds for unary curve maps such as $x \mapsto x^3 + 7 \bmod p$, elliptic-curve point addition/doubling, scalar multiplication, or ECDLP / modular inversion.
2. **Exact Full 16-Gate `B₂` Classification:**
   - The 16 binary operations of `B₂` partition into **8 affine operations** (2 constants, 4 unary projections/negations, `XOR`, `XNOR`) and **8 nonlinear AND-type operations**, selected by `isAndTypeB2Op op := isEssentialB2Op op && !isLinearB2Op op`. Note that `!isLinearB2Op` alone also accepts constants and unary operations, so `isEssentialB2Op` is strictly required.
3. **Axiom, `sorry`, & Option Scope:**
   - The zero-`sorry`, zero-`native_decide`, zero-`maxHeartbeats`, and standard-axiom (`[propext, Classical.choice, Quot.sound]`) guarantee applies strictly to `Solution.lean` and all modules under `ModMulMC/`. `Challenge.lean` carries only the 18 intentional `sorry` statement stubs audited against `Solution.lean` by `Audit.lean`, with zero `sorry` in definitions.
   - `set_option maxRecDepth 65536` is used for pure-kernel big-`Nat` reduction without `native_decide` (`Lean.ofReduceBool`), and `ModMulMC/P521Cert.lean` sets `Elab.async false` to maintain `< 1 GiB` peak RSS (`~711 MiB` on `P521Cert.lean`).
4. **Lower Bounds vs. Matching Upper Bounds:**
   - While `sharpness_degree_filtration_exact` proves the general degree-filtration formula $D + r - 2$ is tight across all $D \ge 2, r \ge 1$ (on `sharpTarget D r`), `1,052` and `515` are unconditional **lower bounds** for NIST `P-521` and Bitcoin `secp256k1` modular multiplication, not matching upper bounds.

For the complete mathematical exposition, 4-term P-521 bit-0 derivation, and theorem concordance, see [`PROOF.md`](./PROOF.md).

---

## Package Layout

| File | Role |
|---|---|
| [`Challenge.lean`](./Challenge.lean) | Standalone pure-Mathlib4 statement interface (66 audited definitions/structures/projections and 18 `sorry`-stubbed headline theorems; zero proof hints and zero explicit witnesses leaked) |
| [`Solution.lean`](./Solution.lean) | Comparator solution root exporting complete pure-kernel proofs of all 18 headline theorems from `ModMulMC` with zero `sorry` |
| [`Audit.lean`](./Audit.lean) | `#print axioms` and programmatic `Challenge` vs. `Solution` kernel equality, inductive-constructor, and foundation audit matching `comparator.json` 1-to-1 |
| [`ModMulMC.lean`](./ModMulMC.lean) | Library umbrella re-exporting all six submodules |
| [`ModMulMC/Defs.lean`](./ModMulMC/Defs.lean) | Shared `MCCircuit`, `B2Circuit`, `isAndTypeB2Op`, `PolyLe`, `CoordFace`, `facePoints`, `faceSum`, `faceRow`, `sharpTarget`, `ValidModMulPair`, `modMulBits`, `p521Mod`, `ValidP521Pair`, `p521MulBits`, `secp256k1P`, `ValidSecp256k1Pair`, and `secp256k1MulBits` definitions matching `Challenge.lean` identically |
| [`ModMulMC/P521Cert.lean`](./ModMulMC/P521Cert.lean) | Pure Core Lean 4 (`0` Mathlib imports) kernel `rfl` certificate for NIST `P-521`: all `8,192` odd $u < 2^{14}$ via single-`D`-loop, exact 521-bit row $r_0$, half-face bit `0`, 243-rotation `1 + X` witness, and 31-candidate small-divisor check |
| [`ModMulMC/SecpCert.lean`](./ModMulMC/SecpCert.lean) | Pure Core Lean 4 (`0` Mathlib imports) kernel `rfl` certificate for Bitcoin `secp256k1`: all `1,024` $w = 255$ strips and `256` $w = 254$ strips, all `256` face-parity rows ($D \ge 261$), and the `256 × 256` $\mathbb{F}_2$ left inverse |
| [`ModMulMC/EngineAndSharpness.lean`](./ModMulMC/EngineAndSharpness.lean) | Full-`B₂` pointwise compiler, Boyar–Find / Schnorr ANF degree filtration (`MC ≥ D + r - 2`), exact sharpness (`MC = D + r - 2`), and shared soundness of `fsRaw`, strip partition, threshold-crossing reciprocity, and the zero-parity `D`-vector recurrence (`evalOddD_sound`) |
| [`ModMulMC/P521Bounds.lean`](./ModMulMC/P521Bounds.lean) | Mersenne cyclic bit-rotation, `p521OddU_sound`, `p521_quarter_faceRow_eq`, `p521_coprime_of_lt_32768`, `mersenne_half_all_bits_eq`, `p521_half_faceRow_eq_ones`, `p521_faces_full_span`, and all four NIST `P-521 ≥ 1,052` theorems |
| [`ModMulMC/Secp256k1Bounds.lean`](./ModMulMC/Secp256k1Bounds.lean) | `secpStripFast_sound`, `secp256k1_faces_full_span`, all four Bitcoin `secp256k1 ≥ 515` theorems, and unified capstone `track28_modmul_mc_master` |
| [`verify_track28.py`](./verify_track28.py) | Independent Python cross-check (`python3 -W error -B verify_track28.py`) verifying small literal controls, exhaustive `sharpTarget` `MCCircuit` simulation, full NIST `P-521` certificate, and full Bitcoin `secp256k1` certificate directly against `ModMulMC/P521Cert.lean` and `ModMulMC/SecpCert.lean` |
| [`comparator.json`](./comparator.json) & [`formalization.yaml`](./formalization.yaml) | `lake comparator` config (`enable_nanoda: true`, 66 `definition_names` + 18 `theorem_names` matching `Audit.lean` 1-to-1) and Palomar v0.4 metadata |

---

## Building and Verifying

```bash
# 1. Fetch Mathlib4 cache (optional)
lake exe cache get

# 2. Build Challenge (emits only the 18 intentional sorry stubs on the headline theorems)
LEAN_NUM_THREADS=1 lake build Challenge

# 3. Build ModMulMC, Solution, and Audit with warnings-as-errors (zero warnings; peak RSS < 1 GiB)
LEAN_NUM_THREADS=1 lake build --wfail ModMulMC Solution Audit

# 4. Run Audit.lean directly with warnings-as-errors
LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true Audit.lean

# 5. Run the independent Python verification suite
python3 -W error -B verify_track28.py
```

For Comparator / Nanoda replay (when `comparator` is installed on `PATH`):

```bash
export PATH="$(dirname "$(elan which lean)"):$PATH"
lake comparator
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](./LICENSE)).
