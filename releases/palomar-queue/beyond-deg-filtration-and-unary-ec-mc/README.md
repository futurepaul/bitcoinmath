# `beyond-deg-filtration-and-unary-ec-mc`: Strictly Past Boyar–Find Degree Filtration (`MC, B₂ ≥ D + r - 1`), New Modular Multiplication Records (`NIST P-521 ≥ 1,053`, Bitcoin `secp256k1 ≥ 518`), & Unconditional Unary `secp256k1` / `NIST P-521` Arbitrary-Depth `MC`, `B₂`, and Promise-Masked `MAJ ∘ XOR` Lower Bounds

> **Lean Toolchain:** `leanprover/lean4:v4.36.0` · **Mathlib4:** `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
> **Verification Standard:** Self-contained, pure-Mathlib4 Lean 4 (`module`) package (`Challenge.lean`, `Solution.lean`, `Audit.lean`, `comparator.json`, `formalization.yaml`, plus independent verifier `verify_track38.py`). Across `Solution.lean`, `BeyondDegUnaryEC.lean`, and all 24 library modules under `BeyondDegUnaryEC/`, there are zero incomplete proofs, zero custom foundations, zero kernel-bypass decision tactics, zero heartbeat overrides, and zero linter suppressions (`Challenge.lean` carries strictly the 44 intentional headline theorem stubs audited against `Solution.lean` by `Audit.lean`, with zero incomplete definitions across all 118 audited `definition_names`). Every new Track 38 module, `Challenge.lean`, `Solution.lean`, `Audit.lean`, `BeyondDegUnaryEC.lean`, and `Defs.lean` is strictly `< 4,500` lines with **default recursion depth** (`0` `maxRecDepth` overrides); the 9 embedded Weil / bias-sharing / curve-order prerequisite modules that set `maxRecDepth` are disclosed verbatim per file below (every `.lean` file in the package is strictly `< 5,500` lines, and `27/28` are `< 4,500` lines). All 44 headline theorems in `Solution.lean` depend strictly on `[propext, Classical.choice, Quot.sound]` and pass `lake build Challenge`, `lake build --wfail BeyondDegUnaryEC Solution Audit`, and `lake env lean -DwarningAsError=true Audit.lean`.
> **Author & Methodology Disclosure:** Authored by Paul Miller with AI assistance and mechanically verified in the Lean 4.36.0 kernel (`Audit.lean`). Prior literature and sibling discoveries are credited explicitly below. Prior to independent peer review, new results are stated as *proved and verified here* rather than claimed as peer-reviewed priority results.

---

## Abstract

This standalone pure-Mathlib4 Lean 4 package exports **44 unconditional headline theorems** in [`Solution.lean`](./Solution.lean) against [`Challenge.lean`](./Challenge.lean) (together with **118 audited `definition_names`** matching [`comparator.json`](./comparator.json) 1-to-1) across two major fronts plus a unified zero-hypothesis master capstone:

### 1. Front A1 — Strictly Past Boyar–Find Degree Filtration (`MC, B₂ NL ≥ D + r - 1`, `13` Headline Theorems)
- **Universal Top-Degree `D`-Blade Decomposability (`mcProgram_affine_topDegree_blade`, `mcCircuit_topDegree_blade_det`):** By first-gate peeling induction over `g` (quantifying simultaneously over all input widths `N`), every affine combination of the wires of a `g`-AND `MCProgram` agrees modulo `PolyLe N g` with a single decomposable `(g + 1)`-blade `linProd L`. Consequently, whenever a circuit hits the Boyar–Find degree-filtration bound `C.mcSize = D + m - 2`, kernel extraction isolates a nonzero output combination computed by the first `D - 1` `AND` gates whose `D`-face parities are the `D × D` minors of a `D × N` matrix over $\mathbb{F}_2$ and whose `(D + 1)`-faces vanish.
- **Universal 3-Term Plücker & Hodge-Dual `rank ≤ 2` Obstructions (`plucker_three_term_zero`, `hodge_dual_cross_rank_le_two`, `mc_ge_add_sub_one_of_{plucker,crossDet3}_obstruction`, `b2_nl_ge_add_sub_one_of_{plucker,crossDet3}_obstruction`):** Every `D × N` matrix over $\mathbb{F}_2$ ($D \ge 2$) satisfies the 3-term Plücker identity (`= 0`), and every `(N - 2) × N` matrix over $\mathbb{F}_2$ has complementary `(N - 2) × (N - 2)` minors factoring as $u_i v_j + v_i u_j$ (rank $\le 2$, so every $3 \times 3$ cross-minor has `det3Z2 = 0`). Violating either obstruction for every nonzero output combination $c \in \mathbb{F}_2^m \setminus \{0\}$ eliminates `D + m - 2` and forces **`MC, B₂ NL ≥ D + m - 1`** on arbitrary promise domains $P$.
- **Infinite Sharp Separation Family (`beyondSharpTarget_mc_ge_add_sub_one`):** For **all** $D \ge 2$ and $r \ge 2$, `beyondSharpTarget D r` has algebraic degree $\le D$ (hard-capping Boyar–Find at $D + r - 2$) yet requires **`MC, B₂ NL ≥ D + r - 1`**.
- **Literal Canonical Modular Multiplication Strictly Past Boyar–Find (`modMul_253_{mc,b2_nl}_ge_21_on_valid`, `modMul_509_{mc,b2_nl}_ge_24_on_valid`):** Pure Core Lean `rfl` exterior certificates over canonical valid pairs $0 \le x, y < p$ break the Boyar–Find barrier on literal modular multiplication:
  - $p = 253$ ($n = 8, D = 14, r = 8$): **`MC, B₂ NL ≥ 21`** (strictly past Boyar–Find `20`),
  - $p = 509$ ($n = 9, D = 16, r = 9$): **`MC, B₂ NL ≥ 24`** (strictly past Boyar–Find `23`).

### 2. Front A2 & A3 — New Cryptographic Modular Multiplication Records on Canonical Valid Pairs (`10` Headline Theorems)
- **Literal `NIST P-521` ($p = 2^{521} - 1$) Modular Multiplication (`p521_k15_faces_full_span`, `p521_modMul_{mc,b2_nl}_ge_1053{_on_valid}`):** Quotient-strip reciprocity and $k = 15$ rotated $534$-dimensional quarter faces ($x < 2^{519}$, $y < 2^{15}$), together with a direct pure-Core-Lean `rfl` certification of the explicit circulant inverse word `p521RotInvMask15` modulo $X^{521} - 1$, prove **`MC, B₂ NL ≥ 1,053`** on promised canonical valid pairs $0 \le x, y < 2^{521} - 1$ (and on the total $(521 + 521)$-bit domain), improving the prior `1,052` floor (`modmul-mc-secp-p521`).
- **Literal Bitcoin `secp256k1` ($p = 2^{256} - 2^{32} - 977$) Modular Multiplication (`secp256k1_k12_faces_full_span`, `secp256k1_modMul_{mc,b2_nl}_ge_518{_on_valid}`):** Quotient-strip reciprocity and top-down zero-parity `D`-vector evaluation across $6{,}144$ strips ($k = 12$) certify $256$ valid coordinate faces of dimension $\ge 264$ (`252` at $w = 255$, `4` at $w = 254$) and an exact $256 \times 256$ $\mathbb{F}_2$ left inverse $\mathrm{Inv} \cdot M = I_{256}$, proving **`MC, B₂ NL ≥ 518`** on promised canonical valid pairs $0 \le x, y < p$ (and on the total $(256 + 256)$-bit domain), improving the prior `515` floor (`modmul-mc-secp-p521`) by `+3`.

### 3. Front B — Unconditional Unary Bitcoin `secp256k1` & `NIST P-521` Prime-Field and Elliptic-Curve Floors (`20` Headline Theorems + `1` Master Capstone)
Coupling exact quadratic Gauss sums (`norm_sum_stdAddChar_quadratic_eq_sqrt`), unconditional sharp elliptic Weil bounds (embedded Stepanov–Bombieri–Weil + ECPP `p521_n_prime` + Pocklington `secp256k1_n_prime`), the 2-term rational Lyapunov Riesz–Weil engine ($\lambda_2 = 1323/1000$, $C_{w,2} = 263/200$), the `secp256k1` literal `bit_255` tiny-band bound (`secp_bit255_band_sin_le`: $|\sin(2\pi y / p)| \le 2^{-220}$), and the twin-invariant paired-sine minorant (`paired_sine_minorant`, `paired_sine_master_mc_and_maj`) yields unconditional arbitrary-depth `MCCircuit`, full 16-gate `B2Circuit`, and (promise-masked) `MAJ ∘ XOR` lower bounds:

| Unary Operation (Literal Prime Field / Curve) | Input Domain / Semantics | Bitcoin `secp256k1` | `NIST P-521` | `Solution.lean` Theorem(s) |
| :--- | :--- | :---: | :---: | :--- |
| Modular squaring $x \mapsto \mathrm{LSB}(x^2 \bmod p)$ | Total on `[0, 2²⁵⁵)` / `[0, 2⁵²⁰)` | **`MC, B₂ ≥ 22`** · **`MAJ ∘ XOR ≥ 3.9M`** | **`MC, B₂ ≥ 47`** · **`MAJ ∘ XOR ≥ 1.8 × 10¹⁴`** | `secp256k1_quad_lsb_floors`, `p521_quad_lsb_floors` |
| Modular squaring $x \mapsto \mathrm{MSB}(x^2 \bmod p)$ (`bit_255` / `bit_520`) | Total on `[0, 2²⁵⁵)` / `[0, 2⁵²⁰)` | **`MC, B₂ ≥ 22`** · **`MAJ ∘ XOR ≥ 3.9M`** | **`MC, B₂ ≥ 47`** · **`MAJ ∘ XOR ≥ 1.8 × 10¹⁴`** | `secp256k1_quad_msb_floors`, `p521_quad_msb_floors` |
| Multi-output low bits & canonical full-width squaring $x \mapsto x^2 \bmod p$ | Low `32`/`95` bits total; full width on `0 ≤ x < p` | **`MC, B₂ ≥ 32`** | **`MC, B₂ ≥ 95`** | `secp256k1_quad_low32_and_full_mc_ge_32`, `p521_quad_low95_and_full_mc_ge_95` |
| Bias-sharing multi-output squaring ($m_{\mathrm{bias}} = 3$) | Low `27`/`88` bits total on `[0, 2²⁵⁵)` / `[0, 2⁵²⁰)` | **`MC, B₂ ≥ 30`** | **`MC, B₂ ≥ 91`** | `secp256k1_quad_low27_track25_sharing_ge_30`, `p521_quad_low88_track25_sharing_ge_91` |
| Modular square root $\mathrm{QR}_p$ (`EvenMSB` & `SmallLSB`) | Promise-only on nonzero squares $y < 2^{255}$ / $2^{520}$ | **`MC, B₂ ≥ 21`** · **`MAJ ∘ XOR ≥ 1.9M`** | **`MC, B₂ ≥ 46`** · **`MAJ ∘ XOR ≥ 9 × 10¹³`** | `secp256k1_qr_sqrt_floors`, `p521_qr_sqrt_floors` |
| Forward BIP-340 `lift_x` / `P-521` point decompression (`EvenMSB` & `SmallLSB`) | Promise-only on valid $x < 2^{255}$ / $2^{520}$ with $y \neq 0$ | **`MC, B₂ ≥ 19`** · **`MAJ ∘ XOR ≥ 480K`** | **`MC, B₂ ≥ 44`** · **`MAJ ∘ XOR ≥ 2.2 × 10¹³`** | `secp256k1_forward_lift_x_floors`, `p521_forward_decompress_floors` |

All main Front A and Front B circuit lower bounds are bundled into the single zero-hypothesis conjunction [`BeyondDegUnaryEC.track38_master_capstone`](./Solution.lean).

---

## Literature Positioning & Honest Scope Qualifications

| Prior Work / Source | Contribution Credited | Relationship to `beyond-deg-filtration-and-unary-ec-mc` |
|---|---|---|
| J. Boyar & M. G. Find (2018), *The multiplicative complexity of vector valued Boolean functions*, *Theoretical Computer Science* **720**, pp. 36–46, §3.1 Theorem 5 ([DOI `10.1016/j.tcs.2018.02.023`](https://doi.org/10.1016/j.tcs.2018.02.023)) | ANF degree-filtration method; §3.1 Theorem 5 explicitly proves the `2n - 3` instance (`D = n - 1, r = n`) | Generalized here to promise domains (`MC, B₂ ≥ D + r - 2`) and strictly surpassed (`D + r - 1`) via top-degree `D`-blade Plücker and Hodge-dual `rank ≤ 2` obstructions |
| Sibling exterior-obstruction discovery (`cave-math/geometry/product/README.md`, starting at commit `1baba66`, after `a6ccaa8`) | Top-degree exterior-blade decomposability & Plücker / cross-rank obstructions past degree filtration | Formalized completely from scratch in `BeyondDegreeCore.lean` with first-gate peeling induction, infinite sharp family `beyondSharpTarget`, and canonical valid-pair modular multiplication (`p = 253`, `p = 509`) |
| C. P. Schnorr (1988, 1989); J. Boyar, R. Peralta, & D. Pochuev (2000); J. Boyar & M. G. Find (2015, p. 4 immediately preceding Prop. 1.4) | Linear-subspace collapse for arbitrary-depth multiplicative complexity | Embedded in `CollapseAndMinorants.lean` and combined with paired-sine minorants in `UnaryFieldMC.lean` |
| É. Fouvry & C. Mauduit (1996), *Acta Arith.* **77**, pp. 339–351; *Math. Ann.* **305**, pp. 571–599 | Exponential-sum / Riesz-product framework for digital bits | Upgraded via discrete finite-sum trapezoidal reproduction (`RieszLyapunovEngine.lean`) and 2-term rational Lyapunov bound (`Lyapunov2Term.lean`, $\lambda_2 = 1323/1000$) |
| S. A. Stepanov (1972); E. Bombieri (1973, *Sém. Bourbaki* 430) | Elementary polynomial method for exponential sums on curves | Embedded pure-Mathlib4 unconditional sharp elliptic Weil engine (`WeilCharSumEngine.lean`, `BombieriFence2.lean`, `TraceWeilFence1A/B.lean`) |
| S. Goldwasser & J. Kilian (1986); Ben Carman | Goldwasser–Kilian ECPP certificate & `NIST P-521` group-order primality proof in Lean 4 | Embedded in `ECPP.lean` and `P521.lean` to certify `p521_n_prime` with zero hypotheses |

### Honest Scope & Exact Qualifications

1. **Promise Domains & Explicit Computation Hypotheses:**
   - Front A1/A2/A3 modular multiplication theorems hold on **promised canonical valid pairs** `0 ≤ x, y < p` (`ValidModMulPair`, `ValidP521Pair`, `ValidSecp256k1Pair`), where circuit behavior off the valid-pair domain is completely unconstrained; total-domain variants follow immediately as corollaries.
   - Front B single-bit unary squaring (`secpQuadLSB`, `secpQuadMSB`, `p521QuadLSB`, `p521QuadMSB`) and low-`d` multi-output squaring (`secpQuadLow`, `p521QuadLow`) are stated on the total half-cube input domains `Fin 255 → Bool` ($[0, 2^{255}) \subset [0, p)$) and `Fin 520 → Bool` ($[0, 2^{520}) \subset [0, p)$). Canonical full-width squaring (`secpQuadFull`, `p521QuadFull`) requires correctness only on `bitDecode x < p` ($0 \le x < p$) and is lifted from the half-cube via zero-AND MSB restriction (`restrictLastFalseProj`).
   - Front B `QR_p` modular square root (`secp256k1_qr_sqrt_floors`, `p521_qr_sqrt_floors`) and forward elliptic-curve decompression (`secp256k1_forward_lift_x_floors`, `p521_forward_decompress_floors`) are **promise-only** on inputs $y < 2^m$ (resp. $x < 2^m$) for which a nonzero square root (resp. nonzero $y$-coordinate) exists. For `MAJ ∘ XOR`, every promise theorem uses a **promise-masked real target** (`if promise x then z2SignR (boolToZ2 (target x)) else 0`), so `ComputedByMajOfPolyDeg 1 s` imposes zero constraint on off-promise inputs.
   - Every circuit and `MAJ ∘ XOR` inequality explicitly states its computation or promise-agreement hypothesis.
2. **Exact Proof Mechanics Reflected 1-to-1 (`PROOF.md`):**
   - `mcProgram_affine_topDegree_blade` is proved by **first-gate peeling induction** on `g` quantifying over all input widths `N`.
   - `p521_k15_faces_full_span` proves invertibility of the $521 \times 521$ circulant matrix directly by certifying the **explicit inverse word** `p521RotInvMask15` modulo $X^{521} - 1$ (`combineRot521Tree p521QuarterVal15 p521RotInvMask15 10 0 = 1`); odd Hamming weight (`263`) is necessary but not sufficient for invertibility modulo $X^{521} - 1$.
   - Multi-output unary squaring bounds use the exact block-overshoot identity $Q \cdot 2^d = p + \mathrm{gap}$ (`secp256k1`: $\mathrm{gap} = 977$; `NIST P-521`: $\mathrm{gap} = 1$).
3. **Parseval & Natural-Proofs Boundary:** Single-output arbitrary-depth `MC` lower bounds derived from Walsh flatness / paired-sine minorants are inherently linear ($\Omega(m)$, capped by $m/2$ via Parseval), while yielding exponential lower bounds for depth-2 `MAJ ∘ XOR`.
4. **Finite-Sum Core Proofs vs. Transitive Mathlib Imports:** All Track 38, Riesz–Lyapunov, and 2-term Lyapunov proofs use finite sums directly, while imported Mathlib complex-analysis modules transitively pull standard Mathlib analysis libraries.
5. **Independent Verifier Scope (`verify_track38.py`):** All Front A determinant, strip, face-row, and matrix-inverse recomputations use exact integer arithmetic (`floor_sum` / dyadic recurrence), and all Front B parameter bounds and 13 negative controls use exact `fractions.Fraction` rational arithmetic. The auxiliary `p = 103` small-prime brute-force sanity check uses complex floating-point arithmetic (`1e-8` / `1e-9` tolerance) and is explicitly labeled **numerical** (not exact).

For complete mathematical proofs and the 44-theorem concordance table, see [`PROOF.md`](./PROOF.md).

---

## Package Layout & Complete Per-File `set_option` Inventory

This package contains **28 `.lean` files** (`47,616` total Lean lines). Every new Track 38 file, certificate file, `Challenge.lean`, `Solution.lean`, `Audit.lean`, `BeyondDegUnaryEC.lean`, and `Defs.lean` is strictly `< 4,500` lines with **zero `maxRecDepth` overrides**. Across all 28 `.lean` files, there are **zero heartbeat overrides** and **zero linter suppressions**. The umbrella [`BeyondDegUnaryEC.lean`](./BeyondDegUnaryEC.lean) contains **zero `set_option` directives**.

| File | Lines | `set_option` Directives | Role |
|---|---:|---|---|
| [`Challenge.lean`](./Challenge.lean) | 1,108 | `autoImplicit false`, `relaxedAutoImplicit false`, `exponentiation.threshold 1024` | Standalone pure-Mathlib4 statement interface (118 audited `definition_names`, 0 incomplete definitions, 44 headline theorem stubs, neutral statement-only docstrings) |
| [`Solution.lean`](./Solution.lean) | 698 | `autoImplicit false`, `relaxedAutoImplicit false`, `exponentiation.threshold 1024` | Comparator solution root exporting complete kernel-checked proofs of all 44 headline theorems |
| [`Audit.lean`](./Audit.lean) | 274 | `autoImplicit false`, `relaxedAutoImplicit false` | `#print` foundation dump + programmatic `Challenge` vs. `Solution` kernel equality, inductive-constructor, projection, and foundation audit matching `comparator.json` 1-to-1 |
| [`BeyondDegUnaryEC.lean`](./BeyondDegUnaryEC.lean) | 26 | *(none)* | Pure library umbrella re-exporting all 24 submodules |
| [`BeyondDegUnaryEC/Defs.lean`](./BeyondDegUnaryEC/Defs.lean) | 554 | `autoImplicit false`, `relaxedAutoImplicit false`, `exponentiation.threshold 1024` | All shared public mathematical definitions matching `Challenge.lean` identically (0 internal proof witnesses) |
| [`BeyondDegUnaryEC/ExteriorCert.lean`](./BeyondDegUnaryEC/ExteriorCert.lean) | 213 | `autoImplicit false`, `relaxedAutoImplicit false`, `Elab.async false` | Zero-import pure Core Lean `rfl` exterior cross-face & `3 × 3` determinant certificates (`p = 253`, `p = 509`) |
| [`BeyondDegUnaryEC/BeyondDegreeCore.lean`](./BeyondDegUnaryEC/BeyondDegreeCore.lean) | 3,344 | `autoImplicit false`, `relaxedAutoImplicit false` | Front A1 (`13` theorems): `B₂ → MC` simulation, ANF degree filtration, first-gate peeling top-degree `D`-blade theorem, 3-term Plücker & Hodge-dual `rank ≤ 2` obstructions, infinite sharp family, and `p = 253 / 509` separations |
| [`BeyondDegUnaryEC/StripEngine.lean`](./BeyondDegUnaryEC/StripEngine.lean) | 2,063 | `autoImplicit false`, `relaxedAutoImplicit false` | Shared quotient-strip reciprocity, threshold-crossing bit-parity theorems, and top-down zero-parity `D`-vector evaluator soundness |
| [`BeyondDegUnaryEC/P521Cert15A.lean`](./BeyondDegUnaryEC/P521Cert15A.lean) | 885 | `autoImplicit false`, `relaxedAutoImplicit false`, `Elab.async false` | Zero-import pure Core Lean `rfl` `NIST P-521` `k = 15` quarter-face evaluator, strip checksums, and explicit inverse word `p521RotInvMask15` |
| [`BeyondDegUnaryEC/P521Cert15B.lean`](./BeyondDegUnaryEC/P521Cert15B.lean) | 717 | `autoImplicit false`, `relaxedAutoImplicit false`, `Elab.async false` | Pure Core Lean `rfl` second half of `2^{15}` `NIST P-521` strips & full quarter-face / circulant-inverse certificates |
| [`BeyondDegUnaryEC/P521Record1053.lean`](./BeyondDegUnaryEC/P521Record1053.lean) | 2,238 | `autoImplicit false`, `relaxedAutoImplicit false` | Front A2 (`5` theorems): `NIST P-521` rotated $534$-dim face span and literal `MC, B₂ NL ≥ 1,053` on canonical valid pairs |
| [`BeyondDegUnaryEC/SecpCert12A.lean`](./BeyondDegUnaryEC/SecpCert12A.lean) | 610 | `autoImplicit false`, `relaxedAutoImplicit false`, `Elab.async false` | Zero-import pure Core Lean `rfl` `BinTree`, `secpStripFast12`, and `4,096` ($w = 255$) + `2,048` ($w = 254$) lookup-tree certificates |
| [`BeyondDegUnaryEC/SecpCert12B.lean`](./BeyondDegUnaryEC/SecpCert12B.lean) | 282 | `autoImplicit false`, `relaxedAutoImplicit false`, `Elab.async false` | Pure Core Lean `rfl` `256` certified Bitcoin `secp256k1` `k = 12` faces (`faceMasksTree`, `faceWidthsTree`) and `Inv * M = I_256` inverse certificate |
| [`BeyondDegUnaryEC/SecpRecord518.lean`](./BeyondDegUnaryEC/SecpRecord518.lean) | 1,699 | `autoImplicit false`, `relaxedAutoImplicit false` | Front A3 (`5` theorems): Bitcoin `secp256k1` $256$-face full span and literal `MC, B₂ NL ≥ 518` on canonical valid pairs |
| [`BeyondDegUnaryEC/UnaryFieldMC.lean`](./BeyondDegUnaryEC/UnaryFieldMC.lean) | 4,315 | `autoImplicit false`, `relaxedAutoImplicit false`, `exponentiation.threshold 1024` | Front B (`20` theorems): exact quadratic Gauss sums, 2-term Lyapunov Riesz–Weil transfer, Walsh-twisted quadratic & elliptic sums, `secp256k1` `bit_255` tiny-band bound, paired-sine minorant, and all unary `secp256k1` / `NIST P-521` squaring, `QR_p` sqrt, and forward decompression floors |
| [`BeyondDegUnaryEC/RieszLyapunovEngine.lean`](./BeyondDegUnaryEC/RieszLyapunovEngine.lean) | 2,042 | `autoImplicit false`, `relaxedAutoImplicit false`, `exponentiation.threshold 1024` | Embedded finite-sum discrete trapezoidal reproducing kernel, 1-term Lyapunov subset Riesz bound, and discrete Dirichlet $L^1$ |
| [`BeyondDegUnaryEC/CollapseAndMinorants.lean`](./BeyondDegUnaryEC/CollapseAndMinorants.lean) | 988 | `autoImplicit false`, `relaxedAutoImplicit false`, `exponentiation.threshold 1024` | Embedded arbitrary-depth linear-subspace collapse and weighted-minorant `MC` / `MAJ ∘ XOR` framework |
| [`BeyondDegUnaryEC/Lyapunov2Term.lean`](./BeyondDegUnaryEC/Lyapunov2Term.lean) | 1,325 | `autoImplicit false`, `relaxedAutoImplicit false`, `exponentiation.threshold 1024` | Embedded 2-term rational Lyapunov Riesz–Weil dyadic $L^1$ bound ($\lambda_2 = 1323/1000$, $C_{w,2} = 263/200$) |
| [`BeyondDegUnaryEC/ECPP.lean`](./BeyondDegUnaryEC/ECPP.lean) | 820 | `autoImplicit false`, `relaxedAutoImplicit false` | Embedded Goldwasser–Kilian ECPP verifier (Ben Carman attribution) |
| [`BeyondDegUnaryEC/CurveModel.lean`](./BeyondDegUnaryEC/CurveModel.lean) | 446 | `autoImplicit false`, `relaxedAutoImplicit false`, `maxRecDepth 16384`, `exponentiation.threshold 2048` | Embedded Pocklington `secp256k1_p_prime`, Mathlib Lucas–Lehmer `p521_p_prime`, and short Weierstrass curve / Frobenius-trace model |
| [`BeyondDegUnaryEC/Secp256k1.lean`](./BeyondDegUnaryEC/Secp256k1.lean) | 419 | `autoImplicit false`, `relaxedAutoImplicit false`, `maxRecDepth 16384` | Embedded Pocklington `secp256k1_n_prime` and Jacobian `secp256k1_n • G = 0` certificate |
| [`BeyondDegUnaryEC/P521.lean`](./BeyondDegUnaryEC/P521.lean) | 694 | `autoImplicit false`, `relaxedAutoImplicit false`, `maxRecDepth 65536`, `exponentiation.threshold 2048` | Embedded 27-step ECPP `p521_n_prime` and Jacobian `p521_n • G = 0` certificate |
| [`BeyondDegUnaryEC/WeilCharSumEngine.lean`](./BeyondDegUnaryEC/WeilCharSumEngine.lean) | 5,102 | `autoImplicit false`, `relaxedAutoImplicit false`, `maxRecDepth 65536` | Embedded unconditional Stepanov–Weil character-sum engine |
| [`BeyondDegUnaryEC/BombieriFence2.lean`](./BeyondDegUnaryEC/BombieriFence2.lean) | 4,395 | `autoImplicit false`, `relaxedAutoImplicit false`, `exponentiation.threshold 1024`, `maxRecDepth 65536` | Embedded Bombieri exponential-sum polynomial-method fence |
| [`BeyondDegUnaryEC/TraceWeilFence1A.lean`](./BeyondDegUnaryEC/TraceWeilFence1A.lean) | 2,545 | `autoImplicit false`, `relaxedAutoImplicit false`, `exponentiation.threshold 2048`, `maxRecDepth 65536` | Embedded Frobenius-trace / Weil fence (Part A) |
| [`BeyondDegUnaryEC/TraceWeilFence1B.lean`](./BeyondDegUnaryEC/TraceWeilFence1B.lean) | 3,409 | `autoImplicit false`, `relaxedAutoImplicit false`, `exponentiation.threshold 2048`, `maxRecDepth 65536` | Embedded Frobenius-trace / Weil fence (Part B) exporting sharp elliptic Weil bounds (`≤ 4√p`, `≤ 3√p`) and cofactor-1 point-count theorem |
| [`BeyondDegUnaryEC/BiasSharingExpansion.lean`](./BeyondDegUnaryEC/BiasSharingExpansion.lean) | 4,106 | `autoImplicit false`, `relaxedAutoImplicit false`, `exponentiation.threshold 2048`, `maxRecDepth 65536` | Embedded unrestricted non-quadratic multi-output bias-sharing expansion |
| [`BeyondDegUnaryEC/BiasSharingTheorem.lean`](./BeyondDegUnaryEC/BiasSharingTheorem.lean) | 2,299 | `autoImplicit false`, `relaxedAutoImplicit false`, `exponentiation.threshold 2048`, `maxRecDepth 65536` | Embedded unrestricted non-quadratic multi-output `MC` / `B₂` sharing theorem (`d + m_bias`) |

Additional package files: [`verify_track38.py`](./verify_track38.py) (independent mathematical verification + D.1 package hygiene & README/metadata parity suite), [`comparator.json`](./comparator.json) (`enable_nanoda: true`, 118 `definition_names`, 44 `theorem_names`), [`formalization.yaml`](./formalization.yaml) (Palomar v0.4 metadata), [`PROOF.md`](./PROOF.md), [`lakefile.toml`](./lakefile.toml), [`lean-toolchain`](./lean-toolchain), [`lake-manifest.json`](./lake-manifest.json), and [`LICENSE`](./LICENSE).

---

## Building and Verifying

```bash
# 1. Fetch precompiled Mathlib4 cache (recommended; avoids compiling Mathlib from scratch)
lake exe cache get

# 2. Build Challenge (strictly the 44 intentional headline theorem stubs; 0 in definitions)
LEAN_NUM_THREADS=1 lake build Challenge

# 3. Build BeyondDegUnaryEC, Solution, and Audit with warnings-as-errors (zero warnings)
LEAN_NUM_THREADS=1 lake build --wfail BeyondDegUnaryEC Solution Audit

# 4. Run Audit.lean directly with warnings-as-errors (prints all 44 foundation dumps and Audit OK)
LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true Audit.lean

# 5. Run the independent Python verification & package hygiene suite (zero warnings)
python3 -W error -B verify_track38.py
```

For Comparator / Nanoda replay (when `comparator` is installed on `PATH`):

```bash
export PATH="$(dirname "$(elan which lean)"):$PATH"
lake comparator
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](./LICENSE)).
