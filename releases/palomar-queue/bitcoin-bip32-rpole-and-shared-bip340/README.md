# `bitcoin-bip32-rpole-and-shared-bip340`: Unconditional `r`-Pole Genus-1 Lang-Twisted Sharp Weil Bounds, 24 Multi-Child BIP-32 / MuSig2 XOR-Parity Floor Tuples, `libsecp256k1` Projective/Jacobian Genus-0 Jacobi Floors, and 2-Party Additively Shared BIP-340 Public-Key ECDLP (`secp256k1` & `NIST P-521`)

> **Lean Toolchain:** `leanprover/lean4:v4.36.0` · **Mathlib4:** `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
> **Verification Standard:** Self-contained, pure-Mathlib4 Lean 4 (`module`) package (`Challenge.lean`, `Solution.lean`, `Audit.lean`, `comparator.json`, `formalization.yaml`, plus independent stdlib verifiers `verify_track27.py` and `verify_track32.py`). Every `.lean` source file is strictly under `9,000` lines, and all three new flagship modules (`ProjectiveJacobiAndSharedBIP340.lean`, `RPoleLangWeil.lean`, `MultiChildBIP32Floors.lean`) are strictly under `4,500` lines with **zero** `maxRecDepth`, **zero** `maxHeartbeats`, and **zero** forbidden tokens.
> **Scoped Axiom & `sorry` Guarantee:** Across `Solution.lean`, `BitcoinBIP32RPole.lean`, and `BitcoinBIP32RPole/`: zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `unsafe`, zero `maxHeartbeats`, and zero `RhoFloor` imports. `Challenge.lean` carries ONLY the 31 intentional headline theorem `sorry` stubs verified against `Solution.lean` by `Audit.lean`, with zero `sorry` in definitions or model theorems and zero proof-witness leaks. All 31 headline theorems in `Solution.lean` depend strictly on `[propext, Classical.choice, Quot.sound]`.
> **Attribution:** Authored by Paul Miller with AI assistance and mechanically verified in the Lean 4.36.0 kernel (`Audit.lean`), incorporating Ben Carman's self-contained Goldwasser–Kilian ECPP verifier (`BitcoinBIP32RPole/ECPP.lean`) and 27-step unconditional `NIST P-521` group-order primality certificate (`BitcoinBIP32RPole/P521.lean`). Prior to external peer review, new results are stated as *proved and verified here* rather than claimed as peer-reviewed priority results.

---

## Abstract

This standalone pure-Mathlib4 package — **Bitcoin Cryptography Flagship #2** — exports **31 unconditional, zero-hypothesis headline theorems** in [`Solution.lean`](./Solution.lean) against [`Challenge.lean`](./Challenge.lean) across two major Bitcoin-cryptography formalizations (with **ZERO genus-4 `G4` hypotheses** and **ZERO étale cohomology**):

### Part I — `libsecp256k1` Projective/Jacobian Genus-0 Jacobi Floors, 2-Party Additively Shared BIP-340 ECDLP, & Public-Key BIP-32 / MuSig2 / FROST / Adaptor Transport (16 Headline Theorems)

1. **`libsecp256k1` Projective `(X : Z)` & Jacobian `(X : Y : Z)` Point-Validation Floors via Elementary Genus-0 Jacobi Sums ONLY (`norm_mulChar_cubic_quadChar_sum_le`, `cubic_quadChar_proj_and_jac_hasOpNormLe`, `secp256k1_seven_not_cube`, `secp256k1_mulChar_jacobi_vanishing_and_bound`, `secp256k1_projective_valid_floors`, `secp256k1_jacobian_valid_floors`):**
   - Uses **ONLY elementary Gauss/Jacobi sums** (ZERO Stepanov, ZERO Weil, ZERO `G4`!).
   - Kernel-verifies $7^{(p-1)/3} \not\equiv 1 \pmod p$ (`secp256k1_seven_not_cube`), so $x^3 + 7 \neq 0$ everywhere on $\mathbb{F}_p$, making projective validity $(X, Z) \mapsto \mathrm{isValidSecpX}(X / Z)$ and Jacobian validity $(X, Z) \mapsto \mathrm{isValidSecpX}(X / Z^2)$ **exact unweighted $\pm 1$ matrices**.
   - Proves exact vanishing whenever $\chi(\beta) \neq 1$ (covering $2/3$ of the $p - 1$ characters by cyclicity) and uniform 3-Jacobi-sum collapse $|\widehat{f}(\chi)| \le 3\sqrt{p}$ for ALL $p - 1$ characters, yielding `HasOpNormLe ≤ 3√p` (projective) and `≤ 3√2 √p` (Jacobian):
     - **Projective `X / Z`:** exponential `signRank > 2^{126}` and linear `UPP ≥ 127` on `(ZMod p)ˣ`; on `Cube 255`: exponential `signRank > 2^{125}`, linear `UPP ≥ 126`, exponential `THR_W ∘ RealLTF > 2^{118}` and `MAJ_s ∘ RealLTF / evalLTF > 2^{118}` (510-bit), and concrete unrestricted **`THR_s ∘ THR ≥ 57`**.
     - **Jacobian `X / Z²`:** exponential `signRank > 2^{125}` and linear `UPP ≥ 126` on `(ZMod p)ˣ`; on `Cube 255`: exponential `signRank > 2^{124}`, linear `UPP ≥ 125`, exponential `THR_W ∘ RealLTF > 2^{118}` and `MAJ_s ∘ RealLTF / evalLTF > 2^{118}` (510-bit), and concrete unrestricted **`THR_s ∘ THR ≥ 57`**.

2. **2-Party Additively Shared BIP-340 Public-Key ECDLP (`x(k • G) = u + v mod p`, ZERO `G4`!) across EVERY Total Boolean Completion (`secp256k1_shared_bip340_lsb_floors`, `secp256k1_shared_bip340_msb_floors`, `p521_shared_bip340_lsb_floors`, `p521_shared_bip340_msb_floors`):**
   - For **every** total Boolean function $F$ agreeing with `lsb(k)` or the upper-half predicate `msb(k) := decide (n < 2 * k.val)` ($2k > n$) on canonical even-$y$ points $x(k \cdot G) = u + v \bmod p$ (and completely unconstrained on non-curve pairs $u + v$!):
     - **Literal Bitcoin `secp256k1` (`lsb(k)` & upper-half `2k > n`):** exponential `signRank > 2^{123}` (`log₂ > 123.41`, `≈ 123.417`) and linear `UPP ≥ 124` on `ZMod p`; on `Cube 255`: exponential `signRank > 2^{122}` (`log₂ > 122.41`), linear `UPP ≥ 123`, exponential `THR_W ∘ RealLTF > 3 · 2^{115}` (`> 2^{116}`) and `MAJ_s ∘ RealLTF / evalLTF > 3 · 2^{115}` (510-bit), and concrete unrestricted **`THR_s ∘ THR ≥ 57`**.
     - **Literal `NIST P-521` (`lsb(k)` & upper-half `2k > n`, ECPP-verified `p521_n_prime`):** exponential `signRank > 2^{255}` (`log₂ > 255.91`, `≈ 255.917`) and linear `UPP ≥ 256` on `ZMod p521_p`; on `Cube 520`: exponential `signRank > 2^{254}` (`log₂ > 254.91`), linear `UPP ≥ 255`, exponential `THR_W ∘ RealLTF > 2^{248}` and `MAJ_s ∘ RealLTF / evalLTF > 2^{248}` (1040-bit), and concrete unrestricted **`THR_s ∘ THR ≥ 102`**.

3. **Universal Bijection Transport & Public-Key BIP-32 `xpub`, MuSig2 (BIP-327), FROST, & Schnorr Adaptor Corollaries (`bijection_transport_opNorm`, `bijection_transport_floors`, `secp256k1_bip32_xpub_unconditional_floors`, `secp256k1_musig2_frost_adaptor_floors`, `secp256k1_schnorr_adaptor_floors`, `p521_bip32_xpub_and_musig2_unconditional_floors`):**
   - Exact preservation of `HasOpNormLe`, `signRank`, `UPPProtocol.depth`, `ThrOfLTF.weightSum`, `MajOfLTF`, and `RealThrOfLTF` under arbitrary input bijections, transported onto literal curve-group inputs `secp256k1_affCurve.Point` and `p521_affCurve.Point` (including `∞ = 0 • G` with coordinate projections totalized to `0`):
     - **`secp256k1` BIP-32 `xpub` & fixed-coefficient MuSig2/FROST (`∀ c₁ ≠ 0, c₂ ≠ 0, Q₀`):** `y_parity` (`2^{124}` / `125` full; `2^{123}` / `124` / `2^{117}` / **`57` gates** restricted); `LSB(x)` (`2^{125}` / `126` full; `2^{124}` / `125` / `2^{117}` / **`57` gates** restricted); Schnorr adaptor / Lightning PTLC `R' = R + T` (`2^{124}/125`, `2^{125}/126` full).
     - **`NIST P-521` BIP-32 `xpub` & MuSig2/FROST/adaptor:** BIP-32 `xpub` full `2^{257}` / `258`, restricted `2^{256}`, `THR_W > 2^{248}` / `9·2^{246}`, **`102` / `103` gates** (`y_parity` / `LSB(x)`); MuSig2/FROST/adaptor full-domain `2^{257}` / `258` on `E × E`.

### Part II — Unconditional `r`-Pole Genus-1 Lang-Twisted Sharp Weil Bounds & 24 Zero-Hypothesis Multi-Child BIP-32 / MuSig2 Floor Tuples (15 Headline Theorems)

4. **Unconditional `r`-Pole Genus-1 Lang-Twisted Sharp Weil Bounds (`elliptic_rPole_lang_expSum_sharp_weil_normalized`, `elliptic_rPole_lang_expSum_sharp_weil`, `cofactor_one_rPole_E1_sharp_weil`, `secp256k1_rPole_E1_sharp_weil`, `p521_rPole_E1_sharp_weil`, `cofactor_one_hasRPoleCoordBound`):**
   - Extends Bombieri–Stepanov on the **same genus-1 elliptic curve $E$** from 1 pole at $\infty$ to **$r$ pairwise distinct rational poles** $\{-S_1, \dots, -S_r\}$ via translation automorphisms `τField`, algebraic shift-invariance (`quotTrace_X` / `quotTrace_Y`), Fence 1 monic perturbation (`ord ≥ d₀ + 1`, degree bound $|R| \le 4 m_y + 3 m_x$), Fence 2 Lang–Artin–Schreier cover (`Frob_p - id`, additive Hilbert 90 trace-1 $\theta$, even extensions $m = 2k$), and root-descent to all $m \ge 1$; for every coefficient tuple with **at least one active pole** ($\exists j,\, \xi_j \neq 0 \lor \eta_j \neq 0$):
     - Active-pole exclusion: $\|S_r\| \le (4 m_y + 3 m_x)\sqrt{p}$ (and all-$m \ge 1$ normalized $\|S_m\| \le (4 m_y + 3 m_x) p^{m/2}$).
     - All-$r$ shift exclusion: $\|S_r\| \le (4 m_y + 3 m_x)\sqrt{p} + (r - m_y - m_x)$, hence $\le 4r\sqrt{p}$ (general) and $\le 3r\sqrt{p}$ ($x$-only), unconditionally instantiated on literal **`secp256k1`** and literal **`NIST P-521`**.

5. **Quantitative Multi-Child BIP-32 XOR-Bias, Smooth Correlation Ceilings, All 24 Concrete Floor Tuples, & Public-Key Transport (`multichild_sineProd_fourier_le`, `multichild_raw_xor_fourier_and_opNorm`, `secp256k1_and_p521_multichild_independence`, `secp256k1_multichild_bip32_yParity_floors`, `secp256k1_multichild_bip32_xLsb_floors`, `p521_multichild_bip32_yParity_floors`, `p521_multichild_bip32_xLsb_floors`, `cofactor_one_multichild_xpub_and_musig2_transport`, `secp256k1_and_p521_multichild_xpub_and_musig2_floors`):**
   - Smooth product-sine spectrum $\le C_{\text{pole}} r \sqrt{p}$ (generic covers both $y$ with $4r\sqrt{p}$ and $x$ with $3r\sqrt{p}$; literal flagship exports $y$ plus raw unweighted $\pm 1$ `HasOpNormLe` for both $y$ and $x$), and explicit pairwise ($r = 2$) smooth `y`-correlation ceilings **`< 2^{-124}`** ($\le 2^{-124.99}$) on literal `secp256k1` and **`< 2^{-257}`** ($\le 2^{-257.49}$) on literal `NIST P-521`.
   - **All 24 concrete zero-hypothesis multi-child BIP-32 XOR-parity floor tuples (`r ∈ {2, 3, 4, 8, 16, 32}`):**

| Curve | Coordinate | Children `r` | Full `signRank >` (exp) | Full `UPP ≥` (lin) | Cube `signRank >` (exp) | Cube `UPP ≥` (lin) | `THR_W, MAJ >` (exp) | `THR_s ∘ THR ≥` (concrete) |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `secp256k1` | `y_parity` (`C=4`) | `2` | `2^{122}` | `123` | `2^{121}` | `122` | `2^{115}` | `56` |
| `secp256k1` | `y_parity` (`C=4`) | `3` | `2^{121}` | `122` | `2^{120}` | `121` | `2^{114}` | `56` |
| `secp256k1` | `y_parity` (`C=4`) | `4` | `2^{120}` | `121` | `2^{119}` | `120` | `2^{113}` | `56` |
| `secp256k1` | `y_parity` (`C=4`) | `8` | `2^{115}` | `116` | `2^{114}` | `115` | `2^{109}` | `54` |
| `secp256k1` | `y_parity` (`C=4`) | `16` | `2^{106}` | `107` | `2^{105}` | `106` | `2^{103}` | `52` |
| `secp256k1` | `y_parity` (`C=4`) | `32` | `2^{89}` | `90` | `2^{88}` | `89` | `2^{92}` | `47` |
| `secp256k1` | `LSB(x)` (`C=3`) | `2` | `2^{123}` | `124` | `2^{122}` | `123` | `2^{116}` | `57` |
| `secp256k1` | `LSB(x)` (`C=3`) | `3` | `2^{121}` | `122` | `2^{120}` | `121` | `2^{115}` | `56` |
| `secp256k1` | `LSB(x)` (`C=3`) | `4` | `2^{120}` | `121` | `2^{119}` | `120` | `2^{113}` | `56` |
| `secp256k1` | `LSB(x)` (`C=3`) | `8` | `2^{116}` | `117` | `2^{115}` | `116` | `2^{110}` | `54` |
| `secp256k1` | `LSB(x)` (`C=3`) | `16` | `2^{107}` | `108` | `2^{106}` | `107` | `2^{104}` | `52` |
| `secp256k1` | `LSB(x)` (`C=3`) | `32` | `2^{90}` | `91` | `2^{89}` | `90` | `2^{92}` | `47` |
| `NIST P-521` | `y_parity` (`C=4`) | `2` | `2^{255}` | `256` | `2^{254}` | `255` | `2^{247}` | `102` |
| `NIST P-521` | `y_parity` (`C=4`) | `3` | `2^{253}` | `254` | `2^{252}` | `253` | `2^{246}` | `102` |
| `NIST P-521` | `y_parity` (`C=4`) | `4` | `2^{252}` | `253` | `2^{251}` | `252` | `2^{245}` | `101` |
| `NIST P-521` | `y_parity` (`C=4`) | `8` | `2^{248}` | `249` | `2^{247}` | `248` | `2^{241}` | `100` |
| `NIST P-521` | `y_parity` (`C=4`) | `16` | `2^{239}` | `240` | `2^{238}` | `239` | `2^{235}` | `98` |
| `NIST P-521` | `y_parity` (`C=4`) | `32` | `2^{222}` | `223` | `2^{221}` | `222` | `2^{223}` | `94` |
| `NIST P-521` | `LSB(x)` (`C=3`) | `2` | `2^{255}` | `256` | `2^{254}` | `255` | `2^{247}` | `102` |
| `NIST P-521` | `LSB(x)` (`C=3`) | `3` | `2^{254}` | `255` | `2^{253}` | `254` | `2^{246}` | `102` |
| `NIST P-521` | `LSB(x)` (`C=3`) | `4` | `2^{253}` | `254` | `2^{252}` | `253` | `2^{245}` | `101` |
| `NIST P-521` | `LSB(x)` (`C=3`) | `8` | `2^{248}` | `249` | `2^{247}` | `248` | `2^{241}` | `100` |
| `NIST P-521` | `LSB(x)` (`C=3`) | `16` | `2^{239}` | `240` | `2^{238}` | `239` | `2^{235}` | `98` |
| `NIST P-521` | `LSB(x)` (`C=3`) | `32` | `2^{222}` | `223` | `2^{221}` | `222` | `2^{223}` | `94` |

   - **Generic 7-component & literal `r = 2` public-key transport:** `cofactor_one_multichild_xpub_and_musig2_transport` transports all 7 components of any `MultiChildConcreteFloors` tuple verbatim onto public-key `xpub` and fixed-coefficient MuSig2/FROST multi-nonce domains, and `secp256k1_and_p521_multichild_xpub_and_musig2_floors` instantiates `r = 2` directly on literal `secp256k1` and `NIST P-521`.

---

## Honest Scope Qualifications & `set_option` Disclosure

1. **Precise Complexity-Class Quantifiers:** "Exponential" applies strictly to `signRank`, `THR_W ∘ RealLTF` integer weight sums, and `MAJ_s ∘ RealLTF` / `MAJ_s ∘ evalLTF` majority gate counts. `UPP` communication (`UPPProtocol.depth`) bounds are **linear** in input bit-width (`≥ 89..127` on `secp256k1`, `≥ 222..258` on `NIST P-521`), and unrestricted depth-2 `THR_s ∘ THR` (`RealThrOfLTF`) bounds are **concrete Muroga gate floors** (`47..57` on `secp256k1`, `94..103` on `NIST P-521`).
2. **Projective/Jacobian vs. Affine Bit-Split (Part I, Front A):** The genus-0 Jacobi floors apply to the 2-party projective `(X, Z)` (`X / Z`) and Jacobian `(X, Z)` (`X / Z²`) coordinate splits and do **not** address 1-party affine bit-split curve membership `x = x_hi 2^b + x_lo`.
3. **2-Party Additively Shared BIP-340 ECDLP vs. 1-Party Bit-Split ECDLP (Part I, Front B):** Front B models 2-party additively shared `x(k • G) = u + v mod p` (distinct from 1-party single-key bit-split `x(kG) = x_hi 2^b + x_lo`, which still requires genus-4 `G4`). The formalized `msb(k)` predicate is the upper-half test `decide (n < 2 * k.val)` ($2k > n$), distinct from the highest binary bit of a fixed-width scalar encoding. Rigorous Forster-with-minorant-error uses denominator $B_M + B_E = (4 + 14\mu^2)\sqrt{p}$ (with exact DC cancellation at $\xi = 0$ giving $11\mu^2\sqrt{p} \le 14\mu^2\sqrt{p}$).
4. **Public-Key Derivation & Aggregation Scope (Part I Front C & Part II Front B3):** Curve-group domains `affCurve.Point` include the point at infinity `0 = 0 • G` (with coordinate projections totalized to `0` at `∞`). All BIP-32 `xpub`, MuSig2, FROST, and adaptor results hold for **explicit tweaks `t` / `s_j`** and **fixed nonzero aggregation coefficients `c₁, c₂`**; they do **not** model hash-adaptive coupling across SHA-256 or HMAC-SHA512 boundaries.
5. **Quantitative XOR-Bias Ceilings vs. Independence (Part II, Front B1):** The multi-child spectral and pairwise correlation bounds (`< 2^{-124}` on `secp256k1`, `< 2^{-257}` on `NIST P-521`) are **quantitative XOR-bias / smooth correlation upper bounds, NOT exact statistical or cryptographic independence** (exact independence is impossible for nonconstant Boolean functions over a prime-order group; at $r = n$ the all-shift XOR is constant). The raw unweighted `y`-parity `HasOpNormLe` ceiling becomes trivial ($\ge n$) by `r = 18` on `secp256k1` and `r = 33` on `NIST P-521`.
6. **Fence 1 Degree Bound & Pure-Lang Condition (Part II, Front A):** Fence 1 establishes the $L$-polynomial degree upper bound $|R| \le 4 m_y + 3 m_x$ (not exact degree equality or root purity $|\omega| = \sqrt{p}$). Where the pure-Lang identity $S_m(\chi, 0, 0) = -1$ (or pure-scalar $\sum_{k \neq 0} \psi_n(\alpha k) = -1$) is used, nontriviality $\chi \neq 1$ (resp. $\alpha \neq 0$) is explicitly required.
7. **Transparent `set_option` Disclosure:** Every Lean module (except the umbrella `BitcoinBIP32RPole.lean`) sets `autoImplicit false` and `relaxedAutoImplicit false`. All three new flagship modules (`ProjectiveJacobiAndSharedBIP340.lean`, `RPoleLangWeil.lean`, `MultiChildBIP32Floors.lean`) compile with **default `maxRecDepth`**, **default `maxHeartbeats`**, and **zero** forbidden tokens (setting only `autoImplicit false`, `relaxedAutoImplicit false`, `exponentiation.threshold 2048`, and `linter.concreteInstances false`); `Solution.lean` sets `autoImplicit false`, `relaxedAutoImplicit false`, and `exponentiation.threshold 2048`; `Audit.lean` and `ECPP.lean` set `autoImplicit false` and `relaxedAutoImplicit false` only. Among the remaining embedded pure-Mathlib4 base modules reused from `bitcoin-taproot-full-e1`: `Model.lean`, `Challenge.lean`, and `Secp256k1.lean` retain `maxRecDepth 16384` (plus `exponentiation.threshold 2048` in `Model.lean`/`Challenge.lean`), and `WeilCharSumEngine.lean`, `P521.lean`, `LangWeilStage1.lean`, `LangWeilStage2.lean`, `ForsterMurogaEngine.lean`, and `TaprootFloors.lean` retain `maxRecDepth 65536` (with `exponentiation.threshold 1024`/`2048` and `linter.concreteInstances false` where present). There are **zero `maxHeartbeats` overrides** anywhere in the entire package.

For complete mathematical proofs, citations, and the 31-theorem concordance table, see [`PROOF.md`](./PROOF.md).

---

## Package Layout (All `.lean` Files Strictly `< 9,000` Lines; All New Modules `< 4,500` Lines)

| File | Role |
|---|---|
| [`Challenge.lean`](./Challenge.lean) | Standalone pure-Mathlib4 statement interface (verbatim match to `BitcoinBIP32RPole/Model.lean` with 0 `sorry` in all 133 `definition_names` and 33 model theorems/instances, plus `sorry` stubs only on the 31 headline theorems) |
| [`Solution.lean`](./Solution.lean) | Comparator solution root exporting complete kernel-checked proofs of all 31 headline theorems with 0 `sorry`, 0 `maxRecDepth`, 0 `maxHeartbeats`, and exact kernel match to `Challenge.lean` |
| [`Audit.lean`](./Audit.lean) | `#print axioms` + programmatic `Challenge` vs. `Solution` kernel equality, inductive-constructor, and foundation audit matching `comparator.json` 1-to-1 |
| [`BitcoinBIP32RPole.lean`](./BitcoinBIP32RPole.lean) | Library umbrella re-exporting all 12 pure-Mathlib4 submodules |
| [`BitcoinBIP32RPole/Model.lean`](./BitcoinBIP32RPole/Model.lean) | Shared curve, `secp256k1`, `NIST P-521`, circuit, `UPP`, `signRank`, `zmodFourier`, `sineMask`, projective/Jacobian, shared BIP-340, `r`-pole, and multi-child BIP-32 interface definitions |
| [`BitcoinBIP32RPole/ProjectiveJacobiAndSharedBIP340.lean`](./BitcoinBIP32RPole/ProjectiveJacobiAndSharedBIP340.lean) | **New Track 27 module (`< 4,500` L, 0 `maxRecDepth`):** Genus-0 Jacobi projective/Jacobian floors, 2-party additively shared BIP-340 ECDLP (`lsb` & upper-half `2k > n` on `secp256k1` & `NIST P-521`), and universal bijection transport onto BIP-32/MuSig2/FROST/adaptor |
| [`BitcoinBIP32RPole/RPoleLangWeil.lean`](./BitcoinBIP32RPole/RPoleLangWeil.lean) | **New Track 32 Front A module (`< 4,500` L, 0 `maxRecDepth`):** Translation automorphisms `τField`, algebraic shift-invariance, Fence 1 (`c_d = 0` for `d > 4 m_y + 3 m_x`), Fence 2 multi-pole Lang–Artin–Schreier Bombieri–Stepanov engine, and sharp `r`-pole Weil bounds on general curves, `secp256k1`, and `NIST P-521` |
| [`BitcoinBIP32RPole/MultiChildBIP32Floors.lean`](./BitcoinBIP32RPole/MultiChildBIP32Floors.lean) | **New Track 32 Front B module (`< 4,500` L, 0 `maxRecDepth`):** Product-sine & raw XOR spectrum, pairwise smooth `y`-correlations (`< 2^{-124}` / `< 2^{-257}`), universal `r`-child master floors, 10 Muroga certificates, all 24 zero-hypothesis concrete floor tuples, and generic + `r = 2` public-key transport |
| `BitcoinBIP32RPole/{WeilCharSumEngine,Secp256k1,ECPP,P521,LangWeilStage1,LangWeilStage2,ForsterMurogaEngine,TaprootFloors}.lean` | Embedded pure-Mathlib4 base modules from `bitcoin-taproot-full-e1` (Hasse engine, Pocklington `secp256k1`, Ben Carman's ECPP & `NIST P-521`, 1-pole Lang–Weil engine, Forster/UPP/staircase/Muroga engine, Taproot floors) |
| [`verify_track27.py`](./verify_track27.py) & [`verify_track32.py`](./verify_track32.py) | Standalone Python stdlib numerical corroboration & exact integer Muroga/correlation verifiers (`python3 -W error -B`) |
| [`comparator.json`](./comparator.json) & [`formalization.yaml`](./formalization.yaml) | Comparator config (`enable_nanoda: true`, matching `Audit.lean` 1-to-1) and Palomar v0.4 metadata |

---

## Reproducible Verification

```bash
# 1. Build standalone Challenge interface (only the 31 expected sorry warnings on headline theorems; 0 in definitions)
lake build Challenge

# 2. Build library, Solution, and Audit with warnings-as-errors (ZERO warnings)
lake build --wfail BitcoinBIP32RPole Solution Audit

# 3. Run full kernel equality, inductive-constructor, and axiom audit (ZERO warnings)
lake env lean -DwarningAsError=true Audit.lean

# 4. Run independent stdlib verifiers (ZERO warnings)
python3 -W error -B verify_track27.py
python3 -W error -B verify_track32.py
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](./LICENSE)).
