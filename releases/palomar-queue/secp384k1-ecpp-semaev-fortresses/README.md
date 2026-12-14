# `secp384k1-ecpp-semaev-fortresses`: Unconditional 384-Bit `secp384k1` ECPP Primality (18 Giant Primes), Concrete Cofactor-1 & Sharp Weil Closure, Radix-2 Semaev `S₃`/`S₄` Direct Dynamic PC Lockout, & Dual Zero-Hypothesis Seven-Shield Fortresses (`roasbeefTwistOptB11` & `NIST P-521`)

> **Lean Toolchain:** `leanprover/lean4:v4.36.0` · **Mathlib4:** `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
> **Verification Standard:** Self-contained, pure-Mathlib4 Lean 4 (`module`) package (`Challenge.lean`, `Solution.lean`, `Audit.lean`, `comparator.json`, `formalization.yaml`, plus independent stdlib verifier `verify_track29.py`). Every `.lean` source file is strictly under `6,000` lines, and all three new Track 29 modules (`Secp384k1ECPP.lean`, `Secp384k1CofactorWeil.lean`, `FortressesAndLadder.lean`) are strictly under `1,400` lines with **zero** `maxHeartbeats` and **zero** forbidden tokens.
> **Scoped Axiom & `sorry` Guarantee:** Across `Solution.lean`, `Secp384k1Fortress.lean`, and all 21 submodules in `Secp384k1Fortress/`: **zero** `sorry`, **zero** `admit`, **zero** custom `axiom`, **zero** `native_decide`, **zero** `unsafe`, **zero** `implemented_by`, **zero** `extern`, **zero** `maxHeartbeats`, and **zero** `RhoFloor` or `VCVio` imports. `Challenge.lean` carries ONLY the 49 intentional headline theorem `sorry` stubs verified against `Solution.lean` by `Audit.lean`, with zero `sorry` in definitions or model theorems and zero proof-witness or primality-certificate leaks. All 49 headline theorems in `Solution.lean` depend strictly on `[propext, Classical.choice, Quot.sound]`.
> **Attribution:** Co-authored by **Paul Miller** and **Ben Carman** with AI assistance and mechanically verified in the Lean 4.36.0 kernel (`Audit.lean`). Ben Carman authored the foundational Goldwasser–Kilian ECPP verifier (`Secp384k1Fortress/ECPP.lean`), the 27-step unconditional `NIST P-521` primality certificate (`P521Unconditional.lean`), the `NIST P-521` base and Weil modules (`P521Base.lean`, `P521Unconditional.lean`), and the universal Semaev `S₃`/`S₄` identities and dynamic Polynomial Calculus engine (`SemaevIdentities.lean`, `SemaevPCRaising.lean`, `SemaevPCBounds.lean`). Prior to external peer review, new results are stated as *proved and verified here* rather than claimed as peer-reviewed priority results.

---

## Abstract

This standalone pure-Mathlib4 package exports **49 unconditional headline theorems** in [`Solution.lean`](./Solution.lean) against [`Challenge.lean`](./Challenge.lean) with **zero unproved primality, group-order, cofactor, or analytic hypotheses** (explicit adversary-success premises appear on the adversary-complexity theorems, e.g. `Challenge.lean:2114–2117`), spanning five cryptographic fronts:

### 1. Upgrade B7 — Complete 18-Prime Unconditional Kernel Primality Across All Five `secp384k1` Candidates (19 Headline Theorems)
Certifies **every single giant prime parameter (`279–384` bits)** across all five 384-bit `secp384k1` candidates (`roasbeefTwistOptB11`, `callebtc384k1`, `roasbeefMain384k1`, `roasbeefSmallC384k1`, `roasbeefLeanCert384k1`) via **`91` unique Goldwasser–Kilian ECPP steps** (`5` literal-curve 1-step `c.n → c.p` links + `86` Atkin–Morain CM-ECPP steps including the shared 351-bit `roasbeefMain` `D = -3` CM tail) and **`34` Pocklington steps** (`2` giant 1-step `q → c.n` links + `32` base/intermediate nodes down to primes `≤ 27,283`):

| Candidate Curve (`y² = x³ + b`) | Certified Giant Primes (`Nat.Prime`, Zero Hypothesis) | Certificate Structure |
|---|---|---|
| `roasbeefTwistOptB11` (`b = 11`) | `q373_twistOpt` (`373b`), `c.n` (`384b`), `c.p` (`384b`), `qTwRoasbeefTwistOpt` (`383b`) | `9` CM-ECPP + `1` Pocklington + `1` literal ECPP + `9` CM-ECPP |
| `callebtc384k1` (`b = 10`) | `c.n` (`384b`), `c.p` (`384b`), `qTwCallebtc` (`383b`), `q_calle_E1` (`279b`) | `8` CM-ECPP + `1` literal ECPP + `8` CM-ECPP + `7` CM-ECPP |
| `roasbeefMain384k1` (`b = 7`) | `c.n` (`384b`), `c.p` (`384b`), `qTwRoasbeefMain` (`383b`) | `10` CM-ECPP + `1` literal ECPP + `1` shared-tail CM-ECPP (`q_351`) |
| `roasbeefSmallC384k1` (`b = 7`) | `c.n` (`384b`), `c.p` (`384b`), `qTwRoasbeefSmallC` (`381b`) | `8` CM-ECPP + `1` literal ECPP + `9` CM-ECPP |
| `roasbeefLeanCert384k1` (`b = 7`) | `q333_leanCert` (`333b`), `c.n` (`384b`), `c.p` (`384b`), `qTwRoasbeefLeanCert` (`367b`) | `8` CM-ECPP + `1` Pocklington + `1` literal ECPP + `9` CM-ECPP |

Unified in `all_secp384k1_eighteen_primes_certified`.

### 2. Concrete `j = 0` Cofactor-1 `n < p` Hasse Closure, Cheon Audit, Exact 383-Bit MOV, & Sharp Weil Bounds (17 Headline Theorems)
- **Verified pure-`ℕ` `j = 0` Jacobian engine & cofactor-1 closure (`*_n_nsmul_G`, `all_five_secp384k1_cofactor_one_and_bijective`):** Certifies explicit nonzero base points `G` (`x = 2, 4, 1, 1, 1`) satisfying `c.n • G = 0` on all 5 curves and proves unconditionally `addOrderOf G = c.n`, cofactor `h = 1`, `#E(𝔽_p) = c.n`, `⟨G⟩ = ⊤`, and `Function.Bijective (fun x : ZMod c.n => x.val • G)` across all five curves — including all four `n < p` candidates!
- **Unconditional Cheon `n - 1` immunity & exact 383-bit MOV / doubling orders (`roasbeefTwistOptB11_cheon_nm1_floor_unconditional`, `callebtc_vs_roasbeefTwistOptB11_cheon_separation_unconditional`, `*_embedding_degree_exact`, `*_doubling_order_exact`):** Proves Cheon cost `> 2^{186}` on `roasbeefTwistOptB11` (`> 2^{56}×` separation over `callebtc384k1`), exact 383-bit MOV embedding degrees `orderOf(p mod n) = (n - 1) / 2 > 2^{382}` on both `roasbeefTwistOptB11` and `roasbeefLeanCert384k1`, and exact doubling-orbit periods `(n - 1) / 4 > 2^{381}` and `(n - 1) / 3 > 2^{382}`.
- **Unconditional sharp Weil exponential-sum bounds (`*_expSum_sharp_weil`):** Proves `‖∑_{k ≠ 0} exp(2πi (ξ x(kG) + η y(kG)) / p)‖ ≤ 4√p` (for `η ≠ 0`) and `≤ 3√p` (for `η = 0, ξ ≠ 0`) on ALL FIVE literal 384-bit `secp384k1` curves (zero étale cohomology).

### 3. Upgrade B8 — Unconditional Radix-2 Semaev `S₃` (`k = 128`) & `S₄` (`k = 96`) Direct Dynamic PC Lockout (3 Headline Theorems)
Across all five certified `secp384k1` curves (`secp384k1_macaulay_and_sparse_arithmetic`, `roasbeefTwistOptB11_semaev_pc_floor`, `all_secp384k1_semaev_pc_and_macaulay_floors`), for **direct dynamic Polynomial Calculus refutations deriving `1`** under radix-2 (`B = 2`) affine factor-base encodings with `rem a j 0 = 0` and nonzero weights `w i j ≠ 0`:

| Semaev System | Block Size `k` | Total-Deg PC Lockout | Multideg PC Lockout | Dense Macaulay Layer Width | Best Enumerated Unbounded-Degree Sparse PC Monomial-Size Lower Bound |
|---|---:|---|---|---|---:|
| `S₃` (`2` blocks, `256` vars) | `128` | `D ≤ 66` (`D_PC ≥ 67`) | `(64, 64)` | `C(256, 67) > 2^{208}` (`log₂ ≈ 208.17`) | `≥ 17,046,077,302,411` (`> 2^{43}`, at `T=79, D=25`) |
| `S₄` (`3` blocks, `288` vars) | `96` | `D ≤ 57` (`D_PC ≥ 58`) | `(49, 49, 49)` | `C(288, 58) > 2^{204}` (`log₂ ≈ 204.62`) | `≥ 26,981,184,434,653,034,496` (`> 2^{64}`, at `T=91, D=12`) |

### 4. Dual Zero-Hypothesis Seven-Shield Semaev PC Fortresses & Companions (9 Headline Theorems)
- **Capstone 1 — `roasbeefTwistOptB11_seven_shield_semaev_pc_fortress`:** Packages Shields 1–7 for `secp384k1` Twist-Optimal `b = 11` directly in its signature: (1) 4 certified primes + `AlgebraicCoreValid` + `GLVCubeRootValid` + `n < p` + cofactor-1 generator + sharp Weil `≤ 4√p`/`3√p`; (2) GLV-6 GGM `> 2^{190}` + `> 2^{63}×` square-root Pollard-rho jump over `secp256k1`; (3) AI-GGM `2^{126}/2^{157}/2^{189}`; (4) `+127`-bit group-order / Fiat–Shamir soundness jump (`2^{127} * secp256k1.n < n`); (5) Cheon `> 2^{186}` (`> 2^{56}×` over `callebtc384k1`) + exact `383b` MOV `(n-1)/2 > 2^{382}` + exact `382b` doubling period `(n-1)/4 > 2^{381}`; (6) `h₃ = 3` twist prime `> 2^{382}` (`√ > 2^{191}`) + **`> 2^{81}×` square-root twist Pollard-rho jump over `secp256k1`** (the explicit `> 2^{163}×` twist-order jump appears in Capstone 3's ladder at `Challenge.lean:2311`); and (7) radix-2 `S₃`/`S₄` dense Macaulay widths (`> 2^{208}`, `> 2^{204}`), direct dynamic PC lockout (`D ≥ 67`/`58`, sparse monomial size `≥ 17,046,077,302,411` / `≥ 26,981,184,434,653,034,496`), and free-oracle `m = 2, 3` index-calculus floors *(the underlying universal `S₃`/`S₄` identities live in `SemaevIdentities.lean`)*. Accompanied by standalone companion theorems `roasbeefTwistOptB11_plain_ggm_unconditional` (`> 2^{191}` via pure-Mathlib4 `PlainGenericAdv`), `roasbeefTwistOptB11_glv6_ggm_unconditional`, and `roasbeefTwistOptB11_ai_ggm_unconditional`.
- **Capstone 2 — `nist_p521_seven_shield_semaev_pc_fortress`:** Packages Shields 1–7 for literal `NIST P-521` (`secp521r1`) directly in its signature (6 certified primes + cofactor-1 + non-anomalous/Hasse + `drand48` seed provenance + squarefree CM `f = 1`; exact MOV/doubling/twist-MOV/primitive-root; sharp Weil; AI-GGM `2^{172}/2^{226}/2^{258}` + `+265`/`+137`-bit soundness jumps; `S₃` Waring rank-5 + `S₄` square lc/discriminant; radix-2 `S₃`/`S₄` direct dynamic PC lockout `D ≥ 90`/`75`, `C(348,90) > 2^{282}`, `C(390,75) > 2^{271}`, sparse size `≥ 482,106,187,488,880,783` / `≥ 1,477,294,451,229,287,448,576` + free-oracle IC floor; and Shield 7's exact ideal 2D coset-QFT Shor single-shot recovery probability `(p521_n - 1) / p521_n > 1 - 2^{-520}` + Toffoli/logical-qubit scaling `4,719` qubits, `500·521³ < 2^{37}` vs. `2^{63}/2^{127}`), accompanied by standalone companion theorems `p521_embedding_degree_ge_2_128_unconditional`, `p521_twist_embedding_degree_ge_2_93_unconditional`, `p521_plain_ggm_half_gt_2pow260` (`> 2^{260}` via pure-Mathlib4 `PlainGenericAdv`), and `p521_ai_ggm_floors`.

### 5. Cross-Curve Grand Unconditional Security Ladder (1 Headline Theorem)
- **Capstone 3 — `secp256k1_secp384k1_p521_unconditional_ladder`:** Kernel-verifies all 9 core certified primes across `secp256k1 → roasbeefTwistOptB11 → NIST P-521`, strict step-wise group-order (`2^{127}×`, `2^{137}×`; the combined `2^{265}×` jump is proved in Capstone 2 at `Challenge.lean:2249`) and quadratic-twist (`2^{163}×`, `2^{77}×`) jumps, individual dense Macaulay binomial lower bounds (`2^{139} < C(170,46)`, `2^{208} < C(256,67)`, `2^{282} < C(348,90)`, `2^{141} < C(192,42)`, `2^{204} < C(288,58)`, `2^{271} < C(390,75)`), and strict ordering of certified numerical sparse PC monomial-size thresholds (`1,979,791,181 < 17,046,077,302,411 < 482,106,187,488,880,783` and `123,121,431,443,729,940 < 26,981,184,434,653,034,496 < 1,477,294,451,229,287,448,576`).

---

## Honest Scope Qualifications & Literature Positioning

### Exact Scope Qualifications
1. **Radix-2 Direct Dynamic Polynomial Calculus Scope:** All concrete `secp384k1` and `NIST P-521` Semaev `S₃`/`S₄` lower bounds proved here apply to **direct dynamic Polynomial Calculus refutations deriving `1`** (modeling Buchberger / F4 / F5 / XL / Macaulay-matrix algebraic attacks over this quotient) under **radix-2 (`B = 2`)** affine factor-base encodings with `rem a j 0 = 0` and nonzero weights `w i j ≠ 0`.
2. **Sparse Gröbner Column-Materialization Caveat:** The dense Macaulay binomial inequalities (`C(256, 67) > 2^{208}`, `C(288, 58) > 2^{204}`, `C(348, 90) > 2^{282}`, `C(390, 75) > 2^{271}`, etc.) count dense degree-layer monomial columns; they do **not** establish that every sparse Gröbner implementation materializes all dense columns. In contrast, the sparse PC monomial-size theorems (`proofMonomialSize L ≥ 17,046,077,302,411` for `S₃` and `≥ 26,981,184,434,653,034,496` for `S₄`) lower-bound total nonzero monomials summed across all lines of **any** unbounded-degree dynamic PC refutation.
3. **Explicit IPS-Extension Exclusion:** None of these Polynomial Calculus lower bounds apply to **Ideal Proof Systems (IPS)** extended with fresh Tseitin extension variables or arbitrary algebraic circuits.
4. **Unified Fortress Capstones vs. Companion Theorems & Pure-Mathlib4 Adaptation:** `roasbeefTwistOptB11_seven_shield_semaev_pc_fortress` and `nist_p521_seven_shield_semaev_pc_fortress` package their respective 7 shields directly in their theorem signatures, accompanied by standalone companion theorems (`roasbeefTwistOptB11_plain_ggm_unconditional`, `roasbeefTwistOptB11_glv6_ggm_unconditional`, `roasbeefTwistOptB11_ai_ggm_unconditional`, `p521_embedding_degree_ge_2_128_unconditional`, `p521_twist_embedding_degree_ge_2_93_unconditional`, `p521_plain_ggm_half_gt_2pow260`, `p521_ai_ggm_floors`). In this pure-Mathlib4 standalone package, the plain generic group lower bounds (`> 2^{191}` and `> 2^{260}`) are proved natively via `PlainGenericAdv` (`m = 1`, zero `VCVio`), and the two external `VCVio` Pointcheval–Stern Schnorr EUF-CMA wrapper theorems from the parent repository are omitted while preserving all `+127`/`+137`/`+265`-bit Fiat–Shamir soundness jumps inside the Fortresses and Ladder.
5. **Post-Quantum Shield 7 Boundary:** Shield 7 of `nist_p521_seven_shield_semaev_pc_fortress` proves the exact ideal 2D coset-QFT Shor single-shot recovery probability `(p521_n - 1) / p521_n > 1 - 2^{-520}` and numerical Toffoli/logical-qubit scaling comparisons (`4,719` logical qubits, `500·521³ < 2^{37}` vs. `2^{63}/2^{127}`). The underlying `SHRINCS` BBBV oracle-model query lower bounds live in `Secp384k1Fortress/P521Base.lean` under an explicit state-separation hypothesis.

### Literature Positioning

| Prior Work | Contribution Credited | Role in `secp384k1-ecpp-semaev-fortresses` |
|---|---|---|
| Shafi Goldwasser & Joe Kilian (1999), *Primality testing using elliptic curves*, *J. ACM* **46**(4), 450–472 ([DOI](https://doi.org/10.1145/320211.320213)) | Elliptic curve primality proving (ECPP) | Kernel-verified ECPP verifier (`ECPP.lean`, Ben Carman), 27-step `NIST P-521` certificate (`P521Unconditional.lean`, Ben Carman), and 91 unique ECPP steps across all five `secp384k1` candidates (`Secp384k1ECPP.lean`) |
| Henry Cabourn Pocklington (1914), *The determination of the prime or composite nature of large numbers by Fermat's theorem*, *Proc. Cambridge Philos. Soc.* **18**, 29–30 | Partial-factorization `n - 1` primality test | Formalized in `Primality.lean` and instantiated for 34 steps in `Secp384k1ECPP.lean` (`2` giant 1-step `q → c.n` + `32` base/intermediate nodes) |
| Jung Hee Cheon (2010), *Discrete Logarithm Problems with Auxiliary Inputs*, *J. Cryptology* **23**(3), 457–476 | `n - 1` auxiliary-input ECDLP attack (`O(√(n/d) + √d)`) | Formalized in `Secp384k1Base.lean` and discharged unconditionally on `roasbeefTwistOptB11` (`> 2^{186}`, `> 2^{56}×` over `callebtc384k1`) in `Secp384k1CofactorWeil.lean` |
| Igor Semaev (2004), *Summation polynomials and the discrete logarithm problem on elliptic curves*, IACR ePrint 2004/031 | Summation polynomials `S₃`, `S₄` | Universal algebraic identities (`SemaevIdentities.lean`) and radix-2 direct dynamic Polynomial Calculus lower bounds (`SemaevPCRaising.lean`, `SemaevPCBounds.lean`, Ben Carman), instantiated across all five `secp384k1` curves and `NIST P-521` |
| Enrico Bombieri (1966), *On exponential sums in finite fields*, *Amer. J. Math.* **88**(1), 71–105 ([DOI](https://doi.org/10.2307/2373048)); Bombieri (1973), *Counting points on curves over finite fields (d'après S. A. Stepanov)*, *Sém. Bourbaki* **15**, Exp. 430 ([Numdam](https://www.numdam.org/item/SB_1972-1973__15__234_0/)); Sergei A. Stepanov (1969), *Izv. Akad. Nauk SSSR Ser. Mat.* **33**, 1171–1181 ([Math-Net.Ru](https://www.mathnet.ru/eng/im2197)) | Elementary polynomial method & sharp `√p` Weil bounds | Formalized without étale cohomology in `WeilCharSumEngine.lean`, `BombieriFence2.lean`, `TraceWeilFence1.lean`, `SharpWeil.lean`, and instantiated on all five `secp384k1` curves and `NIST P-521` |
| Certicom Research (2010), *SEC 2: Recommended Elliptic Curve Domain Parameters (Version 2.0)* ([PDF](https://www.secg.org/sec2-v2.pdf)) | Exact `secp256k1` and `NIST P-521` (`secp521r1`) parameters | Formalized verbatim in `Model.lean`, `Secp256k1Base.lean`, and `P521Base.lean` |

---

## Transparent `set_option` Disclosure (Zero `maxHeartbeats` Anywhere)

Every `set_option` across all 25 `.lean` files in this package is disclosed below. There are **zero `maxHeartbeats` overrides** anywhere in the package (`Solution.lean` and `Audit.lean` also use default `maxRecDepth`):

| File(s) | `set_option` Directives Present |
|---|---|
| `Audit.lean`, `Secp384k1Fortress/ECPP.lean` | `autoImplicit false`, `relaxedAutoImplicit false` |
| `Solution.lean` | `autoImplicit false`, `relaxedAutoImplicit false`, `exponentiation.threshold 2048` |
| `Secp384k1Fortress.lean`, `Primality.lean`, `Compression.lean`, `AIGenericFloor.lean`, `GLVGenericVise.lean` | *(none — all defaults)* |
| `Secp384k1Fortress/Secp384k1Base.lean` | `exponentiation.threshold 512` |
| `Secp384k1Fortress/Secp256k1Base.lean` | `maxRecDepth 16384` |
| `Secp384k1Fortress/HasseJ0.lean` | `autoImplicit false`, `relaxedAutoImplicit false`, `maxRecDepth 16384` |
| `Challenge.lean`, `Model.lean`, `Secp384k1ECPP.lean`, `Secp384k1CofactorWeil.lean`, `FortressesAndLadder.lean`, `P521Unconditional.lean`, `SemaevIdentities.lean`, `SemaevPCRaising.lean`, `SemaevPCBounds.lean`, `SharpWeil.lean` | `autoImplicit false`, `relaxedAutoImplicit false`, `maxRecDepth 65536` *(for 384-/521-bit kernel `decide` & quotient-algebra reduction)*, `exponentiation.threshold 2048` |
| `Secp384k1Fortress/P521Base.lean` | `autoImplicit false`, `relaxedAutoImplicit false`, `exponentiation.threshold 1024`, `maxRecDepth 65536` |
| `Secp384k1Fortress/WeilCharSumEngine.lean` | `autoImplicit false`, `relaxedAutoImplicit false`, `maxRecDepth 65536` |
| `Secp384k1Fortress/BombieriFence2.lean` | `autoImplicit false`, `relaxedAutoImplicit false`, `exponentiation.threshold 1024`, `maxRecDepth 65536`, `linter.concreteInstances false` |
| `Secp384k1Fortress/TraceWeilFence1.lean` | `autoImplicit false`, `relaxedAutoImplicit false`, `exponentiation.threshold 2048`, `maxRecDepth 65536`, `linter.concreteInstances false` |

For complete mathematical proofs and the 49-theorem concordance table, see [`PROOF.md`](./PROOF.md).

---

## Package Layout (All 25 `.lean` Files Strictly `< 6,000` Lines; All New Track 29 Modules `< 1,400` Lines)

| File | Role |
|---|---|
| [`Challenge.lean`](./Challenge.lean) | Standalone pure-Mathlib4 statement interface (147 audited `definition_names`, 27 model theorems/instances with 0 `sorry`, and `sorry` stubs only on the 49 headline theorems; zero proof-method hints or primality witness leaks) |
| [`Solution.lean`](./Solution.lean) | Comparator solution root exporting complete kernel-checked proofs of all 49 headline theorems (`0` `sorry`, default `maxRecDepth`, default `maxHeartbeats`) |
| [`Audit.lean`](./Audit.lean) | `#print axioms` + programmatic `Challenge` vs. `Solution` kernel equality, inductive-constructor, and foundation audit matching `comparator.json` 1-to-1 |
| [`Secp384k1Fortress.lean`](./Secp384k1Fortress.lean) | Library umbrella re-exporting all 21 submodules |
| [`Secp384k1Fortress/Model.lean`](./Secp384k1Fortress/Model.lean) | Shared `J0CurveParams`, all 6 curve parameter sets, all 18 `secp384k1` and `P-521` constants, existential-`Fact` curve predicates, `OrbitGenericAdv` (`GLV-6` & `Plain`), `AIGenericAdversary`, `Semaev` `S₃`/`S₄`, `BoxAlg` `CommRing`, and `MultidegPC`/`TotalDegPC`/`PCStep` |
| [`Secp384k1Fortress/Secp384k1ECPP.lean`](./Secp384k1Fortress/Secp384k1ECPP.lean) | **New Track 29 Upgrade B7 module (`1,392` L):** 32 base + 2 giant Pocklington steps and 91 unique Goldwasser–Kilian ECPP steps certifying all 18 giant `secp384k1` primes + zero-hypothesis `PrimeOrderJ0Curve` instances + `orderOf_eq_of_factorProd` |
| [`Secp384k1Fortress/Secp384k1CofactorWeil.lean`](./Secp384k1Fortress/Secp384k1CofactorWeil.lean) | **New Track 29 Section 3 module (`949` L):** Verified pure-`ℕ` `j = 0` Jacobian engine (`j0JacSMul`), concrete generators `G`, cofactor-1 `n < p` Hasse closure, unconditional Cheon audit, exact 383-bit MOV/doubling orders, and sharp Weil bounds on all 5 curves |
| [`Secp384k1Fortress/FortressesAndLadder.lean`](./Secp384k1Fortress/FortressesAndLadder.lean) | **New Track 29 Sections 4–7 module (`588` L):** Radix-2 Semaev `S₃`/`S₄` direct dynamic PC lockout across all 5 curves, dual zero-hypothesis Seven-Shield Fortresses (`roasbeefTwistOptB11` & `NIST P-521`), pure-Mathlib4 companions, and cross-curve numeric ladder |
| `Secp384k1Fortress/{Primality,ECPP,Secp256k1Base,HasseJ0,Compression,AIGenericFloor,GLVGenericVise,Secp384k1Base}.lean` | Embedded pure-Mathlib4 primality, ECPP (Ben Carman), `secp256k1`, `j = 0` Hasse, compression, AI-GGM, GLV-6/Plain GGM, and `secp384k1` algebraic audit base modules |
| `Secp384k1Fortress/{WeilCharSumEngine,BombieriFence2,TraceWeilFence1,SharpWeil}.lean` | Embedded pure-Mathlib4 elementary Bombieri–Stepanov Weil engine (`≤ 4√p` / `≤ 3√p`, zero étale cohomology) |
| `Secp384k1Fortress/{P521Base,P521Unconditional,SemaevIdentities,SemaevPCRaising,SemaevPCBounds}.lean` | Embedded pure-Mathlib4 `NIST P-521` (27-step ECPP + Weil + seed + Shor coset-QFT) and Semaev `S₃`/`S₄` identity & dynamic PC engines (Ben Carman) |
| [`verify_track29.py`](./verify_track29.py) | Standalone zero-dependency Python 3 verifier auditing all 23 constants, all 91 ECPP + 34 Pocklington steps, all 5 base points, MOV orders, Semaev PC optimality, package hygiene, and `comparator.json` ↔ `Audit.lean` parity |
| [`comparator.json`](./comparator.json) & [`formalization.yaml`](./formalization.yaml) | Comparator config (`enable_nanoda: true`, matching `Audit.lean` 1-to-1) and Palomar v0.4 metadata |

---

## Reproducible Verification

```bash
# 1. Build standalone Challenge interface (only the 49 expected sorry warnings on headline theorems; 0 in definitions)
lake build Challenge

# 2. Build library, Solution, and Audit with warnings-as-errors (ZERO warnings)
lake build --wfail Secp384k1Fortress Solution Audit

# 3. Run full kernel equality, inductive-constructor, and axiom audit (ZERO warnings)
lake env lean -DwarningAsError=true Audit.lean

# 4. Run independent stdlib verifier (ZERO warnings)
python3 -W error -B verify_track29.py
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](./LICENSE)).
