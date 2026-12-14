# `bitcoin-taproot-full-e1`: 100% Unconditional Full `E1` Lang-Twisted Sharp Weil Bounds & Taproot Key-Tweak Circuit, Sign-Rank, and `UPP` Lower Bounds on Literal Bitcoin `secp256k1` and `NIST P-521`

> **Lean Toolchain:** `leanprover/lean4:v4.36.0` · **Mathlib4:** `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
> **Verification Standard:** Self-contained, pure-Mathlib4 Lean 4 (`module`) package (`Challenge.lean`, `Solution.lean`, `Audit.lean`, `comparator.json`, `formalization.yaml`). Every `.lean` source file is strictly under `9,000` physical lines (Palomar `< 10,000`-line/file cap). In `Solution.lean` and the `BitcoinTaprootFullE1` library: zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `unsafe`, zero `maxHeartbeats` overrides; `Challenge.lean` contains `0` `sorry`s across all 80 shared definitions/types/instances and 27 model setup theorems, with intentional `sorry` stubs only on the 14 headline theorems. All 14 headline theorems in `Solution.lean` pass `Audit.lean` with kernel-identical statements to `Challenge.lean` and axioms strictly within `[propext, Classical.choice, Quot.sound]`.
> **Attribution:** Full `E1` elementary Lang-twisted Weil formalization, Forster/UPP/staircase/Hadamard–Muroga transfer, and Taproot key-tweak circuit lower bounds authored by Paul Miller with AI assistance; Goldwasser–Kilian ECPP verifier (`BitcoinTaprootFullE1/ECPP.lean`) and 27-step unconditional `NIST P-521` group-order primality certificate (`BitcoinTaprootFullE1/P521.lean`) contributed by Ben Carman.

---

## Abstract

This standalone pure-Mathlib4 Lean 4 package composes three components into a **100% unconditional, zero-étale-cohomology formalization** with **zero unproved analytic hypotheses** and **zero genus-4 (`G4`) assumptions**:

1. **Unconditional Full `E1` Lang-Twisted Sharp Weil Bounds (`α ≠ 0` AND `α = 0`):**
   For every prime $p \ge 5$, every smooth short Weierstrass elliptic curve $E : y^2 = x^3 + ax + b$ over $\mathbb{F}_p$ ($\Delta = -16(4a^3 + 27b^2) \ne 0$), every group character $\chi : E(\mathbb{F}_p) \to \mathbb{C}$ (`AddChar E(𝔽_p) ℂ`), and every $(\xi, \eta) \in \mathbb{F}_p^2$, writing
   $$S_m(\chi, \xi, \eta) = \sum_{P \in E_{\mathrm{aff}}(\mathbb{F}_{p^m})} \chi\bigl(\mathrm{Tr}_m(P)\bigr)\,\psi_p\!\Bigl(\mathrm{Tr}_{\mathbb{F}_{p^m}/\mathbb{F}_p}\bigl(\xi x(P) + \eta y(P)\bigr)\Bigr), \qquad \psi_p(t) = e^{2\pi i t / p},$$
   the package proves unconditionally inside Lean's kernel (cf. Kohel & Shparlinski 2000, Theorem 1; elementary multi-pole adaptation of Bombieri 1973, Séminaire Bourbaki Exp. 430):
   - `elliptic_lang_expSum_sharp_weil_eta_ne_zero` ($\eta \ne 0$, all $\chi$): $\|S_m(\chi, \xi, \eta)\| \le 4 p^{m/2}$ for all $m \ge 1$ and $\|S_1(\chi, \xi, \eta)\| \le 4\sqrt{p}$.
   - `elliptic_lang_expSum_sharp_weil_eta_eq_zero` ($\eta = 0, \xi \ne 0$, all $\chi$): $\|S_m(\chi, \xi, 0)\| \le 3 p^{m/2}$ for all $m \ge 1$ and $\|S_1(\chi, \xi, 0)\| \le 3\sqrt{p}$.
   - `elliptic_lang_expSum_zero_zero_eq_neg_one` ($\xi = \eta = 0, \chi \ne 1$): $S_m(\chi, 0, 0) = -1$ for all $m \ge 1$ and $\sum_{P \in E_{\mathrm{aff}}(\mathbb{F}_p)} \chi(P) = -1$.
   - `cofactor_one_full_E1_sharp_weil` & `nist_type_a_neg3_full_E1_sharp_weil`: for any prime-order smooth curve (resp. $a = -3$) with generator $G \ne 0$, $n \cdot G = 0$, and explicit Hasse upper-margin inequalities $p + 1 \le 2n$ and $4p < (2n - (p + 1))^2$, for **every** $\alpha \in \mathbb{Z}/n\mathbb{Z}$ and $(\xi, \eta) \ne (0, 0)$,
     $$\left\|\sum_{k \in (\mathbb{Z}/n\mathbb{Z}) \setminus \{0\}} \exp\!\left(\frac{2\pi i (\alpha k \bmod n)}{n}\right)\exp\!\left(\frac{2\pi i ((\xi x(kG) + \eta y(kG)) \bmod p)}{p}\right)\right\| \le \begin{cases} 4\sqrt{p} & \text{if } \eta \ne 0, \\ 3\sqrt{p} & \text{if } \eta = 0,\; \xi \ne 0. \end{cases}$$
   - `secp256k1_full_E1_sharp_weil`: concrete specialization to **Bitcoin's literal `secp256k1`** ($y^2 = x^3 + 7$, Pocklington-verified primes $p, n$, verified Jacobian $n \cdot G = 0$, all $\alpha \in \mathbb{Z}/n\mathbb{Z}$).
   - `p521_full_E1_sharp_weil`: concrete specialization to **literal `NIST P-521`** ($y^2 = x^3 - 3x + b_{521}$, Lucas–Lehmer Mersenne prime $p = 2^{521} - 1$, verified $a = -3$ Jacobian $n \cdot G = 0$, and Ben Carman's 27-step Goldwasser–Kilian ECPP proof of `Nat.Prime p521_n`, all $\alpha \in \mathbb{Z}/p_{521,n}\mathbb{Z}$).

2. **100% Unconditional BIP-340 `y_parity` Balance & `LSB(x)` Equidistribution on Bitcoin's `secp256k1`:**
   - `secp256k1_yParity_exact_balance`: exact 50/50 balance over $k \in [1, n - 1]$: $\sum_{k=1}^{n-1} (-1)^{\mathrm{LSB}(y(kG))} = 0$, $\#\{\text{even } y\} = \#\{\text{odd } y\} = (n - 1)/2$, and $\sum_{k=1}^{n-1} s_p(y(kG)) = 0$.
   - `secp256k1_xLsb_unconditional_equidistribution`: $\bigl|\sum_{k=1}^{n-1} s_p(x(kG))\bigr| \le 3\sqrt{p}$ and $\bigl|\sum_{k=1}^{n-1} (-1)^{\mathrm{LSB}(x(kG))}\bigr| \le 3\sqrt{p}\bigl(\frac{2}{\pi}\ln p + 1\bigr) < 345\sqrt{p} < (n - 1)/2^{119}$.

3. **100% Unconditional Non-Generic Taproot / BIP-32 Key-Tweak Sign-Rank, `UPP`, and Depth-2 Threshold Circuit Lower Bounds (ZERO analytic hypotheses, ZERO `G4`!):**
   Discharging the 1D `E1` spectral ceiling directly from `secp256k1_full_E1_sharp_weil` and `p521_full_E1_sharp_weil` via Hankel Fourier diagonalization, anti-aliased sine witness `sineMask`, symbolic trigonometric Fourier minorant, Forster (2002) sign-rank, Paturi–Simon (1986) `UPP`, odd-harmonic nuclear-norm staircase, and Hadamard–Muroga LP rounding proves **unconditionally** for forward additive key tweaking $(a, b) \mapsto \mathrm{parity}((a + b) \cdot G)$ — namely **exponential** lower bounds on `signRank`, `THR_W ∘ RealLTF` integer weight sums, and `MAJ_s ∘ RealLTF` / `MAJ_s ∘ evalLTF` gate counts, **linear-in-bit-length** lower bounds on `UPP` communication depth, and concrete gate-count floors on unrestricted real-weight `THR_s ∘ THR`:

| Curve & Predicate | `signRank` ($\mathbb{Z}/n\mathbb{Z}$) | `UPP` ($\mathbb{Z}/n\mathbb{Z}$) | `signRank` (`Cube b`) | `UPP` (`Cube b`) | `THR_W ∘ RealLTF` / `MAJ_s ∘ evalLTF` | Unrestricted `THR_s ∘ THR` | Theorem in `Solution.lean` |
|---|---:|---:|---:|---:|---:|---:|---|
| **Bitcoin `secp256k1`** `y_parity((a+b)•G)` | $> 2^{124}$ | $\ge 125$ | $> 2^{123}$ | $\ge 124$ | $> 2^{117}$ | $\ge 57$ | `secp256k1_taproot_yParity_unconditional_floors` |
| **Bitcoin `secp256k1`** `LSB(x((a+b)•G))` | $> 2^{125}$ | $\ge 126$ | $> 2^{124}$ | $\ge 125$ | $> 2^{117}$ | $\ge 57$ | `secp256k1_taproot_xLsb_unconditional_floors` |
| **Literal `NIST P-521`** `y_parity((a+b)•G)` | $> 2^{257}$ | $\ge 258$ | $> 2^{256}$ | $\ge 257$ | $> 2^{248}$ | $\ge 102$ | `p521_taproot_yParity_unconditional_floors` |
| **Literal `NIST P-521`** `LSB(x((a+b)•G))` | $> 2^{257}$ | $\ge 258$ | $> 2^{256}$ | $\ge 257$ | $> 9 \cdot 2^{246}$ | $\ge 103$ | `p521_taproot_xLsb_unconditional_floors` |

   Plus `secp256k1_taproot_direct_signMatrix_opNorm_unconditional`, giving direct unweighted $\pm 1$ sign-matrix spectral operator-norm bounds $\le 1 + 4\sqrt{p}(\frac{2}{\pi}\ln p + 1) \le 460\sqrt{p}$ (`y_parity`) and $\le 1 + 3\sqrt{p}(\frac{2}{\pi}\ln p + 1) \le 346\sqrt{p}$ (`LSB(x)`).

---

## Honest Scope Disclosure

* **Forward Key-Tweak Parity vs. Discrete-Log Inversion (ECDLP):** The unconditional lower bounds (exponential `signRank`, `THR_W ∘ RealLTF` weight-sum, and `MAJ_s ∘ RealLTF` / `MAJ_s ∘ evalLTF` gate counts; linear-in-bit-length `UPP` communication depth; concrete `THR_s ∘ THR` gate floors) apply specifically to **forward additive key-tweak parity** $(a, b) \mapsto \mathrm{parity}((a + b)\cdot G)$ (e.g., BIP-32 / BIP-340 / BIP-341 Taproot / MuSig2 two-share scalar tweaking, with total-function convention `false` at the point at infinity $a + b = 0$ because `affPointX 0 = affPointY 0 = 0`), **not** to elliptic-curve discrete-logarithm inversion (ECDLP), which remains open. Note also that the abscissa $x(kG)$ alone does not determine the parity of $k$, since $k$ and $n - k$ have identical abscissas $x(kG) = x((n - k)G)$ and opposite parity for odd prime $n$.
* **Upper Bounds vs. Exact Degree & Root Purity:** The full `E1` Weil formalization proves $L$-polynomial degree upper bounds ($|R| \le 4$ for $\eta \ne 0$, $|R| \le 3$ for $\eta = 0, \xi \ne 0$) and root modulus upper bounds ($|\omega| \le \sqrt{p}$). Exact degree equality and root purity ($|\omega| = \sqrt{p}$) are not separately formalized.
* **Explicit Hasse-Margin Hypotheses on Generic Cofactor-1 Theorems:** `cofactor_one_full_E1_sharp_weil` and `nist_type_a_neg3_full_E1_sharp_weil` explicitly require $p + 1 \le 2n$ and $4p < (2n - (p + 1))^2$ (since prime order and cofactor $1$ alone do not imply $p + 1 \le 2n$ for tiny primes); for both `secp256k1` and `NIST P-521`, all curve, primality, order, and Hasse-margin obligations are discharged unconditionally in the kernel.
* **Cryptographic Scope:** This package establishes specific non-generic sign-rank, `UPP` communication, and depth-2 threshold-circuit (`THR_W ∘ RealLTF`, `MAJ_s ∘ evalLTF`, `THR_s ∘ THR`) lower bounds together with coordinate character-sum and parity-balance bounds on forward additive key-tweak predicates. General ECDLP inversion, arbitrary circuit classes, general cryptographic pseudorandomness, and two-point coupled shifted-curve (`G4`) bounds remain open and outside package scope; the package establishes no attacks on deployed cryptography.

For the full proof architecture and theorem index, see [`PROOF.md`](./PROOF.md).

---

## Package Layout (All `.lean` Files Strictly `< 9,000` Lines)

| File | Lines | Role |
|---|---:|---|
| [`Challenge.lean`](./Challenge.lean) | 1,097 | Pure-Mathlib4 statement interface (verbatim match to `BitcoinTaprootFullE1/Model.lean` with `0` `sorry` in all 80 definitions/types/instances and 27 model theorems, plus `sorry` stubs on the 14 headline theorems) |
| [`Solution.lean`](./Solution.lean) | 239 | Proves all 14 headline theorems with `0` `sorry`, `0` warnings, and exact kernel signature match to `Challenge.lean` |
| [`Audit.lean`](./Audit.lean) | 201 | `#print axioms` + programmatic `Challenge` vs. `Solution` kernel environment check (80 definitions/types/instances, 27 model theorems, 14 headline theorems) |
| [`BitcoinTaprootFullE1.lean`](./BitcoinTaprootFullE1.lean) | 11 | Library root module |
| [`BitcoinTaprootFullE1/Model.lean`](./BitcoinTaprootFullE1/Model.lean) | 848 | Shared curve, Lang character-sum, Pocklington, `secp256k1`, `NIST P-521`, circuit, `UPP`, `signRank`, `sineMask`, and Taproot predicate definitions & setup certificates |
| [`BitcoinTaprootFullE1/WeilCharSumEngine.lean`](./BitcoinTaprootFullE1/WeilCharSumEngine.lean) | 5,102 | Elementary Stepanov–Weil character-sum engine (supplies Hasse quadratic-character bound and prime-modulus orthogonality) |
| [`BitcoinTaprootFullE1/Secp256k1.lean`](./BitcoinTaprootFullE1/Secp256k1.lean) | 417 | Kernel-verified Pocklington `secp256k1_n_prime` and verified zero-inversion Jacobian `secp256k1_n • secp256k1_G = 0` |
| [`BitcoinTaprootFullE1/ECPP.lean`](./BitcoinTaprootFullE1/ECPP.lean) | 809 | Self-contained Goldwasser–Kilian ECPP primality verifier (Ben Carman) |
| [`BitcoinTaprootFullE1/P521.lean`](./BitcoinTaprootFullE1/P521.lean) | 695 | Verified `a = -3` Jacobian `p521_n • p521_G = 0` and 27-step ECPP proof of `Nat.Prime p521_n` (Ben Carman) |
| [`BitcoinTaprootFullE1/LangWeilStage1.lean`](./BitcoinTaprootFullE1/LangWeilStage1.lean) | 8,503 | Stage 1 of full `E1` Lang-twisted Weil bounds: Bombieri (1973) core, universal `a,b`-free trace formulas, ideal factorization, Lang-twisted $c_d = 0$, Newton identities, Fence 1 discharge, and all-$m$ exact Lang sequence |
| [`BitcoinTaprootFullE1/LangWeilStage2.lean`](./BitcoinTaprootFullE1/LangWeilStage2.lean) | 7,614 | Stage 2 of full `E1` Lang-twisted Weil bounds: multi-pole Bombieri–Stepanov engine, Laurent orders, elliptic product formula, Artin–Schreier RR & Galois-descended covers, Fence 2 discharge, cofactor-1 `AddEquiv`, and unconditional full `E1` bounds on `secp256k1` and `NIST P-521` |
| [`BitcoinTaprootFullE1/ForsterMurogaEngine.lean`](./BitcoinTaprootFullE1/ForsterMurogaEngine.lean) | 5,376 | Pure-Mathlib4 Forster (2002) sign-rank, Paturi–Simon (1986) `UPP`, `ZMod` Fourier/Parseval, `|sin θ|` Fourier series, odd-harmonic nuclear-norm staircase `stairConst`, and Hadamard–Muroga LP rounding (`RealThrOfLTF`) |
| [`BitcoinTaprootFullE1/TaprootFloors.lean`](./BitcoinTaprootFullE1/TaprootFloors.lean) | 2,662 | Hankel spectral norm engine, `sineMask`, `absSinMinorant`, exact `oddParitySign` DFT (`≤ (2/π) ln p + 1`), unconditional `secp256k1` balance & equidistribution, unconditional `E1` discharge, and all literal `secp256k1` & `NIST P-521` Taproot circuit floor capstones |
| [`comparator.json`](./comparator.json) & [`formalization.yaml`](./formalization.yaml) | — | Comparator configuration (`enable_nanoda: true`) and Palomar v0.4 metadata |

---

## Building and Auditing

```sh
# 1. Fetch Mathlib4 cache (optional)
lake exe cache get

# 2. Build Challenge (intentional sorry stubs on the 14 headline theorems only)
LEAN_NUM_THREADS=2 lake build Challenge

# 3. Build full library, Solution, and Audit with zero warnings (--wfail)
LEAN_NUM_THREADS=2 lake build --wfail BitcoinTaprootFullE1 Solution Audit

# 4. Run kernel-environment parity and axiom audit
lake env lean Audit.lean
```

Running `lake env lean Audit.lean` prints `[propext, Classical.choice, Quot.sound]` for all 14 headline theorems in `Solution.lean` and finishes with:

```text
Audit OK: all 80 Challenge definitions/types/instances and 27 model theorems match Solution identically with zero sorryAx in Challenge definitions, all 14 headline theorems match Solution identically, and all audited Solution foundations lie strictly in {propext, Classical.choice, Quot.sound}.
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](./LICENSE)).
