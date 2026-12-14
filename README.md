# Bitcoin Math

Open-source Lean 4 research monorepo and collaborative workbench spanning **Bitcoin & elliptic-curve cryptography (`secp256k1`, NIST P-521)**, **post-quantum & quantum-query models**, **finite-field & multiplicative complexity**, and **Boolean / algebraic circuit lower bounds**.

Every formal theorem specifies its own circuit/attack model, inputs, and hypotheses, and is kernel-verified in Lean 4 with zero `sorry`, zero `native_decide`, and strictly standard axioms (`[propext, Classical.choice, Quot.sound]`). **Nothing in this repository establishes a zero-day break of deployed cryptography.**

---

## Highlights & Key Verified Results

### Bitcoin & Elliptic-Curve Cryptography (`secp256k1`, NIST P-521, Post-Quantum)
1. **100% Unconditional Full `E1` Lang-Twisted Sharp Weil Bounds & Zero-Hypothesis Taproot Key-Tweak Circuit Floors on Literal `secp256k1` & `NIST P-521`** ([`releases/palomar-queue/bitcoin-taproot-full-e1/`](releases/palomar-queue/bitcoin-taproot-full-e1/), [`Track21.lean`](rhofloor/RhoFloor/Frontier/Track21.lean), [`Track22.lean`](rhofloor/RhoFloor/Frontier/Track22.lean), [`releases/palomar-queue/elliptic-weil-unconditional/`](releases/palomar-queue/elliptic-weil-unconditional/)) — Elementary zero-étale-cohomology multi-pole Bombieri–Stepanov + divisor-trace formalization proving `‖∑_{k ∈ (ℤ/nℤ)\{0}} exp(2πi α k / n) · exp(2πi(ξ x(kG) + η y(kG))/p)‖ ≤ 4√p` (`η ≠ 0`) and `≤ 3√p` (`η = 0, ξ ≠ 0`) for **EVERY** smooth short Weierstrass curve over `𝔽_p` (`p ≥ 5`), **EVERY** scalar twist `α`, literal `secp256k1`, and literal `NIST P-521` (with Ben Carman's 27-step ECPP proof). Composed end-to-end with **zero hidden analytic hypotheses** to prove exponential sign-rank / weight / `MAJ` lower bounds, linear `UPP` communication bounds, and `THR_s ∘ THR` gate floors on forward Taproot / BIP-32 key-tweak parity `(a, b) ↦ y_parity((a+b)•G)` & `LSB(x((a+b)•G))`: literal `secp256k1` (`signRank > 2^{124}/2^{125}`, `UPP ≥ 125/126`, `THR_W ∘ RealLTF > 2^{117}`, `MAJ_s ∘ evalLTF > 2^{117}`, **`THR_s ∘ THR ≥ 57`**) and literal `NIST P-521` (`signRank > 2^{257}`, `UPP ≥ 258`, `THR_W ∘ RealLTF > 2^{248}`, **`THR_s ∘ THR ≥ 102/103`**), plus exact 50/50 BIP-340 `y_parity` balance and `LSB(x)` equidistribution.
2. **Unconditional Kernel-Verified NIST P-521 Primality, Exact 519-Bit MOV Degree, & Provenance** ([`ECPP.lean`](bitcoin-3338-pq-suite/RhoFloor/ECPP.lean), [`P521UnconditionalECPP.lean`](bitcoin-3338-pq-suite/RhoFloor/P521UnconditionalECPP.lean), [`BitcoinPQShrincsVsP521Floor.lean`](bitcoin-3338-pq-suite/RhoFloor/BitcoinPQShrincsVsP521Floor.lean)) — Self-contained Goldwasser–Kilian ECPP verifier certifying all five giant P-521 primes (76 steps), pinning down the exact 519-bit MOV embedding degree `(n - 1)/4`, 458-bit twist MOV degree, squarefree CM conductor `f = 1`, 1997 `srand48(871002724)` seed provenance, and RFC 9380 SSWU `Z = -4` unique minimality *(with Ben Carman)*.
3. **Unconditional Semaev `S₃`/`S₄` Dynamic Polynomial Calculus & Gröbner-Basis Floors (`secp256k1` & `NIST P-521`)** ([`SemaevPCGroebnerFloor.lean`](rhofloor/RhoFloor/SemaevPCGroebnerFloor.lean), [`SemaevS3S4Identities.lean`](rhofloor/RhoFloor/SemaevS3S4Identities.lean)) — Characteristic-$p$ mixed-radix Hard Lefschetz & Schur-concave restriction bounds proving **100% unconditional** dynamic Polynomial Calculus (Buchberger, F4, F5, XL, Macaulay-matrix under every monomial order, zero Fröberg/semi-regularity conjectures) degree and exponential sparse monomial-size lower bounds directly on literal `semaevS3`/`semaevS4` over `secp256k1` (PC deg `≥ 46`/`≥ 42`, Macaulay width `> 2^{139}`/`> 2^{141}`, sparse size `≥ 1.98×10⁹`/`≥ 1.23×10¹⁷`) and `NIST P-521` (PC deg `≥ 90`/`≥ 75`, Macaulay width `> 2^{282}`/`> 2^{271}`, sparse size `≥ 4.82×10¹⁷`/`≥ 1.48×10²¹`), plus free-oracle `m = 2, 3` work floors and Alon's Combinatorial Nullstellensatz *(Ben Carman, PRs #3 & #5)*.
4. **Exponential Taproot Key-Tweak Circuit Floors (`E1`-Only), Non-Generic `secp256k1` Discrete-Log Floors, & Mersenne Identities** ([`Track22.lean`](rhofloor/RhoFloor/Frontier/Track22.lean), [`Track6.lean`](rhofloor/RhoFloor/Frontier/Track6.lean), [`Track11.lean`](rhofloor/RhoFloor/Frontier/Track11.lean), [`MersenneSwapAndMV8x.lean`](rhofloor/RhoFloor/MersenneSwapAndMV8x.lean)) — Exponential `E1`-only (zero `G4`!) floors on forward Bitcoin Taproot / BIP-32 key-tweak parity `(a, b) ↦ y_parity((a+b)•G)` & `LSB(x((a+b)•G))` (`signRank > 2^{124}/2^{125}`, `UPP ≥ 125/126`, `THR_W ∘ RealLTF > 2^{117}`, **`THR_s ∘ THR ≥ 57`** on literal `Secp256k1.G`; `> 2^{257}` / `≥ 102–103` on parameterized `P-521`), unconditional 50/50 `y_parity` balance & `LSB(x)` equidistribution, unconditional `≤ 12 √p` additive `G4` + global `secp256k1` `C_c` smoothness, concrete `secp256k1` discrete-log floors (`85.8M` `G4+E1`, `73.8M` `G4`-only, `MAJ ∘ Poly₂ ≥ 13`, `SYM ∘ AND₂ ≥ 166`, compressed-key inheritance), and Mersenne EAC swap ranks.
5. **All-`m` Lang Exact Sequence (`secp256k1` & `NIST P-521`) & Quantum / Post-Quantum Migration Bounds** ([`Track16.lean`](rhofloor/RhoFloor/Frontier/Track16.lean), [`P521UnconditionalLang.lean`](rhofloor/RhoFloor/P521UnconditionalLang.lean), [`bitcoin-3338-pq-suite/`](bitcoin-3338-pq-suite/), [`gf2n-aes-gcm-mc/`](gf2n-aes-gcm-mc/)) — Unconditional Lang–Frobenius–Trace exact sequence for every extension degree `m ≥ 1` (resolving `n ∣ m` & `p ∣ m` on both `secp256k1` and literal `NIST P-521`), Shoup/Zhandry black-box bounds, and binary-field MC bounds for AES/GCM/B-233/B-283.

### General Algebraic & Boolean Complexity
1. **Binary Polynomial Multiplication MC Ladder & All-`n` Lower Bounds (`mul-mc-all-n` & `mul-mc-finite-ladder`, 33-Page Paper)** ([`releases/mul-mc-all-n/`](releases/mul-mc-all-n/), [`releases/mul-mc-finite-ladder/`](releases/mul-mc-finite-ladder/), [`paper.pdf`](releases/paper/paper.pdf)) — Our flagship Palomar-submitted formalization establishing all-`n` multiplicative complexity lower bounds for `Mul_n` over `𝔽₂` (bounded-depth linear, super-`log*`, and algebraic-degree regimes) plus the kernel-certified finite ladder (`MC(Mul₂) = 3`, `MC(Mul₃) = 6`, `MC(Mul₄) = 9`, `MC(Mul_{4×5}) = 11`, unconditional `MC(Mul₅) ≥ 12`, quadratic-wire `MC(Mul₅) = 13`).
2. **Exact Unrestricted `MC(𝔽₂[t]/(t⁴)) = MC(𝔽₂[x]/(x⁴ + 1)) = 8`, Unrestricted `7 ≤ MC(det₃) ≤ 8`, & `MC(TruncMul_n) ≥ 2n`** ([`Track13.lean`](rhofloor/RhoFloor/Frontier/Track13.lean), [`Track15.lean`](rhofloor/RhoFloor/Frontier/Track15.lean)) — Plausibly new unrestricted arbitrary-depth binary multiplicative complexity results proved 100% inside the Lean 4 kernel (zero external SAT/C++ oracles): exact `MC(TruncMul₄) = MC(CycMul₄) = 8` via an analytic Pfaffian proof, unrestricted **`7 ≤ MC(det₃) ≤ 8`** and exact **`MC(det₃|_{a=0}) = 6`** across all 3 `GL₃(𝔽₂) × GL₃(𝔽₂)` orbits via a 5-way penultimate-gate kernel dichotomy, and `MC(TruncMul_{n+1}) ≥ MC(TruncMul_n) + 2` (standalone `≥ 2n - 1`, lifting Track 13 to `MC(TruncMul_n) ≥ 2n` and `10 ≤ MC(TruncMul₅) ≤ 11`).
3. **Exact Pointwise-Sharp Polarized `MM_n` Compression `c*(n, h, K) = n - ⌊√h⌋` Over Every Field `K`** ([`Track19.lean`](rhofloor/RhoFloor/Frontier/Track19.lean)) — Removes Strassen's large-field restriction (working over every field `K`, including `𝔽₂`), matches the exact `D × D` block obstruction at `codim = D²`, yields direct `R_{𝔽₂}(MM_{n - ⌊√h⌋}) ≤ 2m` without cubing, and lifts conditional degree-3 / affine-stepped `MM_n` cubic-wire lower bounds to `liminf t/n² ≥ 1/2`.
4. **Complete Rectangular `X * Yᵀ` Surjectivity, Exact `q² + q` Hyperbolic `Q_3` Covers, & Asymptotically Optimal Odd-`b` Sheet Covers** ([`Track20.lean`](rhofloor/RhoFloor/Frontier/Track20.lean), [`Track17.lean`](rhofloor/RhoFloor/Frontier/Track17.lean), [`Track14.lean`](rhofloor/RhoFloor/Frontier/Track14.lean), [`Track10.lean`](rhofloor/RhoFloor/Frontier/Track10.lean)) — Proves ALL codim-`(b - m + 1)` rectangular `X * Yᵀ` sheets (strictly coupled included!) surjective over every field `K`, exact `minAvoidCodim(2, b, K) = b` and `minAvoidCodim(m, m, K) = 2` (`(2, 2, 𝔽₂)` sole `m ≥ 2` codim-1 exception), sub-`b` rectangular witnesses (`6 < 7` at `(6, 7)`), exact `cover(Q_3⁻¹(0), 𝔽_q) = q² + q` over every finite field `𝔽_q`, asymptotically optimal `(1 + O(2^{-k})) 2^{2k}` odd-`b` covers over `𝔽₂` (`b = 5 → 20`, full cube `[49, 51]`), and the multilinear Tao slice-rank `iff`.
5. **Full-Basis `4n` Dispersers, Tropical APSP/SETH, & Affine-MVEE Walls** ([`b2-4n-floor-full/`](b2-4n-floor-full/), [`releases/apsp-seth-tropical-n3/`](releases/apsp-seth-tropical-n3/), [`Track9.lean`](rhofloor/RhoFloor/Frontier/Track9.lean)) — Explicit `4n` affine disperser lower bounds, tropical `n³` APSP/SETH circuit reductions, and true Affine-MVEE volume optimality on `ℝ^{65}` and `ℝ^{258}` two-crown walls.

---

## Navigation & Control Plane

| Document | Purpose |
| --- | --- |
| [**PORTFOLIO.md**](PORTFOLIO.md) | **Live Kanban Ledger** — all 22 frontier tracks, merged collaborator PRs, paper groupings, Palomar packaging queue, and ranked Open Fences Backlog |
| [**OPEN_PROBLEMS.md**](OPEN_PROBLEMS.md) | **Open Problems & Contributor Bounties** — concrete, self-contained Lean 4 targets ready for PRs (with exact axiom & verification rules) |
| [**PROOF.md**](PROOF.md) | Proof boundaries and standalone `Challenge` / `Solution` / `Audit` verification procedure |
| [**periodic_table_of_circuits.html**](periodic_table_of_circuits.html) | Interactive visual map of circuit classes, thresholds, and verified bounds across this repository |

> **Relationship to [`futurepaul/math`](https://github.com/futurepaul/math):** `futurepaul/bitcoinmath` is our live, public working superset (including active WIP frontier tracks, Bitcoin/NIST curve formalizations, and collaborator PRs). `futurepaul/math` holds only polished standalone papers and registry packages for general mathematical publication outside the Bitcoin community. *(The former `mathadjacent` repository is now consolidated under [`packages/`](packages/).)*

---

## Repository Map

| Directory | Contents |
| --- | --- |
| [**`bitcoin-3338-pq-suite/`**](bitcoin-3338-pq-suite/) | Standalone Lean 4 package: `secp256k1` & NIST P-521 arithmetic, quantum query & post-quantum migration models, **Goldwasser–Kilian ECPP verifier (`ECPP.lean`)**, unconditional P-521 primality & exact 519-bit MOV / 458-bit twist MOV orders (`P521UnconditionalECPP.lean`), `srand48` seed provenance & RFC 9380 SSWU `Z = -4` (`BitcoinPQShrincsVsP521Floor.lean`) |
| [**`gf2n-aes-gcm-mc/`**](gf2n-aes-gcm-mc/) | Standalone Lean 4 package: multiplicative complexity of binary-field multiplication (AES, GCM, B-233, B-283) |
| [**`b2-4n-floor-full/`**](b2-4n-floor-full/) | Standalone Lean 4 package: full-basis circuit lower bounds, explicit `4n` affine dispersers, and original curve pullback floors |
| [**`packages/`**](packages/) | Consolidated standalone verified packages (formerly `mathadjacent`): `crossing-width-free-fermion` (BTN swap-tensor crossing floors), `algebraic-rigidity-and-ips`, `b2-4n-floor`, `b2-superlinear-distinctness`, `razborov-smolensky-ac0p` |
| [**`rhofloor/`**](rhofloor/) | Full working Lean 4 research monorepo: `RhoFloor/Frontier/Track1`–`Track22` + `SpaDay`, merged collaborator modules (`ECPP`, `P521UnconditionalECPP`, `P521UnconditionalWeil`, `P521UnconditionalLang`, `SemaevS3S4Identities`, `SemaevPCGroebnerFloor`, `MersenneSwapAndMV8x`), `sketches/` derivations & Python/C++ erasers, and `tools/rhofloor-miner/` |
| [**`releases/`**](releases/) | Mirror of polished publications in `futurepaul/math` (`mul-mc-all-n`, `mul-mc-finite-ladder`, `apsp-seth-tropical-n3`, 33-page [`paper/paper.pdf`](releases/paper/paper.pdf)) plus **5 Astra-approved standalone packages** in [`releases/palomar-queue/`](releases/palomar-queue/) (`truncmul4-mc-8`, `polarized-mm-sharp-sqrt`, `elliptic-weil-unconditional`, `det3-mc-7`, `bitcoin-taproot-full-e1`) |

---

## Research Roadmap (4 Active Lanes)

1. **Lane 1 — Elliptic Curves, `secp256k1`, NIST P-521, & Bombieri–Stepanov**
   - *Done & Verified:* **100% unconditional full `E1` Lang-twisted sharp Weil bounds (`α ≠ 0` AND `α = 0`, `≤ 4√p` / `≤ 3√p`)** for all smooth short Weierstrass curves over `𝔽_p` (`p ≥ 5`), NIST `a = -3` curves, and literal `secp256k1` via our elementary multi-pole Bombieri–Stepanov engine ([`Track21.lean`](rhofloor/RhoFloor/Frontier/Track21.lean), [`Track18.lean`](rhofloor/RhoFloor/Frontier/Track18.lean), [`releases/palomar-queue/elliptic-weil-unconditional/`](releases/palomar-queue/elliptic-weil-unconditional/), [`P521UnconditionalWeil.lean`](rhofloor/RhoFloor/P521UnconditionalWeil.lean)); **100% unconditional dynamic Polynomial Calculus / Gröbner-basis degree & exponential sparse monomial-size lower bounds** against Semaev `S₃`/`S₄` index calculus on literal `secp256k1` and `NIST P-521` ([`SemaevPCGroebnerFloor.lean`](rhofloor/RhoFloor/SemaevPCGroebnerFloor.lean), PR #5); exponential `E1`-only Taproot / BIP-32 key-tweak parity floors (`signRank > 2^{124}/2^{125}`, `UPP ≥ 125/126`, `THR_W ∘ RealLTF > 2^{117}`, **`THR_s ∘ THR ≥ 57`** on `secp256k1`; `> 2^{257}` / `≥ 102–103` on parameterized `P-521`), unconditional `≤ 12 √p` additive `G4` via Klein-4 splitting, & global `secp256k1` `C_c` disjoint-root smoothness ([`Track22.lean`](rhofloor/RhoFloor/Frontier/Track22.lean)); all-`m` Lang exact sequence on `secp256k1` & `P-521` ([`Track16.lean`](rhofloor/RhoFloor/Frontier/Track16.lean), [`P521UnconditionalLang.lean`](rhofloor/RhoFloor/P521UnconditionalLang.lean)); concrete `secp256k1` discrete-log floors (`Track6`, `Track11`); unconditional P-521 ECPP primality, exact MOV orders, Semaev `S₃`/`S₄` identities, and Mersenne EAC swap ranks (PRs #1–#5 merged).
   - *Active Next:* Discharging the remaining `G4` slices (`α = β = 0, η ≠ 0` and general `(α, β)` — Track 24); unconditional literal NIST P-521 single-key `isValidP521X`, generator-averaged `lsb(k)`, & `Track2` `x`-only routers (Track 26).
2. **Lane 2 — Matrix Multiplication & Bilinear / Sheet-Cover Complexity**
   - *Done & Verified:* Exact pointwise-sharp polarized `MM_n` compression `c*(n, h, K) = n - ⌊√h⌋` across every field `K` (including `𝔽₂`) with matching `D × D` block obstruction and direct `R_{𝔽₂}(MM_{n - ⌊√h⌋}) ≤ 2m` ([`Track19.lean`](rhofloor/RhoFloor/Frontier/Track19.lean)); complete rectangular `X * Yᵀ` codim-`(b - m + 1)` surjectivity (strictly coupled included!) over every field `K`, exact `minAvoidCodim(2, b, K) = b`, sub-`b` witness `s(s+1)` (`6 < 7` at `(6, 7)`), exact `cover(Q_3⁻¹(0), 𝔽_q) = q² + q` over every `𝔽_q`, and asymptotically optimal `(1 + O(2^{-k})) 2^{2k}` odd-`b` hyperbolic covers over `𝔽₂` (`b = 5 → 20`, full cube `[49, 51]`, `b = 7 → 82`, `b = 9 → 274`) ([`Track20.lean`](rhofloor/RhoFloor/Frontier/Track20.lean), [`Track17.lean`](rhofloor/RhoFloor/Frontier/Track17.lean)); adaptive bilinear surjectivity & multilinear Tao slice-rank `iff` ([`Track10.lean`](rhofloor/RhoFloor/Frontier/Track10.lean), [`Track14.lean`](rhofloor/RhoFloor/Frontier/Track14.lean)).
   - *Active Next:* Higher-codimension rectangular `X * Yᵀ` (`3 ≤ m < b`, first open case `(3, 4)`) and exact `cover(Q_5⁻¹(0), 𝔽₂) ∈ [18, 20]` / lower-order term `cover(Q_{2k+1}⁻¹(0)) - q^{2k}`.
3. **Lane 3 — Exact Finite Multiplicative Complexity (`MC`)**
   - *Done & Verified:* Exact unrestricted `MC(𝔽₂[t]/(t⁴)) = MC(𝔽₂[x]/(x⁴ + 1)) = 8` proved 100% inside the Lean 4 kernel with analytic Pfaffian proof ([`Track13.lean`](rhofloor/RhoFloor/Frontier/Track13.lean)); unrestricted **`7 ≤ MC(det₃) ≤ 8`**, exact **`MC(det₃|_{a=0}) = 6`**, and `MC(TruncMul_{n+1}) ≥ MC(TruncMul_n) + 2` (lifting to `≥ 2n` and `10 ≤ MC(TruncMul₅) ≤ 11`) ([`Track15.lean`](rhofloor/RhoFloor/Frontier/Track15.lean)); `MC(TruncMul₃) = MC(Cross₃) = 5`, `MC(F2MM₂) = 7` ([`SpaDay.lean`](rhofloor/RhoFloor/Frontier/SpaDay.lean)); `Mul_n` all-`n` ladder (`releases/mul-mc-all-n/`).
   - *Active Next:* Packaging `det3-mc-7` + single-module Track 13/15 `TruncMul_n ≥ 2n` bridge; sibling `MC(Mul₅) = 13` kernel certification.
4. **Lane 4 — Packaging, Palomar Registry, & Papers**
   - All **5 flagship standalone Palomar-ready exports** (`<10,000` lines/file, `Challenge` / `Solution` / `Audit`, Comparator, Astra-approved) are now live in [`releases/palomar-queue/`](releases/palomar-queue/): [`bitcoin-taproot-full-e1/`](releases/palomar-queue/bitcoin-taproot-full-e1/) (Track 21 + Track 22 + Ben's P-521 ECPP zero-hypothesis capstone), [`truncmul4-mc-8/`](releases/palomar-queue/truncmul4-mc-8/) (Track 13), [`polarized-mm-sharp-sqrt/`](releases/palomar-queue/polarized-mm-sharp-sqrt/) (Track 19), [`elliptic-weil-unconditional/`](releases/palomar-queue/elliptic-weil-unconditional/) (Track 18 + NIST P-521 capstone), and [`det3-mc-7/`](releases/palomar-queue/det3-mc-7/) (Track 15: `7 ≤ MC(det₃) ≤ 8`, exact `MC(det₃|_{a=0}) = 6`, `MC(TruncMul_{n+1}) ≥ MC(TruncMul_n) + 2`).

---

## Building, Auditing, & Contributing

### Standalone Packages
Each standalone package (`bitcoin-3338-pq-suite/`, `gf2n-aes-gcm-mc/`, `b2-4n-floor-full/`, `packages/*`, `releases/*`) pins its Lean toolchain and Mathlib revision:

```sh
cd bitcoin-3338-pq-suite
lake exe cache get
LEAN_NUM_THREADS=2 lake build Challenge Solution Audit
```

### Single-File Frontier Modules (`rhofloor/`)
Check any frontier track cleanly without triggering a full monorepo rebuild:

```sh
cd rhofloor && lake env lean RhoFloor/Frontier/Track19.lean
```

### Contributing (PRs Welcome!)
See [**OPEN_PROBLEMS.md**](OPEN_PROBLEMS.md) for scoped Lean 4 targets. All Lean PRs must pass:
- Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `unsafe`/`extern`, zero compiler warnings.
- `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`.
- Isolated worktrees (`git worktree add`) recommended for parallel branches.
