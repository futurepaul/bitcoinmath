# Bitcoin Math

Open-source Lean 4 research monorepo and collaborative workbench spanning **Bitcoin & elliptic-curve cryptography (`secp256k1`, NIST P-521)**, **post-quantum & quantum-query models**, **finite-field & multiplicative complexity**, and **Boolean / algebraic circuit lower bounds**.

Every formal theorem specifies its own circuit/attack model, inputs, and hypotheses, and is kernel-verified in Lean 4 with zero `sorry`, zero `native_decide`, and strictly standard axioms (`[propext, Classical.choice, Quot.sound]`). **Nothing in this repository establishes a zero-day break of deployed cryptography.**

---

## Navigation & Control Plane

| Document | Purpose |
| --- | --- |
| [**PORTFOLIO.md**](PORTFOLIO.md) | **Live Kanban Ledger** — all 21 frontier tracks, merged collaborator PRs, paper groupings, Palomar packaging queue, and ranked Open Fences Backlog |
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
| [**`rhofloor/`**](rhofloor/) | Full working Lean 4 research monorepo: `RhoFloor/Frontier/Track1`–`Track21` + `SpaDay`, merged collaborator modules (`ECPP`, `P521UnconditionalECPP`, `SemaevS3S4Identities`, `MersenneSwapAndMV8x`), `sketches/` derivations & Python/C++ erasers, and `tools/rhofloor-miner/` |
| [**`releases/`**](releases/) | Mirror of polished publications in `futurepaul/math`: `mul-mc-all-n`, `mul-mc-finite-ladder`, `apsp-seth-tropical-n3`, and compiled 33-page [`paper/paper.pdf`](releases/paper/paper.pdf) |

---

## Research Roadmap (4 Active Lanes)

1. **Lane 1 — Elliptic Curves, `secp256k1`, NIST P-521, & Bombieri–Stepanov**
   - *Done & Verified:* Unconditional sharp Weil additive exponential-sum bounds (`≤ 4√p` for `η ≠ 0`, `≤ 3√p` for `η = 0, ξ ≠ 0`) for all smooth short Weierstrass curves over `𝔽_p` (`p ≥ 5`), NIST `a = -3` curves, and literal `secp256k1` ([`Track18.lean`](rhofloor/RhoFloor/Frontier/Track18.lean)); all-`m` Lang exact sequence resolving `n ∣ m` & `p ∣ m` ([`Track16.lean`](rhofloor/RhoFloor/Frontier/Track16.lean)); concrete `secp256k1` non-generic circuit floors (`Track6`, `Track11`); unconditional P-521 ECPP primality, exact MOV orders, Semaev `S₃`/`S₄` identities, and Mersenne EAC swap ranks (PRs #1–#3).
   - *Active Next:* Full `E1` Lang-twisted Weil bounds (`α ≠ 0`, Track 21 WIP); composing `P521UnconditionalECPP` + `Track18` into literal unconditional NIST P-521 sharp Weil bounds; attacking the `G4` 4-point sum fence.
2. **Lane 2 — Matrix Multiplication & Bilinear / Sheet-Cover Complexity**
   - *Done & Verified:* Exact pointwise-sharp polarized `MM_n` compression `c*(n, h, K) = n - ⌊√h⌋` across every field `K` (including `𝔽₂`) with matching `D × D` block obstruction and direct `R_{𝔽₂}(MM_{n - ⌊√h⌋}) ≤ 2m` ([`Track19.lean`](rhofloor/RhoFloor/Frontier/Track19.lean)); complete finite-field codim-1 `X * Yᵀ` classification & exact square `minAvoidCodim(m, m, K) = 2` ([`Track17.lean`](rhofloor/RhoFloor/Frontier/Track17.lean)); universal odd-`b` hyperbolic zero-fiber covers (`≥ q^{2k} + 2`, `≤ 3·2^{2k-1}`, exact `b = 3` covers `6` & `13`); adaptive bilinear surjectivity & multilinear Tao slice-rank `iff` ([`Track10.lean`](rhofloor/RhoFloor/Frontier/Track10.lean), [`Track14.lean`](rhofloor/RhoFloor/Frontier/Track14.lean)).
   - *Active Next:* Strictly coupled rectangular `X * Yᵀ` avoiding codimension (`2 ≤ m < b`) and closing odd-`b` hyperbolic covers (`Q_5⁻¹(0) ∈ [18, 24]`, Track 20 WIP).
3. **Lane 3 — Exact Finite Multiplicative Complexity (`MC`)**
   - *Done & Verified:* Exact unrestricted `MC(𝔽₂[t]/(t⁴)) = MC(𝔽₂[x]/(x⁴ + 1)) = 8` proved 100% inside the Lean 4 kernel with analytic Pfaffian proof ([`Track13.lean`](rhofloor/RhoFloor/Frontier/Track13.lean)); `MC(TruncMul₃) = MC(Cross₃) = 5`, `MC(F2MM₂) = 7` ([`SpaDay.lean`](rhofloor/RhoFloor/Frontier/SpaDay.lean)); `Mul_n` all-`n` ladder (`releases/mul-mc-all-n/`).
   - *Active Next:* Unrestricted `MC(det₃)` & `MC(TruncMul₅)` (Track 15 WIP); sibling `MC(Mul₅) = 13` kernel certification.
4. **Lane 4 — Packaging, Palomar Registry, & Papers**
   - Standalone Palomar-ready exports (`<10,000` lines/file, `Challenge` / `Solution` / `Audit`, Comparator) prepared in isolated `git worktree`s for flagship breakthroughs: **Track 13** (`TruncMul₄ = 8`), **Track 19** (`c = n - ⌊√h⌋`), and **Track 18** (split into two `<6,500`-line modules for unconditional elliptic/`secp256k1` Weil bounds).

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
