# Portfolio & Live Kanban Ledger

Single control plane tracking all frontier research tracks, collaborator modules, paper groupings, Palomar packaging queue, and ranked open fences.

*Last updated: 2026-12-13*

---

## Stage 4 — Shipped / Merged

| Item | Location | Status & Headline Result |
| --- | --- | --- |
| `mul-mc-all-n` | [`releases/mul-mc-all-n/`](releases/mul-mc-all-n/) | Submitted to Palomar (`ph2qnsu7ocl2`, mechanical + editorial review passed, awaiting registry merge); 33p [`paper.pdf`](releases/paper/paper.pdf) live in `futurepaul/math` |
| `apsp-seth-tropical-n3` | [`releases/apsp-seth-tropical-n3/`](releases/apsp-seth-tropical-n3/) | Live in `futurepaul/math`; queued for Palomar submission after `mul-mc-all-n` merges |
| `bitcoin-3338-pq-suite` (+ Ben Carman PRs #1 & #2) | [`bitcoin-3338-pq-suite/`](bitcoin-3338-pq-suite/) | Merged & kernel-verified (`Audit OK`, 2,024 declarations): Goldwasser–Kilian ECPP verifier, unconditional P-521 primality (all 5 giant primes, 76 steps), exact 519-bit MOV & 458-bit twist MOV orders, `srand48` seed provenance, RFC 9380 SSWU `Z = -4`, CM conductor `f = 1` |
| Semaev `S₃`/`S₄` & Mersenne EAC / `M-V8x` (Ben Carman PR #3) | [`rhofloor/RhoFloor/SemaevS3S4Identities.lean`](rhofloor/RhoFloor/SemaevS3S4Identities.lean), [`MersenneSwapAndMV8x.lean`](rhofloor/RhoFloor/MersenneSwapAndMV8x.lean) | Merged & kernel-verified: universal `S₃` étale cubic trace, P-521 Waring rank-5, `S₄` Ferrari resolvent & square discriminant; exact Mersenne swap ranks `M1`/`M2`/`M3`, `M-V8x` folding, Euclidean split-cut floor `ρ ≥ 1/√2` |
| Literal NIST P-521 Unconditional Weil & All-`m` Lang (Ben Carman PR #4) | [`rhofloor/RhoFloor/P521UnconditionalWeil.lean`](rhofloor/RhoFloor/P521UnconditionalWeil.lean), [`P521UnconditionalLang.lean`](rhofloor/RhoFloor/P521UnconditionalLang.lean) | Merged & kernel-verified (`lake build --wfail` exit 0, `7/7` thms strictly `[propext, Classical.choice, Quot.sound]`): exact `addOrderOf p521_G = p521_n`, cofactor-1 `#E_{P-521}(𝔽_p) = p521_n`, sharp Weil bounds (`≤ 4√p` / `≤ 3√p`), and all-`m` Lang exact sequence on literal NIST P-521 |
| Unconditional Semaev `S₃`/`S₄` Dynamic PC & Gröbner-Basis Floors (Ben Carman PR #5) | [`rhofloor/RhoFloor/SemaevPCGroebnerFloor.lean`](rhofloor/RhoFloor/SemaevPCGroebnerFloor.lean) | Merged & kernel-verified (`5,514` L, `lake build --wfail` exit 0, `14/14` headline thms strictly `[propext, Classical.choice, Quot.sound]`): char-$p$ mixed-radix Hard Lefschetz, no-degree-drop dynamic PC / Buchberger / F4 / F5 / XL / Macaulay lockout (zero Fröberg conjectures) + exponential sparse PC monomial-size lower bounds on literal `secp256k1` (`D ≥ 46`/`42`, Macaulay `> 2^{139}`/`> 2^{141}`, size `≥ 1.98×10⁹`/`≥ 1.23×10¹⁷`) and `NIST P-521` (`D ≥ 90`/`75`, Macaulay `> 2^{282}`/`> 2^{271}`, size `≥ 4.82×10¹⁷`/`≥ 1.48×10²¹`), plus free-oracle `m = 2, 3` floors & Alon Combinatorial Nullstellensatz (closes Open Problem #8!) |
| `gf2n-aes-gcm-mc`, `b2-4n-floor-full`, `packages/*` | Top-level & [`packages/`](packages/) | Verified standalone packages (AES/GCM/B-233/B-283 MC, `4n` affine dispersers, BTN crossing width, Razborov–Smolensky, algebraic rigidity/IPS) |

---

## Stage 3 — Flagship Palomar / Paper Packaging Queue (`Astra xhigh` Approved)

| Priority | Track | Standalone Target | Why Flagship | Packaging Requirement |
| :---: | --- | --- | --- | --- |
| **P0** | **Track 13** | [`releases/palomar-queue/truncmul4-mc-8/`](releases/palomar-queue/truncmul4-mc-8/) | Confirmed genuinely new unrestricted `MC(𝔽₂[t]/(t⁴)) = MC(𝔽₂[x]/(x⁴ + 1)) = 8`, 100% Lean 4 kernel with analytic Pfaffian proof | **PACKAGE-READY (Astra-APPROVED):** `lake build --wfail` exit 0, max file 4,841 L, `Challenge`/`Solution`/`Audit` + `comparator.json` + `formalization.yaml` — queued for Palomar after `mul-mc-all-n` merges |
| **P0** | **Track 19** | [`releases/palomar-queue/polarized-mm-sharp-sqrt/`](releases/palomar-queue/polarized-mm-sharp-sqrt/) | Exact pointwise-sharp `c*(n, h, K) = n - ⌊√h⌋` across every field `K` (including `𝔽₂`), matching `D × D` block obstruction, direct `R_{𝔽₂}(MM_{n - ⌊√h⌋}) ≤ 2m` | **PACKAGE-READY (Astra-APPROVED):** `lake build --wfail` exit 0, max file 2,310 L, `Challenge`/`Solution`/`Audit` + `comparator.json` + `formalization.yaml` + `verify_track19.py` — queued for Palomar |
| **P1** | **Track 18 (+ P-521)** | [`releases/palomar-queue/elliptic-weil-unconditional/`](releases/palomar-queue/elliptic-weil-unconditional/) | 100% unconditional elementary sharp Weil bounds (`≤ 4√p` / `≤ 3√p`) on smooth elliptic curves over `𝔽_p` (`p ≥ 5`), NIST `a = -3`, literal `secp256k1`, and literal `NIST P-521` (zero étale cohomology) | **PACKAGE-READY (Astra-APPROVED):** split into `<6,000`-line modules (max 5,873 L), `lake build --wfail` exit 0, `8/8` theorems `Audit OK` including Ben Carman's 27-step ECPP `NIST P-521` capstone — queued for Palomar |
| **P0** | **Track 21 + Track 22 + P-521 ECPP** | [`releases/palomar-queue/bitcoin-taproot-full-e1/`](releases/palomar-queue/bitcoin-taproot-full-e1/) | **100% UNCONDITIONAL** full `E1` (`α ≠ 0` AND `α = 0`) + zero-hypothesis literal Bitcoin `secp256k1` (`signRank > 2^{124}/2^{125}`, `THR_W ∘ RealLTF > 2^{117}`, `THR_s ∘ THR ≥ 57`) & literal `NIST P-521` (`signRank > 2^{257}`, `THR_W ∘ RealLTF > 2^{248}`, `THR_s ∘ THR ≥ 102/103`) Taproot key-tweak circuit floors (zero unproved analytic hypotheses!) | **PACKAGE-READY (Astra-APPROVED):** 13 Lean modules (max 8,503 L), `lake build --wfail` exit 0, `14/14` theorems `Audit OK` + Ben Carman's 27-step ECPP — queued for Palomar |
| **P0** | **Track 15** | [`releases/palomar-queue/det3-mc-7/`](releases/palomar-queue/det3-mc-7/) | `Astra xhigh` confirmed plausibly new unrestricted **`7 ≤ MC(det₃) ≤ 8`**, exact **`MC(det₃\|_{a=0}) = 6`**, and `MC(TruncMul_{n+1}) ≥ MC(TruncMul_n) + 2` (`≥ 2n - 1` standalone, `≥ 2n` conditional on `h4`) | **PACKAGE-READY (Astra-APPROVED):** split into 4 `<8,000`-line modules (max 7,859 L), `lake build --wfail` exit 0, `18/18` theorems `Audit OK` + `comparator.json` + `formalization.yaml` — queued for Palomar |
| **P0** | **Track 23** | `releases/palomar-queue/mm-beyond-half-rm3/` *(packaging now!)* | `Astra xhigh` approved paradigm jump shattering `liminf t/n² = 1/2 → 1` via self-contained `RM(3, N)` quarter-weight dichotomy + separable polar-form span (`f2MMTensorRank (n - Nat.sqrt (cubicSpanDim C.program)) ≤ 3150 * C.mcSize`, single 5,933-line pure-Mathlib4 module!) | **PACKAGING IN FLIGHT (`Astra xhigh` APPROVED):** single `<6,000`-line module ready for `Challenge`/`Solution`/`Audit` Palomar export |

---

## Stage 2 — Lean-Proved & Astra-Approved (19-for-19 Consecutive Sweep)

All files below compile cleanly (`exit 0`, zero warnings, zero `sorry`/`admit`/custom `axiom`/`native_decide`, strictly `[propext, Classical.choice, Quot.sound]`).

| Track | File | Lines | Public Thms | Triage Bucket | Core Result |
| --- | --- | ---: | ---: | --- | --- |
| **Track 23** | [`Track23.lean`](rhofloor/RhoFloor/Frontier/Track23.lean) | 5,933 | 22 | **Graduate (Flagship)** | **Shattered `1/2 → 1` `MM_n` ceiling (`Astra xhigh` approved):** Self-contained `RM(3, N)` quarter-weight dichotomy + shared separable polar-form span proving end-to-end `f2MMTensorRank (n - Nat.sqrt (cubicSpanDim C.program)) ≤ 3150 * C.mcSize` for arbitrary-depth degree-3 & `IsAffineSteppedAbove 3`, factor-2 `≤ 2 * C.mcSize` for `IsAffineSteppedAbove 2`, bounded-rank degree-4 `d₂ + r · d₃`, sharp `2t` linear cubic-erasure coefficient, `MM_{⌊√n⌋}` beating Track 19's sandwich wall via general projection, and exact `MM_{n/2}` on codim-`n²` graphs `{(A, A)}` / `{(A, Aᵀ)}` |
| **Track 21** | [`Track21.lean`](rhofloor/RhoFloor/Frontier/Track21.lean) | 16,336 | 31 | **Graduate (Flagship)** | **100% UNCONDITIONAL full `E1` (`α ≠ 0` AND `α = 0`) Lang-twisted sharp Weil bounds (`≤ 4√p` / `≤ 3√p`)** on all smooth elliptic curves (`p ≥ 5`), cofactor-1 / NIST `a = -3` curves, & literal `secp256k1` via elementary Multi-Pole Bombieri–Stepanov engine (zero étale cohomology; discharges Track 6's & Track 22's `E1` predicate!) |
| **Track 22** | [`Track22.lean`](rhofloor/RhoFloor/Frontier/Track22.lean) | 3,492 | 47 | **Graduate (Bitcoin Flagship w/ Track 21)** | Exponential `E1`-only (zero `G4`!) Taproot key-tweak floors on literal `secp256k1` (`signRank > 2^{124}/2^{125}`, `UPP ≥ 125/126`, `THR_W ∘ RealLTF > 2^{117}`, **`THR_s ∘ THR ≥ 57`**) & parameterized `P-521` (`> 2^{257}`, **`≥ 102/103`**); unconditional 50/50 `y_parity` balance & `LSB(x)` equidistribution; unconditional `≤ 12 √p` additive `G4` via Klein-4 splitting, global `secp256k1` `C_c` disjoint-root/squarefree smoothness, & `E1 → G4` Parseval RMS (`≤ 9 √p`) |
| **Track 15** | [`Track15.lean`](rhofloor/RhoFloor/Frontier/Track15.lean) | 20,481 | 18 | **Graduate (Flagship)** | `Astra xhigh` confirmed plausibly new unrestricted **`7 ≤ MC(det₃) ≤ 8`**, exact **`MC(det₃\|_{a=0}) = 6`**, Rank-2/Trace-0 slices `∈ [6, 7]`, and `MC(TruncMul_{n+1}) ≥ MC(TruncMul_n) + 2` (standalone `2n - 1`, conditional `2n` / `10 ≤ MC(TruncMul₅) ≤ 11` from Track 13's `TruncMul₄ = 8`) |
| **Track 20** | [`Track20.lean`](rhofloor/RhoFloor/Frontier/Track20.lean) | 6,274 | 23 | **Fold / Upgrade (Paper B)** | Complete rectangular `X * Yᵀ` codim-`(b - m + 1)` surjectivity (strictly coupled included!) over every field `K`, exact `minAvoidCodim(2, b, K) = b`, sub-`b` witness `s(s+1)` (`6 < 7` at `(6, 7)`); exact `cover(Q_3⁻¹(0), 𝔽_q) = q² + q` over every `𝔽_q`; universal `𝔽_q` odd-`b` covers & asymptotically optimal `(1 + O(2^{-k})) 2^{2k}` odd-`b` covers over `𝔽₂` (`b = 5 → 20`, full cube `[49, 51]`, `b = 7 → 82`, `b = 9 → 274`) |
| **Track 19** | [`Track19.lean`](rhofloor/RhoFloor/Frontier/Track19.lean) | 3,604 | 21 | **Graduate (Flagship)** | Exact sharp polarized `MM_n` compression `c*(n, h, K) = n - ⌊√h⌋` over all fields `K` + `D²` obstruction; conditional cubic-wire `liminf t/n² ≥ 1/2` |
| **Track 18** | [`Track18.lean`](rhofloor/RhoFloor/Frontier/Track18.lean) | 10,453 | 26 | **Graduate (Flagship)** | 100% unconditional sharp Weil additive exponential-sum bounds (`≤ 4√p` / `≤ 3√p`) on smooth elliptic curves, `a = -3`, & literal `secp256k1` |
| **Track 17** | [`Track17.lean`](rhofloor/RhoFloor/Frontier/Track17.lean) | 6,822 | 38 | **Fold (Papers A & B)** | Hybrid polarized `MM_n` past `n²/2` (superseded by Track 19); exact finite-field codim-1 `X * Yᵀ` classification (`minAvoidCodim(m,m,K) = 2`); odd-`b` hyperbolic covers `∈ [q^{2k}+2, 3·2^{2k-1}]` & exact `b = 3` (`6`, `13`) |
| **Track 16** | [`Track16.lean`](rhofloor/RhoFloor/Frontier/Track16.lean) | 5,837 | 27 | **Fold (Elliptic Arc)** | Unconditional twisted elliptic Bombieri–Stepanov (`g = 2p - 1`), exact Weierstrass gap set & eventual Riemann–Roch equality, and all-`m` Lang exact sequence (`n ∣ m` & `p ∣ m` resolved) |
| **Track 14** | [`Track14.lean`](rhofloor/RhoFloor/Frontier/Track14.lean) | 6,349 | 40 | **Fold (Paper B)** | Exact `𝔽₂` quadratic-sheet covers (`4/3` two-sided vs partition ratio), sharp arbitrary-field `X * Yᵀ` `b - m + 1` cover, multilinear Tao slice-rank `iff`, 3-level `𝔽₁₆` adaptivity |
| **Track 13** | [`Track13.lean`](rhofloor/RhoFloor/Frontier/Track13.lean) | 8,496 | 29 | **Graduate (Flagship)** | Confirmed new exact unrestricted `MC(𝔽₂[t]/(t⁴)) = MC(𝔽₂[x]/(x⁴ + 1)) = 8` 100% in Lean 4 kernel (analytic Pfaffian proof) |
| **Track 12** | [`Track12.lean`](rhofloor/RhoFloor/Frontier/Track12.lean) | 8,257 | 25 | **Fold (Paper A)** | Degree-3 & affine-stepped `MM_n` erasure (`h = 2t`), structured Degree-4 peeling (zero penalty at `r = 1`), exact `c_{4→2}(r) = r + 1` wall |
| **Track 11** | [`Track11.lean`](rhofloor/RhoFloor/Frontier/Track11.lean) | 3,890 | 30 | **Fold (Elliptic Arc)** | Literal `secp256k1` wiring (Hasse, cofactor 1, `x³ + 7 ≠ 0`, 4-shift fiber, `a = -3` support), pure-abscissa `E1`/`G4`, arbitrary-genus Bombieri engine |
| **Track 10** | [`Track10.lean`](rhofloor/RhoFloor/Frontier/Track10.lean) | 2,899 | 49 | **Fold (Paper B)** | Sharp `b = m + 2r` adaptive bilinear surjectivity over every field `K` + `PG(1, q)` non-adaptive wall |
| **Spa Day** | [`SpaDay.lean`](rhofloor/RhoFloor/Frontier/SpaDay.lean) | 5,963 | 19 | **Fold (Exact MC Arc)** | Fourier/Weyl-squaring quadratic rigidity (crediting Yoshimuta & Obuchi), `MC(TruncMul₃) = MC(Cross₃) = 5`, `MC(F2MM₂) = 7` |
| **Track 9** | [`Track9.lean`](rhofloor/RhoFloor/Frontier/Track9.lean) | 6,638 | 69 | **Park (Clean Wall)** | True Affine-MVEE volume optimality on `ℝ^{65}` and 18-guard `ℝ^{258}` walls, polar-cone climber trace bound, `ℝ⁴` Fence 9 |
| **Track 8** | [`Track8.lean`](rhofloor/RhoFloor/Frontier/Track8.lean) | 5,667 | 26 | **Fold (Paper A)** | First degree-3 & unbounded affine-stepped `MM_n` cubic-wire floor (`1/8`), exact three-way Degree-4 Wall (`c*(A_r B_r) = r`) |
| **Track 7** | [`Track7.lean`](rhofloor/RhoFloor/Frontier/Track7.lean) | 3,273 | 57 | **Park (Clean Wall)** | Three-bead echoes, sliding-triangle parabola-determinant geometry, and 3 Rim Walls |
| **Track 6** | [`Track6.lean`](rhofloor/RhoFloor/Frontier/Track6.lean) | 8,118 | 19 | **Fold (Elliptic Arc)** | `secp256k1` non-generic circuit floors (`85.8M` `G4+E1`, `73.8M` `G4`-only, `MAJ ∘ Poly₂ ≥ 13`, `SYM ∘ AND₂ ≥ 166`, compressed-key inheritance), Walls 6A/6B |
| *Tracks 1–5* | [`Track1`–`Track5.lean`](rhofloor/RhoFloor/Frontier/) | 27,870 | — | **Foundation** | Earlier LSB sign-rank, hybrid Plücker, Track 3 bridge, Williams `THR`, and ghosts/Res-XOR foundations |

---

## Stage 1 — Active Frontier Discovery (In Flight)

| Track | Lane | Status | Target |
| --- | --- | --- | --- |
| **Track 24** | Bitcoin / Elliptic `G4` | Active | Unconditional `G4` 4-shift Weil bounds on genus-4 `C_c` (Open Problem #5) |
| **Track 25** | Finite-Field `MC` (Upgrade B6) | Active | Independent audit & Lean formalization of `cave-math/stability/sharing` → unrestricted `MC(GF(2^n)) ≥ 2n + 1` for all `n ≥ 5` (AES `≥ 17`, GCM `≥ 257`, B-233 `≥ 467`, B-283 `≥ 567`) |
| **Track 26** | Bitcoin / `P-521` (Upgrades B9+A2) | Active | Zero-hypothesis literal `NIST P-521` sweep (`isValidP521X` `> 3.6×10^{16}` neurons / `THR ∘ THR ≥ 34`, unconditional generator-averaged `lsb(k)`, literal `P-521` `Track2` `x`-only routers) |
| *Track 3 (Sibling)* | Exact Small-`MC` | Active (separate repo) | `MC(Mul₅) = 13` computer-assisted proof candidate (dual-audited; kernel certification in progress, **10/45** reps kernel-certified) |

---

## Ranked Open Fences Backlog (Impact × Tractability)

1. ~~**Unconditional Literal NIST P-521 Sharp Weil Bound & All-`m` Lang Sequence — DONE & MERGED:**~~ `EllipticWeil.p521_expSum_sharp_weil` is Astra-approved in [`releases/palomar-queue/elliptic-weil-unconditional/`](releases/palomar-queue/elliptic-weil-unconditional/), AND Ben Carman's PR #4 (`P521UnconditionalWeil.lean` + `P521UnconditionalLang.lean`) is verified and merged into `main`!
2. ~~**Formal Single-Module Composition of Track 12 + Track 19 — SUPERSEDED BY TRACK 23!**~~ [`Track23.lean`](rhofloor/RhoFloor/Frontier/Track23.lean) delivers a single-module end-to-end bound with **twice** the ceiling (`n - ⌊√t⌋` instead of `n - ⌊√(2t)⌋`, `1/2 → 1`!).
3. ~~**Full `E1` (`α ≠ 0`) Multi-Pole Bombieri–Stepanov Instance (Track 21) & Zero-Hypothesis Taproot Capstone — SOLVED, PACKAGED & ASTRA-APPROVED!**~~ Both Stage 1 and Stage 2 closed 100% unconditionally in [`Track21.lean`](rhofloor/RhoFloor/Frontier/Track21.lean), AND composed with Track 22 + Ben Carman's `ECPP` into the standalone zero-hypothesis package [`releases/palomar-queue/bitcoin-taproot-full-e1/`](releases/palomar-queue/bitcoin-taproot-full-e1/) (`14/14` theorems `Audit OK`)!
4. **`G4` 4-Point Shift Exponential Sum (Elliptic Arc):** Discharging `G4` unconditionally would make Track 6's `73.8M` / `85.8M` non-generic `secp256k1` circuit lower bounds 100% unconditional inside Lean 4.
5. **Higher-Codimension Rectangular `X * Yᵀ` (`3 ≤ m < b`, Post-Track 20):** Track 20 closed `codim ≤ b - m + 1` unconditionally (including strictly coupled!) and exact `minAvoidCodim(2, b, K) = b`; remaining gap for `3 ≤ m < b` is `[b - m + 2, min(b, (b - m + 1)(b - m + 2))]`.
6. **Exact Lower-Order Term in Odd-`b` Hyperbolic Covers (`b = 2k + 1 ≥ 5`, Post-Track 20):** Track 20 proved exact `q² + q` at `b = 3` over every `𝔽_q` and asymptotically optimal `(1 + O(2^{-k})) 2^{2k}` over `𝔽₂` (`[18, 20]` at `b = 5`); closing `[18, 20]` at `b = 5` and determining `cover(Q_{2k+1}⁻¹(0)) - q^{2k}` for `b ≥ 5` remain open.
7. ~~**Beyond `1/2` in Degree-3 / Degree-4 `MM_n` Cubic-Wire Lower Bounds — SHATTERED TO `1` (Track 23)!**~~ Next frontier: breaking past the worst-case `h = n²` codimension wall (`V₀ = {(0, B)}`) and unstructured degree-4 circuits (multiplying two high-rank quadratic operands).
8. **NIST P-521 Non-Generic Circuit Floors (Track 6 Transfer):** Specialize Track 6's paired-sine / `c = 1/10` floors to literal P-521 (`THR ∘ THR ≥ 34`, `MAJ ∘ Poly₂ ≥ 1,223`, `SYM ∘ AND₂ ≥ 1.49M`) using Ben's P-521 modules.
