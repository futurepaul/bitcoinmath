# Open Problems & Contributor Bounties

Self-contained Lean 4 targets where collaborators (humans or agents) can land clean, non-conflicting PRs against `futurepaul/bitcoinmath`.

### Rules for Every Lean 4 PR
1. **Zero proof holes or trust escapes:** zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `unsafe`/`extern`/`implemented_by`.
2. **Standard axioms only:** every public theorem must pass `#print axioms` with strictly a subset of `[propext, Classical.choice, Quot.sound]`.
3. **Clean build:** zero compiler errors and zero warnings; verify with `lake env lean <YourFile.lean>` (or `lake build Challenge Solution Audit` inside standalone packages).
4. **Honest scope:** every docstring and PR description must state exact hypotheses and avoid overclaiming beyond the formal Lean statement.

---

## Tier 1 — High-Leverage Quick Wins (Ideal First PRs)

### 1. ~~Literal Unconditional NIST P-521 Sharp Weil Bound~~ — **SOLVED & MERGED!**
- **Status:** Solved and merged in BOTH [`releases/palomar-queue/elliptic-weil-unconditional/`](releases/palomar-queue/elliptic-weil-unconditional/) (`EllipticWeil.p521_expSum_sharp_weil`, Astra-approved) AND Ben Carman's merged PR #4 ([`P521UnconditionalWeil.lean`](rhofloor/RhoFloor/P521UnconditionalWeil.lean) + [`P521UnconditionalLang.lean`](rhofloor/RhoFloor/P521UnconditionalLang.lean) in `rhofloor/`). Moving on to Tier 1 #2 and #3!

### 2. Concrete NIST P-521 Non-Generic Circuit Floors (Track 6 Transfer)
- **Context:** [`Track6.lean`](rhofloor/RhoFloor/Frontier/Track6.lean) proves paired-sine and `c = 1/10` plateau floors on `secp256k1` (`MAJ ∘ RealLTF ≥ 5.65M`, `THR ∘ THR ≥ 17`, `MAJ ∘ Poly₂ ≥ 13`, `SYM ∘ AND₂ ≥ 166` + compressed-key inheritance).
- **Goal:** Instantiate the exact same `c = 1/10` theorems on literal NIST P-521 (`p = 2^521 - 1`), certifying the scaled P-521 floors (`THR ∘ THR ≥ 34`, `MAJ ∘ Poly₂ ≥ 1,223`, `SYM ∘ AND₂ ≥ 1.49M`, plus compressed-key inheritance) cleanly in Lean 4.

### 3. ~~Unified Track 12 + Track 19 Degree-3 & Affine-Stepped `MM_n` Composition Module~~ — **SUPERSEDED & SOLVED BY TRACK 23!**
- **Status:** [`Track23.lean`](rhofloor/RhoFloor/Frontier/Track23.lean) (`Astra xhigh` approved) delivers a single-module end-to-end theorem that not only closes the composition gap but **doubles** the ceiling (`f2MMTensorRank (n - Nat.sqrt (cubicSpanDim C.program)) ≤ 3150 * C.mcSize`, lifting `1/2 → 1`!).

---

## Tier 2 — Deep Frontier Problems

### 4. ~~Unconditional `E1` (`α ≠ 0` Lang-Twisted Exponential Sums) on Smooth Elliptic Curves, `secp256k1`, & `NIST P-521`~~ — **SOLVED & PACKAGED!**
- **Status:** Solved (`Astra xhigh` approved in [`Track21.lean`](rhofloor/RhoFloor/Frontier/Track21.lean)) AND composed with Track 22 + Ben Carman's 27-step ECPP into the Astra-approved standalone zero-hypothesis Palomar package [`releases/palomar-queue/bitcoin-taproot-full-e1/`](releases/palomar-queue/bitcoin-taproot-full-e1/) (`14/14` headline theorems `Audit OK`, proving `signRank > 2^{124}/2^{125}`, `THR_s ∘ THR ≥ 57` on literal `secp256k1` and `signRank > 2^{257}`, `THR_s ∘ THR ≥ 102/103` on literal `NIST P-521` with zero hidden analytic hypotheses!).

### 5. ~~Unconditional `G4` 4-Point Shift Exponential Sum (`≤ 12√p` / `≤ 14√p`)~~ — **SOLVED & MERGED (TRACK 24)!**
- **Status:** 100% closed unconditionally in [`Track24.lean`](rhofloor/RhoFloor/Frontier/Track24.lean) (`34,031` L, `Astra xhigh` 0 P0 approved, zero étale cohomology, `49/49` `#print axioms` exact `[propext, Classical.choice, Quot.sound]`, `2,384` kernel-body decls audited): proves sharp all-$m$ `14 p^{m/2} / 12 p^{m/2} / 6 p^{m/2}` bounds for every smooth short Weierstrass curve over $\mathbb{F}_p$ ($p \ge 5$, odd $|E(\mathbb{F}_p)|$, squarefree $H(X)H(X+c)$) and unconditionally discharges `HasLangSheafGenus4Bound secp256k1FixedGen` (definitionally identical to `Track6.HasLangSheafGenus4Bound`, wired to literal `Secp256k1.G`) and `HasCcCosYWeilBound (7/2)` across every nonzero shift $c$, eliminating the last remaining analytic Weil-sheaf hypothesis behind Track 6's `73.8M` / `85.8M` / `132.3M` non-generic discrete-log circuit floors.

### 6. ~~Exact Avoiding Codimension of Rectangular `X * Yᵀ` on the `b = m + 1` Diagonal (`m ≥ 2`)~~ — **SOLVED BY TRACK 46!**
- **Status:** [`Track46Rect.lean`](rhofloor/RhoFloor/Frontier/Track46Rect.lean) (`Neon → Astra → Astra`, `Astra xhigh` approved!) lifted universal surjectivity to `≤ b - m + 4` for ALL `5 ≤ m < b` over every field `K`, **completely closing the entire infinite `m = 5` family (`minAvoidCodim(5, b, K) = b` for all `b ≥ 6`) AND the entire infinite `b = m + 1` diagonal (`minAvoidCodim(m, m + 1, K) = min(m + 1, 6)` for EVERY `m ≥ 2` over EVERY field `K`, pinning the exact break point at `m = 6`!)**, upgrading non-vacuous `𝔽₄`-sound `Res(⊕)` induced bounds on `b = m + 1` (`m ≥ 5`) to `6 / 64 / 4,096`.
- **Remaining Off-Diagonal Extension:** Determine `minAvoidCodim(m, b, K)` for `m ≥ 6, b ≥ m + 2` (first open case: `(6, 8) ∈ [7, 8]`, vs upper-triangular `(b - m + 1)(b - m + 2) = 12`).

### 7. Closing Odd-`b` Hyperbolic Zero-Fiber Covers (`Q_{2k+1}⁻¹(0)`, `b ≥ 5`, Post-Track 46!)
- **Context:** [`Track20.lean`](rhofloor/RhoFloor/Frontier/Track20.lean) proved exact `cover(Q_3⁻¹(0), 𝔽_q) = q² + q`; [`Track31.lean`](rhofloor/RhoFloor/Frontier/Track31.lean) proved exact `cover_linear(Q_5⁻¹(0), 𝔽₂) = 20`; [`Track37.lean`](rhofloor/RhoFloor/Frontier/Track37.lean) proved all-affine `2^{2k} + Ω(2^{2k/3})`; [`Track41Hyperbolic.lean`](rhofloor/RhoFloor/Frontier/Track41Hyperbolic.lean) proved universal `Ω(2^k)` linear `𝔽₂` growth (`≥ 2^{2k} + 2^{k-1} + 2`); and **[`Track46Hyperbolic.lean`](rhofloor/RhoFloor/Frontier/Track46Hyperbolic.lean)** (`Astra xhigh` approved!) proved exact `LGr(b, 2b)` bijection (`75,735` sheets at `b = 5`), eliminated all-affine `dim V_s = 2k + 1` (`M ≤ 2^{2k} + 2^{k-1} + 1`), proved exact symplectic Walsh–Fourier + Hyperbolic Triangle Inequality, and tightened the `Q_5` `n = 19` multiplicity ceiling to **`6 ≤ max_p m(p) ≤ 15`**.
- **Goal:** Rule out or construct a genuinely non-linear 19-sheet affine cover of `Q_5⁻¹(0)` over `𝔽₂` (window `[6, 15]`, full 10-bit cube `[50, 51]`), close `𝔽₃ Q_5 ∈ [88, 91]` / `𝔽₄ Q_5 ∈ [268, 274]`, and sharpen the all-affine asymptotic exponent `2^{2k/3} → 2^k`.

### 8. ~~Semaev `S₃`/`S₄`/`S₅` Complexity, Non-Generic Prime-Field Bounds, & Bounded Quadratic-Extension `Ext-roABP-IPS`/`Ext-PC`~~ — **SOLVED & MERGED (`Ben PRs #5–#9` + `Track 47`)!**
- **Status:** Base Semaev fortresses merged via Ben Carman's PRs #5, #6, #8, & #9 (`SemaevPCGroebnerFloor.lean`, `SemaevRoABPIPSAndSplitFloor.lean`, `SemaevTensorIPSBridge.lean`, `SemaevConstDepthLSTFloor.lean`, `SemaevAdvancedIPSAndS5Floor.lean`, `P521AndSecp256k1UnifiedFortress.lean`), AND the bounded auxiliary-extension frontier is now solved and merged in **[`Track47.lean`](rhofloor/RhoFloor/Frontier/Track47.lean)** (`Neon → Astra → Astra` #4, `Astra xhigh` 0 P0/P1, `33/33` capstone conjuncts): sharp `W · (d+1)^{2t}` / `W · 4^t` `Ext-roABP-IPS` on literal `secp256k1` (`S₃ > 2^{41}`, `S₄ > 2^{28}`, `S₅ > 2^{45}`) & `NIST P-521` (`S₃ > 2^{85}`, `S₄ > 2^{61}`, `S₅ > 2^{98}`), per-side `4^{-t}` chained rectangle freezing (+ `2/9` counterexample), depth-`Δ` `Ext-PC`/`Ext-NS` `2^Δ D` transfer (`S₃/S₄ ≥ 23/21`, `45/38`), plus Mod-2 slice-rank rigidity (`d = 4 > 3`), `Mod-3` Tseitin sequential quadratic extensions (`D + t`), and `MAJ_5` quartic `Ω(m)` dynamic `PC`/static `NS`.
- **Remaining Deep Frontier:** Unrestricted auxiliary-variable proof systems (`Extended Frege` / general `IPS`) and literal `Goldreich4Spec` (`k = 4, AI = 2`, Blueprint 4 Leaf `#4B`).

### 9. ~~Breaking Past `liminf t / n² ≥ 1/2`, `h = n²`, Unstructured `(2, d-2)`, `(3, 3)` Deg-6, & 100% Unstructured `(4, 4)` Deg-8 `MM_n` + All-`(s, k)` Partition-Rank Koszul Rigidity~~ — **SOLVED (`Tracks 23, 30, 35, 36, 39, 42, 44, & 48`)!**
- **Status:** [`Track23.lean`](rhofloor/RhoFloor/Frontier/Track23.lean) shattered `1/2 → 1`; [`Track30.lean`](rhofloor/RhoFloor/Frontier/Track30.lean) escaped `h = n²` to `(5/4) n²`; [`Track35.lean`](rhofloor/RhoFloor/Frontier/Track35.lean), [`Track36.lean`](rhofloor/RhoFloor/Frontier/Track36.lean), & [`Track39.lean`](rhofloor/RhoFloor/Frontier/Track39.lean) conquered arbitrary constant-degree-`D` `(2, d - 2)` `MM_n`; [`Track42.lean`](rhofloor/RhoFloor/Frontier/Track42.lean) & [`Track44.lean`](rhofloor/RhoFloor/Frontier/Track44.lean) conquered 100% unstructured `(3, 3)` deg-6 `MM_n` (`18t³ + t²`); and **[`Track48.lean`](rhofloor/RhoFloor/Frontier/Track48.lean)** (`Neon → Astra → Astra` #6, FIRST-SHOT `Astra xhigh APPROVE`, `4,144` L, `36/36` capstone conjuncts, `562/562` constants) **resolved `WL2B.1` with universal all-`(s, k)` Partition-Rank Koszul Rigidity (`(2^k - 2)s(s+1) + 1`, slashing `k = 3` single-cubic `13 → 7`, Naslund non-vacuity)**, bypassed BOTH Rim Wall 44B and Rim Wall 48A (`3R - 4`) via a sharpened square-free `Q`-ideal theorem (`2(d+p-1)r + 2`) & chronological quadratic-pool cascade to conquer **100% unstructured arbitrary-quartic `(4, 4)` deg-8 `MM_n` & `f2MatSq` using linear cuts only (`B_8(t) = 6t⁵ + 9t⁴ + 4t³ + 7t² + 4t`)**, AND proved zero-log-loss nonlinear variety-cut `MM_n` output non-erasure (`⌈3n²/4⌉ - ∑ d_i`, exact `n² - ∑ d_i` for `n ≤ 3` + Rim Wall 48B).
- **Next Open Frontier:** Exact all-`(n, k)` determinantal minimum degree (`WL48.1`, `2 ≤ k ≤ n - 2`), degree-10 `(5, 5)` mixed `(Q, K)` cascades (`WL48.2`), and escaping constant composition degree / `d₂` toward super-quadratic arbitrary-depth `MC(MM_n)` on the non-natural side of Razborov–Rudich.
