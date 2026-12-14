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

### 5. Unconditional `G4` 4-Point Shift Exponential Sum (`≤ 12√p` / `≤ 14√p`)
- **Context:** Discharging `G4` inside Lean 4 would make the `73.8M` (`G4`-only) and `85.8M` (`G4+E1`) non-generic circuit floors on `secp256k1` in `Track6.lean` completely unconditional.
- **Goal:** Discharge Fence 1 (`L`-polynomiality) and Fence 2 (Bombieri–Stepanov on the fibered genus-4 cover) for the 4-shift sum `G4`.

### 6. Exact Avoiding Codimension of Rectangular `X * Yᵀ` (`5 ≤ m < b`, Post-Track 41!)
- **Context:** [`Track17.lean`](rhofloor/RhoFloor/Frontier/Track17.lean) classified all square cases (`minAvoidCodim(m, m, K) = 2` except `(1, 1)` and `(2, 2, 𝔽₂)`). [`Track20.lean`](rhofloor/RhoFloor/Frontier/Track20.lean) closed `minAvoidCodim(2, b, K) = b` and exhibited the universal sub-`b` avoiding witness of codimension `(b - m + 1)(b - m + 2)` (`6 < 7` at `(6, 7)`). [`Track37Rect.lean`](rhofloor/RhoFloor/Frontier/Track37Rect.lean) closed the entire `m = 3` family (`minAvoidCodim(3, b, K) = b`). [`Track41Rect.lean`](rhofloor/RhoFloor/Frontier/Track41Rect.lean) (`Astra xhigh` approved!) lifted universal surjectivity to `≤ b - m + 3` for ALL `4 ≤ m < b` over every field `K`, **completely closing the entire infinite `m = 4` family (`minAvoidCodim(4, b, K) = b` for all `b ≥ 5`, incl. flagship `(4, 5) = 5` exact!)** and narrowing `(5, 6) ∈ [5, 6]` and `(6, 7) ∈ [5, 6]`.
- **Goal:** Pin down the exact break point of `minAvoidCodim(m, m + 1, K) < m + 1` among `m ∈ {5, 6}` (first open cases: `(5, 6) ∈ [5, 6]` and `(6, 7) ∈ [5, 6]`) over arbitrary fields `K`.

### 7. Closing Odd-`b` Hyperbolic Zero-Fiber Covers (`Q_{2k+1}⁻¹(0)`, `b ≥ 5`, Post-Track 41!)
- **Context:** [`Track20.lean`](rhofloor/RhoFloor/Frontier/Track20.lean) proved exact `cover(Q_3⁻¹(0), 𝔽_q) = q² + q` and odd-`b` upper bounds (`≤ 2^{2k} + 3 · 2^k`). [`Track31.lean`](rhofloor/RhoFloor/Frontier/Track31.lean) proved **exact `cover_linear(Q_5⁻¹(0), 𝔽₂) = 20`** and all-affine `≥ 2^{2k} + 3`. [`Track37.lean`](rhofloor/RhoFloor/Frontier/Track37.lean) proved super-constant all-affine `𝔽₂` growth `2^{2k} + Ω(2^{2k/3})` and universal `𝔽_q` jumps. [`Track41Hyperbolic.lean`](rhofloor/RhoFloor/Frontier/Track41Hyperbolic.lean) (`Astra xhigh` approved!) proved **universal `Ω(2^k)` linear `𝔽₂` growth `≥ 2^{2k} + 2^{k-1} + 2`** (`Q_7 ≥ 70`, `Q_9 ≥ 266`, `Q_{11} ≥ 1042`), four concrete all-affine `𝔽_q` jumps (`𝔽₂₃ Q_5 ≥ 280,209`, `𝔽₅ Q_7 ≥ 15,706`, `𝔽₄ Q_9 ≥ 65,695`, `𝔽₄ Q_{11} ≥ 1,049,205`), and symplectic total isotropy trimming the `Q_5` 19-sheet multiplicity ceiling to `6 ≤ max_p m(p) ≤ 17`.
- **Goal:** Rule out or construct a genuinely non-linear 19-sheet affine cover of `Q_5⁻¹(0)` over `𝔽₂` (full 10-bit cube `[50, 51]`), close `𝔽₃ Q_5 ∈ [88, 91]` / `𝔽₄ Q_5 ∈ [268, 274]`, and sharpen the all-affine asymptotic exponent `2^{2k/3} → 2^k`.

### 8. ~~Semaev `S₃`/`S₄`/`S₅` Complexity & Non-Generic Prime-Field Bounds~~ — **SOLVED & MERGED!**
- **Status:** Solved and merged via Ben Carman's PRs #5, #6, #8, & #9 ([`SemaevPCGroebnerFloor.lean`](rhofloor/RhoFloor/SemaevPCGroebnerFloor.lean), [`SemaevRoABPIPSAndSplitFloor.lean`](rhofloor/RhoFloor/SemaevRoABPIPSAndSplitFloor.lean), [`SemaevTensorIPSBridge.lean`](rhofloor/RhoFloor/SemaevTensorIPSBridge.lean), [`SemaevConstDepthLSTFloor.lean`](rhofloor/RhoFloor/SemaevConstDepthLSTFloor.lean), [`SemaevAdvancedIPSAndS5Floor.lean`](rhofloor/RhoFloor/SemaevAdvancedIPSAndS5Floor.lean), [`P521AndSecp256k1UnifiedFortress.lean`](rhofloor/RhoFloor/P521AndSecp256k1UnifiedFortress.lean)): proves 100% unconditional dynamic PC degree & sparse monomial-size lower bounds on `semaevS3`/`semaevS4`, multi-order `roABP-IPS` sums, unrestricted-mix depth-3 `ΣΠΣ`, constant-depth LST `IPS_lin`, and exact universal `S₅` 4-way border CP tensor rank on `secp256k1` and `NIST P-521` (plus `secp384k1` in `Track29.lean`).
- **Open Extension:** Algebraic proof systems with bounded auxiliary extension variables (beyond direct bit/radix PC and constant-depth `IPS_lin`).

### 9. ~~Breaking Past `liminf t / n² ≥ 1/2`, `h = n²`, Unstructured `(2, d-2)`, & 100% Unstructured `(3, 3)` Deg-6 `MM_n`~~ — **SOLVED (`Tracks 23, 30, 35, 36, 39, 42, & 44`)!**
- **Status:** [`Track23.lean`](rhofloor/RhoFloor/Frontier/Track23.lean) shattered `1/2 → 1`; [`Track30.lean`](rhofloor/RhoFloor/Frontier/Track30.lean) escaped `h = n²` to `(5/4) n²`; [`Track35.lean`](rhofloor/RhoFloor/Frontier/Track35.lean), [`Track36.lean`](rhofloor/RhoFloor/Frontier/Track36.lean), & [`Track39.lean`](rhofloor/RhoFloor/Frontier/Track39.lean) conquered arbitrary constant-degree-`D` `(2, d - 2)` `MM_n`; [`Track42.lean`](rhofloor/RhoFloor/Frontier/Track42.lean) conquered high-contraction-rank `(3, 3)` deg-6 and sealed Rim Wall 42A; and **[`Track44.lean`](rhofloor/RhoFloor/Frontier/Track44.lean)** (first full `Neon → Astra → Astra` track, `3,625` L, `42/42` capstone conjuncts) **completely obliterated Rim Wall 42A via `sliceRank = minKillCodim`**, proving quadratic all-`s` `Λ³ ∧ Λ³ → Λ⁶` Slice-Rank Rigidity (`6s(s+1) + 1`) and **100% unstructured arbitrary-cubic `(3, 3)` deg-6 `MM_n` & `f2MatSq`** (`18t³ + t²`, `t₆ = o(n^{2/3})`), PLUS degree-8 `Λ⁴ ∧ Λ⁴ → Λ⁸` exact `N = 11 → 12`, Rim Wall 44B, `k = 2` vs `k ≥ 3` (`3s + 1`), and **`WL2A.1` resolved (`14`) yielding single-quartic rigidity at `15`**.
- **Next Open Frontier:** Multi-form all-`(s, k)` partition-rank Koszul rigidity (unstructured deg-8 `(4, 4)` & arbitrary constant-degree `D` `MM_n`) and escaping constant composition degree / `d₂` toward super-quadratic arbitrary-depth `MC(MM_n)` on the non-natural side of Razborov–Rudich.
