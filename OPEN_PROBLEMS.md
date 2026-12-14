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

### 6. Exact Avoiding Codimension of Rectangular `X * Yᵀ` (`3 ≤ m < b`)
- **Context:** [`Track17.lean`](rhofloor/RhoFloor/Frontier/Track17.lean) classified all square cases (`minAvoidCodim(m, m, K) = 2` except `(1, 1)` and `(2, 2, 𝔽₂)`). [`Track20.lean`](rhofloor/RhoFloor/Frontier/Track20.lean) closed ALL codim-`(b - m + 1)` rectangular sheets (strictly coupled included!) over every field `K`, proved exact `minAvoidCodim(2, b, K) = b` for all `b ≥ 3`, and exhibited a universal sub-`b` avoiding witness of codimension `(b - m + 1)(b - m + 2)` (`6 < 7` at `(6, 7)`).
- **Goal:** Close the remaining bracket `b - m + 2 ≤ minAvoidCodim(m, b, K) ≤ min(b, (b - m + 1)(b - m + 2))` for `3 ≤ m < b` (first open case: `(m = 3, b = 4)` where probing points to `4`).

### 7. Closing Odd-`b` Hyperbolic Zero-Fiber Covers (`Q_{2k+1}⁻¹(0)`, `b ≥ 5`)
- **Context:** [`Track20.lean`](rhofloor/RhoFloor/Frontier/Track20.lean) proved exact `cover(Q_3⁻¹(0), 𝔽_q) = q² + q` over every finite field `𝔽_q`, universal odd-`b` covers over every `𝔽_q` (`q⁴ + q² + q - 2` at `b = 5`), and asymptotically optimal `(1 + O(2^{-k})) 2^{2k}` odd-`b` covers over `𝔽₂` (`≤ 2^{2k} + 3 · 2^k`, narrowing `b = 5` to `[18, 20]` and full cube to `[49, 51]`, with `b = 7 → 82`, `b = 9 → 274`).
- **Goal:** Determine exact `cover(Q_5⁻¹(0), 𝔽₂) ∈ [18, 20]` (and over `𝔽_q`: `[q⁴ + 2, q⁴ + q² + q - 2]`) and pin down the exact lower-order term `cover(Q_{2k+1}⁻¹(0)) - q^{2k}` for odd `b ≥ 5`.

### 8. ~~Semaev `S₃`/`S₄` Complexity & Non-Generic Prime-Field Bounds~~ — **SOLVED & MERGED!**
- **Status:** Solved and merged via Ben Carman's PR #5 ([`SemaevPCGroebnerFloor.lean`](rhofloor/RhoFloor/SemaevPCGroebnerFloor.lean), `5,514` L, `lake build --wfail` exit 0, `14/14` headline theorems strictly `[propext, Classical.choice, Quot.sound]`): proves 100% unconditional dynamic Polynomial Calculus (Buchberger, F4, F5, XL, Macaulay-matrix under every monomial order, zero Fröberg conjectures) degree AND exponential sparse monomial-size lower bounds directly on literal `semaevS3`/`semaevS4` over `secp256k1` and `NIST P-521`, plus free-oracle `m = 2, 3` work floors and Alon's Combinatorial Nullstellensatz!
- **Open Extension:** Higher-order Semaev `S_m` (`m ≥ 5`) or algebraic proof systems with bounded auxiliary extension variables (beyond direct bit/radix PC).

### 9. ~~Breaking Past `liminf t / n² ≥ 1/2` for Degree-3 / Affine-Stepped `MM_n` Circuits~~ — **SOLVED (`1/2 → 1`) IN TRACK 23!**
- **Status:** Solved and `Astra xhigh` approved in [`Track23.lean`](rhofloor/RhoFloor/Frontier/Track23.lean) (`5,933` L, 22 public theorems: self-contained `RM(3, N)` quarter-weight dichotomy + shared two-argument polar-form separable span yielding `f2MMTensorRank (n - Nat.sqrt (cubicSpanDim C.program)) ≤ 3150 * C.mcSize`, lifting conditional `liminf t / n²` from `1/2 → 1` for `m = o(n^{9/4})`, plus bounded-rank degree-4 `d₂ + r · d₃`).
- **Next Open Frontier:** Pushing past the worst-case `h = n²` codimension wall (`V₀ = {(0, B)}`) for `t > n²` or handling **unstructured** degree-4 circuits (multiplying two high-rank quadratic operands).
