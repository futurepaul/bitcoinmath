# Track 22 Brief — Forward Bitcoin Taproot / BIP-32 Key-Tweak Circuit Floors from `E1` Alone (Zero `G4`) & Attacking Genus-4 `G4`

**Track:** Track 22 (`track22_bitcoin_g4_and_taproot`)  
**Lean Module:** [`RhoFloor/Frontier/Track22.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track22.lean) (3,492 lines, 38 public theorems + 9 public lemmas)  
**Status Report:** [`RhoFloor/Frontier/TRACK22_LEAN_STATUS.md`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/TRACK22_LEAN_STATUS.md)  
**Proof Blueprint:** [`PROOF_DRAFT.md`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track22_bitcoin_g4_and_taproot/PROOF_DRAFT.md)  
**Empirical Verifier:** [`verify_track22.py`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track22_bitcoin_g4_and_taproot/verify_track22.py) (`python3 -W error -B`, exit `0`)

---

## 1. Executive Summary

Track 22 advances our Bitcoin `secp256k1` circuit-lower-bound program simultaneously on two complementary fronts:

### Front A — Exponential Circuit & Communication Floors on Forward Bitcoin Taproot / BIP-32 / MuSig2 Key-Tweak Parity Using ONLY `E1` (ZERO `G4`!)

Consider **forward Taproot / BIP-32 / MuSig2 additive key tweaking**: Alice holds secret key share $a \in \mathbb{Z}/n\mathbb{Z}$ (or a 255-bit share $u \in \{0,1\}^{255}$), Bob holds tweak/share $b \in \mathbb{Z}/n\mathbb{Z}$ (or $v \in \{0,1\}^{255}$), and they want to compute a single public-key parity bit of the tweaked key $(a + b)G$:
- **BIP-340 `y_parity`:** $F_y(a, b) = \mathrm{LSB}(y((a + b)G))$,
- **Abscissa parity `LSB(x)`:** $F_x(a, b) = \mathrm{LSB}(x((a + b)G))$.

Because the truth-table sign matrix $M(a, b) = w(a + b)$ is **Hankel / circulant** on $\mathbb{Z}/n\mathbb{Z}$, discrete Fourier diagonalization over $\mathbb{Z}/n\mathbb{Z}$ reduces its spectral operator norm $\|M\|_{\mathrm{op}}$ directly to the 1D genus-1 exponential sum `E1` (`HasLangSheafEllipticBound` / `HasSecp256k1LangSheafE1`) — **completely bypassing genus-4 `G4`!**

Combining the optimal anti-aliased sine witness $s_p(t) = (-1)^{t.\mathrm{val}}\sin(\pi t.\mathrm{val} / p)$ ($\|s_p\|_A = 1$, zero DC mode, saturating Track 6's Walls 6A and 6B simultaneously on the zero-at-origin witness class) with the symbolic degree-$M_0$ Fourier minorant $L_{M_0}$ ($M_0 = 100$, $\mu \approx 0.63345$), weighted Forster sign-rank, Paturi–Simon `UPP`, dyadic staircase `THR_W ∘ RealLTF`, concrete `PTFFloor.evalLTF`, and Hadamard–Muroga `THR_s ∘ THR` yields **exponential** circuit and linear communication lower bounds **wired directly to Satoshi's concrete `Secp256k1.G`** (with total-function convention `false` at infinity $a + b = 0$), plus parameterized floors on **NIST `P-521`** (`p521_fixedGen_taproot_E1_floors`, parameterized by `[Fact p521_p.Prime]`, `[Fact p521_n.Prime]`, and an abstract `PrimeWeierstrassFixedGen` object):

| Curve & Target | Hypothesis | `signRank` ($\mathbb{Z}/n\mathbb{Z}$) | `UPP` ($\mathbb{Z}/n\mathbb{Z}$) | `signRank` (`Cube b`) | `UPP` (`Cube b`) | `THR_W ∘ RealLTF` / `MAJ_s ∘ evalLTF` | Unrestricted `THR_s ∘ THR` |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **Bitcoin `secp256k1`** `y_parity((a+b)•G)` | **`E1` ONLY** (zero `G4`) | **`> 2^{124}`** | **`≥ 125` bits** | **`> 2^{123}`** | **`≥ 124` bits** | **`> 2^{117}`** | **`≥ 57` gates** |
| **Bitcoin `secp256k1`** `LSB(x((a+b)•G))` | **`E1` ONLY** (zero `G4`) | **`> 2^{125}`** | **`≥ 126` bits** | **`> 2^{124}`** | **`≥ 125` bits** | **`> 2^{117}`** | **`≥ 57` gates** |
| **NIST `P-521`** `y_parity((a+b)G)` *(parameterized)* | **`E1` ONLY** (zero `G4`) | **`> 2^{257}`** | **`≥ 258` bits** | **`> 2^{256}`** | **`≥ 257` bits** | **`> 2^{248}`** | **`≥ 102` gates** |
| **NIST `P-521`** `LSB(x((a+b)G))` *(parameterized)* | **`E1` ONLY** (zero `G4`) | **`> 2^{257}`** | **`≥ 258` bits** | **`> 2^{256}`** | **`≥ 257` bits** | **`> 9 · 2^{246}`** (`≈ 2^{249.17}`) | **`≥ 103` gates** |

In addition, Track 22 proves **100% UNCONDITIONALLY RIGHT NOW** (zero `E1`, zero `G4`, wired directly to concrete `Secp256k1.G`):
- **Exact 50/50 balance of BIP-340 `y_parity(k • G)`:** $\sum_{k=1}^{n-1} (-1)^{y\text{-parity}(k \cdot G)} = 0$, $\#\{\text{even } y\} = \#\{\text{odd } y\} = (n - 1)/2$, and $\sum_{k=1}^{n-1} s_p(y(k \cdot G)) = 0$.
- **Unconditional equidistribution of `LSB(x(k • G))`:** $\left|\sum_{k=1}^{n-1} s_p(x(k \cdot G))\right| \le 3\sqrt{p}$ and $\left|\sum_{k=1}^{n-1} (-1)^{\mathrm{LSB}(x(k \cdot G))}\right| \le 3\sqrt{p}\left(\frac{2}{\pi}\ln p + 1\right) < 345\sqrt{p} < (n - 1) / 2^{119}$.

And under **`E1` alone** (zero `G4`), Track 22 also proves **direct unweighted `±1` operator norms** on concrete `Secp256k1.G`: $\|S_y\|_{\mathrm{op}} \le 1 + 4\sqrt{p}(\frac{2}{\pi}\ln p + 1) < 460\sqrt{p}$ and $\|S_x\|_{\mathrm{op}} \le 1 + 3\sqrt{p}(\frac{2}{\pi}\ln p + 1) < 346\sqrt{p}$ (with zero-count $z_{\mathrm{cnt}} = 0$ proved unconditionally because $y(k\cdot G) \ne 0$ and $x(k\cdot G) \ne 0$ via kernel-verified quadratic non-residuosity of $7 \bmod p$).

### Front B — Attacking `G4` (`HasLangSheafGenus4Bound`), the Final Wall for Unconditional Discrete-Log Floors

On the genus-4 2-shift curve $C_c : y_1^2 = H(x),\; y_2^2 = H(x + c)$, Track 22 proves:
1. **100% Unconditional Universal Klein-Four (`V₄`) Splitting & Exact `12 √p` `G4` Slice:** For EVERY prime $p \ge 5$, EVERY short Weierstrass curve $y^2 = x^3 + ax + b$ (even with $\mathbb{F}_p$-roots or shared-root shifts $\gcd(H(x), H(x+c)) \ne 1$!), EVERY $c \ne 0$, and EVERY $\xi \ne 0$,
   $$\left|\sum_{(x, y_1, y_2) \in C_c(\mathbb{F}_p)} \psi_p(\xi x)\right| \le 0 + 3\sqrt{p} + 3\sqrt{p} + 6\sqrt{p} = 12\sqrt{p},$$
   **matching `HasLangSheafGenus4Bound`'s exact `12 √p` constant**, AND wired directly to concrete `Secp256k1.G` (`secp256k1_2shift_G4_alpha0_beta0_eta0_unconditional`), alongside the unconditional point-count bound $\big||C_c(\mathbb{F}_p)| - p\big| \le 9\sqrt{p}$.
2. **100% Unconditional Disjoint-Root & Squarefreeness Criterion on `secp256k1` (`secp256k1_2shift_globally_smooth`):** Via a universal commutative-ring Bézout identity for $\mathrm{Res}_x(x^3 + b, (x + c)^3 + b) = c^3(c^6 + 27b^2)$ plus a kernel-verified Euler cubic non-residue proof that $-1323$ is NOT a cube mod `Secp256k1.p`, Lean certifies unconditionally that $H(X) = X^3 + 7$ and $H(X + c)$ NEVER share a root over **any** field $K$ of characteristic `Secp256k1.p` (including $\overline{\mathbb{F}}_p$) and have no repeated roots for **any** $c \in \mathbb{F}_p^\times$. Geometrically (by Riemann–Hurwitz, not separately formalized in Lean: $7$ branch values including $\infty$, each contributing $2$ to the ramification divisor, so $2g - 2 = 4(-2) + 7 \cdot 2 = 6 \implies g = 4$), this implies the projective normalization $\widetilde{C}_c$ never degenerates below genus $4$ on `secp256k1`.
3. **Exact `K_η` Fiber Factorization, `η₂ = 0` Splitting (`4 + 10 = 14`), & Sharp `G4 → HasCcCosYWeilBound (7/2)` Bridge:** Reduces `G4` to `FixedGenWeilTransferFloor.HasCcCosYWeilBound (7 / 2)` (sharpening the constant `12` by $24/7 \approx 3.43\times$).
4. **Exact `E1 → G4` Fourier-in-Shift Convolution & Parseval Second-Moment Bridge:** Proves unconditionally that $\widehat{B_\bullet}(\lambda) = A_\alpha(\xi - \lambda, \eta_1) A_\beta(\lambda, \eta_2)$, so under **`E1` ALONE** (zero `G4`!):
   - $\sum_{c \in \mathbb{F}_p} |B_c(\alpha, \beta; \xi, \eta_1, \eta_2)|^2 \le 256 p^2$ for ALL $\alpha, \beta, \xi$ and $\eta_1 \ne 0, \eta_2 \ne 0$ (RMS over $c$ is $\le 16\sqrt{p}$),
   - $\sum_{c \in \mathbb{F}_p} |B_c(\alpha, \beta; \xi, 0, 0)|^2 \le 81 p^2$ for ALL $\alpha \ne 0, \beta \ne 0, \xi$ (RMS over $c$ is **$\le 9\sqrt{p} < 12\sqrt{p}$**, strictly sharper than `G4` on average over shifts!).

---

## 2. Honest Scope & Remaining Fences

1. **Forward Key-Tweak vs. Discrete Log:** Front A's exponential floors (`> 2^{123}` sign-rank, `≥ 57`-gate `THR_s ∘ THR` on `secp256k1`; `> 2^{256}` and `≥ 102` / `103`-gate on `P-521` for `y_parity` / `LSB(x)`) are for **forward Taproot / BIP-32 additive key-tweak parity** $(a, b) \mapsto \mathrm{parity}((a + b)G)$ (with modeling convention `false` at infinity $a + b = 0$), **NOT** for discrete log $x(kG) \mapsto \mathrm{LSB}(k)$. Track 6's discrete-log floors (`73.8M` / `85.8M` / `17`-gate `THR_s ∘ THR`) still require `G4`.
2. **Exact Dependency Boundary of Front A & Track 21 Compatibility:** Track 22 keeps Front A's exponential circuit/communication floors explicitly conditional on **`E1` alone** (`HasSecp256k1LangSheafE1` / `HasLangSheafEllipticBound E`), with **zero `G4`**, because Track 22 stays standalone and does not import `Track21.lean`. Separately, [`Track21.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track21.lean#L16267-L16277) (`secp256k1_full_E1_sharp_weil`, currently under independent review) already provides the concrete `secp256k1` `E1` theorem, and its statement implies Track 22's exact `HasSecp256k1LangSheafE1` via four lossless syntactic conversions (`univ.erase 0` $\leftrightarrow$ `Icc 1 (n-1)`, `Complex.exp` $\leftrightarrow$ `ZMod.stdAddChar`, character factor order, and `if` placement); a small downstream integration module can compose Track 21 and Track 22 directly once Track 21 completes review.
3. **Why 3-Party NOF / `MAJ ∘ Poly_2` Does NOT Follow from `E1` Alone:** Bounding `U^3` (or 3-party NOF discrepancy of $(a, b, c) \mapsto f((a + b + c)G)$) requires uniform control over quadratic phases $e_n(\alpha k^2)$ or 2-step multiplicative Gowers derivatives, whereas `E1` controls linear phases $e_n(\alpha k)$ (`U^2` uniformity). We intentionally did not claim 3-party NOF from `E1` alone.
4. **Remaining `G4` Fences for Full Unconditional Discrete Log:**
   - **Fence B1 (`α = β = 0, η₁ ≠ 0 ∨ η₂ ≠ 0`, `≤ 14 √p`):** Still open unconditionally in Lean (requires Bombieri–Stepanov or Deligne Weil-II on the Artin–Schreier cover $t^p - t = \xi x + \eta_1 y_1 + \eta_2 y_2$ of $C_c$, or on the Kummer-twisted elliptic sheaf $\mathcal{L}_{\psi(\xi x + \eta_1 y)} \otimes \mathcal{L}_{\chi_2(H(x+c))}$ when $\eta_2 = 0$).
   - **Fence B2 (General `α ≠ 0 ∨ β ≠ 0` on `C_c`):** Requires Weil-II purity for the rank-1 étale Lang sheaf pullback $\pi_1^*\mathcal{L}_\alpha \otimes \pi_2^*\mathcal{L}_\beta \otimes \mathcal{L}_{\psi(\xi x + \eta_1 y_1 + \eta_2 y_2)}$ on $C_c$ (beyond `E1`'s Parseval RMS bound, which bounds the $L^2$ average over $c$ rather than the worst-case individual shift $c \ne 0$). See `PROOF_DRAFT.md` §4 for the complete technical blueprint.
