# Track 27 — Bitcoin Projective/Jacobian Genus-0 Jacobi Floors, 2-Party Additively Shared BIP-340 ECDLP, & Public-Key BIP-32/MuSig2/FROST `E1` Corollaries

**Branch:** `track27/secp-projective-and-shared-bip340-ecdlp`  
**Lean 4 Module:** `RhoFloor/Frontier/Track27.lean` (100% unconditional, zero hypotheses, zero `sorry`, zero heavy Era-2 shards)  
**Companion Files:** `PROOF_DRAFT.md`, `verify_track27.py`, `RhoFloor/Frontier/TRACK27_LEAN_STATUS.md`

---

## 1. Mission & Breakthrough Overview

Track 27 turns three fresh Bitcoin-cryptography intuitions into **100% unconditional, zero-hypothesis Lean 4 theorems** wired directly to literal Bitcoin `secp256k1` (`Secp256k1.p`, `Secp256k1.n`, `Secp256k1.G`) and literal `NIST P-521` (`p521_p`, `p521_n`, `p521_G` via Ben Carman's unconditional ECPP proof `P521UnconditionalECPP.p521_n_prime`):

1. **Front A — `libsecp256k1` Projective `(X : Z)` & Jacobian `(X : Y : Z)` Point Validation via Elementary Genus-0 Jacobi Sums (ZERO Stepanov, ZERO Weil, ZERO `G4`):**
   - `libsecp256k1` internally represents curve points in projective `(X : Z)` and Jacobian `(X : Y : Z)` coordinates, where affine x-coordinate validity is $\operatorname{isValidSecpX}(X / Z)$ and $\operatorname{isValidSecpX}(X / Z^2)$ for $y^2 = x^3 + 7$ over $\mathbb{F}_p$ ($p \equiv 1 \pmod 3$, $a = 0$).
   - Because `7` is kernel-verified **not a cube** mod `Secp256k1.p` (`7^{(p-1)/3} ≢ 1 mod p`), $x^3 + 7 \neq 0$ for all $x \in \mathbb{F}_p$, making the curve-membership predicate an exact unweighted $\pm 1$ matrix via the quadratic character $\chi_2(x^3 + 7)$.
   - Under the 1D multiplicative DFT on $\mathbb{F}_p^\times$:
     - **Exact 2/3 vanishing:** whenever $\chi(\beta) \neq 1$ (for a primitive cube root of unity $\beta \in \mathbb{F}_p^\times$), $\widehat{f}(\chi) = 0$ identically!
     - **Genus-0 Jacobi collapse:** on the remaining 1/3 ($\chi = \alpha^3$), $\widehat{f}(\chi)$ collapses via $w = u^3$ into a sum of **3 genus-0 Jacobi sums** $J(\alpha \rho^j, \chi_2)$, giving $|\widehat{f}(\chi)| \le 3\sqrt{p}$ for ALL $p - 1$ characters (using only Mathlib's `MulChar` + `jacobiSum` + elementary Hasse/Gauss-sum norms — ZERO Stepanov, ZERO Weil, ZERO `G4`!).
     - **Spectral norms:** $\|M_{\text{proj}}\|_{\text{op}} \le 3\sqrt{p}$ and $\|M_{\text{jac}}\|_{\text{op}} \le 3\sqrt{2}\sqrt{p}$ (exact $\sqrt{2}$ factor from the 2-to-1 squaring map $Z \mapsto Z^2$).
   - **Concrete Unconditional Floors on Literal `secp256k1`:**
     - **Projective `(X : Z)`:** `signRank > 2^{126}`, `UPP ≥ 127` on `(ZMod p)ˣ`; `signRank > 2^{125}`, `UPP ≥ 126`, `THR_W ∘ RealLTF > 2^{118}`, `MAJ_s ∘ RealLTF / evalLTF > 2^{118}` (510-bit), **`THR_s ∘ THR ≥ 57`** on `Cube 255 × Cube 255`.
     - **Jacobian `(X : Z)`:** `signRank > 2^{125}`, `UPP ≥ 126` on `(ZMod p)ˣ`; `signRank > 2^{124}`, `UPP ≥ 125`, `THR_W ∘ RealLTF > 2^{118}`, `MAJ_s ∘ RealLTF / evalLTF > 2^{118}` (510-bit), **`THR_s ∘ THR ≥ 57`** on `Cube 255 × Cube 255`.

2. **Front B — 2-Party Additively Shared BIP-340 Public-Key ECDLP (`x(k • G) = u + v mod p`) via Track 21 `E1` + Track 22 `sineMask` (ZERO `G4`, ZERO Hypotheses!):**
   - Alice holds $u \in \mathbb{F}_p$ and Bob holds $v \in \mathbb{F}_p$ such that $u + v \equiv x(k \cdot G) \pmod p$ is an x-only BIP-340 public key (with canonical even-$y$ secret key $k \in \{1, \dots, n - 1\}$).
   - **Key witness construction (exact unscaled fiber sums matching `Track27.lean`):** Using Track 22's odd anti-aliased `sineMask p y = (-1)^{y \bmod 2} \sin(\pi y / p)` (exact $L^1$ norm $1$, zero DC) paired with:
     - `sineMask n k` ($L^1 = 1$, $sc = 1$) for **`lsb(k)`** (beating `oddParitySign`'s $L^1 \approx 114$ by >100×, gaining +5 bits of sign-rank!), and
     - `msbSinMask n k = sin(2π k.val / n)` ($L^1 = 1$, $sc = 2$) for the **upper-half predicate `msb(k) := decide (n < 2 * k.val)`** (i.e., $2k > n$, distinct from the highest binary bit of a fixed-width scalar encoding),
     the odd × odd product $s_p(y) \cdot t(k)$ is **invariant** under $(k, y) \mapsto (-k, -y)$! Thus the two points $\{k_e G, -k_e G\}$ in the fiber over $x$ **add constructively** in the unscaled sum to give $W(x) = 2 s_p(y_e) t(k_e) = 2 \sin(\pi y_e / p) \cdot t(k_e)$, while $W(x) = 0$ identically on every non-curve (quadratic non-residue) $x$!
   - Therefore EVERY total Boolean extension $F : \mathbb{F}_p \times \mathbb{F}_p \to \mathrm{Bool}$ (completely unconstrained on invalid/non-curve pairs $u + v$) has weighted Forster witness $M_W(u, v) = W(u + v)$ whose Fourier spectrum is directly controlled by Track 21's **already-proved unconditional `E1`** (`≤ 4√p`, ZERO `G4`!), with unscaled product minorant $m(x) \le |W(x)|$ (`μ_tot = μ² (n-1)/p`, `B_E = 14 μ² √p`).
   - **Concrete Unconditional Floors (BOTH `lsb(k)` AND upper-half `2k > n` `msb(k)`):**
     - **Literal Bitcoin `secp256k1`:** `signRank > 2^{123}` (log₂ `> 123.41`), `UPP ≥ 124` (`ZMod p`); `signRank > 2^{122}` (log₂ `> 122.41`), `UPP ≥ 123`, `THR_W ∘ RealLTF > 3 · 2^{115}` (`> 2^{116}`), `MAJ_s ∘ RealLTF / evalLTF > 3 · 2^{115}` (510-bit), **`THR_s ∘ THR ≥ 57`** (`Cube 255`).
     - **Literal `NIST P-521`** (using `Track21.nist_type_a_neg3_full_E1_sharp_weil` + `P521UnconditionalECPP.p521_n_prime`): `signRank > 2^{255}` (log₂ `> 255.91`), `UPP ≥ 256` (`ZMod p521_p`); `signRank > 2^{254}` (log₂ `> 254.91`), `UPP ≥ 255`, `THR_W ∘ RealLTF > 2^{248}`, `MAJ_s ∘ RealLTF / evalLTF > 2^{248}` (1040-bit), **`THR_s ∘ THR ≥ 102`** (`Cube 520`).

3. **Front C — Public-Key BIP-32 `xpub`, MuSig2 (BIP-327), FROST, & Schnorr Adaptor Re-Indexing Corollaries (ZERO Hypotheses!):**
   - Formalize exact **bijection-invariance transport** (`bijection_transport_opNorm` and `bijection_transport_floors`) showing `HasOpNormLe`, `signRank`, `UPPProtocol.depth`, `ThrOfLTF.weightSum`, `MajOfLTF`, and `RealThrOfLTF` are preserved verbatim under arbitrary bijections `eX : X' ≃ X`, `eY : Y' ≃ Y`.
   - Unconditionally discharge `Track22.HasSecp256k1LangSheafE1` AND prove the matching unconditional `NIST P-521` Taproot key-tweak floors (`p521_taproot_unconditional_floors`).
   - Transport via $P \mapsto c \cdot e^{-1}(P) + q$ onto **literal public-key curve-group domains** (`Secp256k1.affCurve.Point` and `p521_affCurve.Point`, including the identity point `0 = 0 • G` with coordinate projections totalized to `0` at infinity):
     - **BIP-32 `xpub` derivation:** `(P₀, t) ↦ y_parity / LSB(x)(P₀ + t • G)` (`secp256k1`: `2^{124}/2^{125}`, `125/126`, **`57` gates**; `NIST P-521`: full `2^{257}`, `258`, plus restricted `2^{256}`, `2^{248}/9·2^{246}`, **`102/103` gates**).
     - **Fixed-coefficient MuSig2 / FROST / Adaptor:** `(P₁, P₂) ↦ y_parity / LSB(x)(c₁ • P₁ + c₂ • P₂ + Q₀)` for ALL `c₁ ≠ 0, c₂ ≠ 0, Q₀` (`secp256k1`: full `2^{124}/2^{125}`, `125/126` + restricted `2^{117}`, **`57` gates**; `NIST P-521`: full-domain `2^{257}`, `258` on `E × E`; Schnorr adaptor / Lightning PTLC `R' = R + T` on `secp256k1`: full-domain `2^{124}/2^{125}`, `125/126`).

---

## 2. Honest Scope & Boundaries

| Claim / Model | Precise Quantitative Type | Exact Scope & Caveat |
| :--- | :--- | :--- |
| Sign-rank (`signRank`) | **Exponential** (`> 2^{126}`, `> 2^{125}`, `> 2^{123}`, `> 2^{255}`, `> 2^{257}`) | Strict non-generic sign-rank floors for the 2-party split specified in each theorem. |
| `THR_W ∘ RealLTF` & `MAJ_s ∘ RealLTF / evalLTF` | **Exponential** weight-sum / majority gate count (`> 2^{118}`, `> 3·2^{115}`, `> 2^{248}`) | Exponential in security parameter; applies to fixed 2-party bipartition (`Cube 255 × Cube 255` or `Cube 520 × Cube 520`). |
| `UPP` communication (`UPPProtocol.depth`) | **Linear** bit depth (`≥ 127`, `≥ 126`, `≥ 124`, `≥ 256`, `≥ 258`) | Unbounded-error 2-party communication lower bound (linear in input bit-width, NOT exponential). |
| Unrestricted depth-2 `THR_s ∘ THR` (`RealThrOfLTF`) | **Concrete gate floor** (`≥ 57` on `secp256k1`; `≥ 102 / 103` on `NIST P-521`) | Derived via Muroga–Toda–Takasu bound (`s ~ n / log n` asymptotically; concrete `57` / `102` / `103` gates). |
| **Front A input model** | 2-party projective `(X, Z)` or Jacobian `(X, Z)` split (`X / Z` or `X / Z²`) | Does **NOT** imply single-party 1-key affine bit-split `x = x_hi 2^b + x_lo` curve-membership bounds without further reduction. |
| **Front B input model** | 2-party **additively secret-shared** `x(k • G) = u + v mod p` (`u` to Alice, `v` to Bob), ALL total completions `F` | Distinct from **single-key 1-party bit-split** `x(kG) = x_hi 2^b + x_lo`, which still requires genus-4 `G4` (Track 6). The formalized `msb(k)` predicate is the upper-half test `2k > n` (`decide (n < 2 * k.val)`), distinct from the highest binary bit of a fixed-width scalar encoding. Rigorous Forster-with-minorant-error uses denominator `B_M + B_E = (4 + 14 μ²) √p`, giving conservative floors `log₂(sr) > 123.41` (`> 2^{123}`, `≈ 123.417`) on `secp256k1` and `> 255.91` (`> 2^{255}`, `≈ 255.917`) on `NIST P-521` (and `> 122.41` / `> 254.91` on the cubes). |
| **Front C input model** | Public-key group domains `affCurve.Point` (including `∞ = 0 • G` with coordinates totalized to `0` at `∞`), with **explicit tweak `t`** / **fixed nonzero coefficients `c₁, c₂`** | Does **NOT** cover hash-adaptive BIP-32/MuSig2 across SHA-256 / HMAC-SHA512 boundaries (where `t = H(P₀, i)` or `cᵢ = H(L, Pᵢ)` couples both halves through a cryptographic hash). |
