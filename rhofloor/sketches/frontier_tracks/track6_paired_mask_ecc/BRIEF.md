# Track 6 Brief: Dim the Ambiguous Pixels — Anti-Aliased Paired-Mask `secp256k1` Sign-Rank, Raph-Levien Plateau & Bombieri–Stepanov `(U_z, B_z)` Foundation

**Track:** Track 6 (`track6_paired_mask_ecc`)  
**Lean Module:** [`RhoFloor/Frontier/Track6.lean`](../../../RhoFloor/Frontier/Track6.lean) (`8,117` lines, `0` errors, `0` warnings, `0` `sorry`, `0` custom `axiom`, `0` `native_decide`)  
**Lean Status:** [`RhoFloor/Frontier/TRACK6_LEAN_STATUS.md`](../../../RhoFloor/Frontier/TRACK6_LEAN_STATUS.md)  
**Python Erasers:** [`exp1_antialias_optimizer.py`](exp1_antialias_optimizer.py), [`exp2_exact_certs_and_lang_uz_bz.py`](exp2_exact_certs_and_lang_uz_bz.py), [`exp3_raph_levien_c01_certs.py`](exp3_raph_levien_c01_certs.py)

> **Model Scope Disclosure (`PrimeWeierstrassFixedGen`):** All curve-observable theorems in `Track6.lean` are proved over the abstract fixed-generator curve record `E : PrimeWeierstrassFixedGen p n` (imported from `RhoFloor.FixedGenWeilTransferFloor`, which abstracts opposite-point symmetry, valid-`x` coverage, cubic non-vanishing on `𝔽_p`, and the 4-element shift fiber; it is not yet wired to the literal elliptic-curve group homomorphism on Bitcoin's concrete generator `G`). Likewise, `secp256k1_langPolyU_B_foundation` takes `E : PrimeWeierstrassFixedGen Secp256k1.p Secp256k1.n` together with explicit `(ha0 : E.a_c = 0)` and `(hb7 : E.b_c = 7)` hypotheses. All analytic Lang-sheaf exponential-sum bounds (`HasLangSheafGenus4Bound`, `HasLangSheafEllipticBound`, `HasLangSheaf4ShiftBound`) are taken strictly as explicit theorem hypotheses (zero custom axioms).

---

## 1. Core Story (Plain English)

In Track 1 (`Track1.lean`), the raw BIP-340 even-$y$ parity observable $g_{\mathrm{ev}}(x) = (-1)^{k_{\mathrm{ev}}(x)}$ was lifted to $\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$ via two sharp-edge $\pm 1$ parity masks, paying **two** lifted-mask Fourier $\ell_1$ penalties: $L_c(p) \approx 113.7974$ (for $y$-parity) and $L_c(n) \approx 113.7974$ (for $k$-parity) — a paired lifted-mask $\ell_1$ norm of $L_c(p) L_c(n) \approx 12,949.85$, multiplying 2-shift correlation errors by $L_c(p)^2 L_c(n)^2 \approx 1.6770 \times 10^8$ and capping Track 1's certified `secp256k1` sign-rank floor at `2,145,761` (`MAJ ∘ RealLTF ≥ 148,995`, `THR ∘ THR ≥ 13`).

Track 6 replaces the hard-edged $\pm 1$ parity mask on $\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$ with the **paired-sine anti-aliased witness**
$$T(x) = s_n(k) s_p(y) = (-1)^{k+y}\sin(\pi k / n)\sin(\pi y / p)$$
(zero off the curve $V \subset \mathbb{F}_p$), which dims pixels near the sign-flip boundaries ($k \approx 0, n$ and $y \approx 0, p$) without ever reversing a sign, collapsing the lifted-mask Fourier $\ell_1$ norm on $\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$ from `12,949.85` all the way down to **`1`**.

Paul Miller then asked two sharp questions inspired by Raph Levien's GPU anti-aliasing / Bézier coverage filters:

1. **Can we recover the $+62\%$ lost light between $T^2$ (continuum curve-valid mean $1/4$) and $|T|$ (continuum curve-valid mean $4/\pi^2 \approx 0.4053$)?**
   **YES — MASSIVELY!** Using the exact truncated trigonometric minorant
   $$0 \le L_{M_0}(\theta) := \frac{2}{\pi}\!\left(1 - \frac{1}{2M_0 + 1}\right) - \frac{4}{\pi}\sum_{m=1}^{M_0}\frac{\cos(2m\theta)}{4m^2 - 1} = \frac{4}{\pi}\sum_{m=1}^{M_0}\frac{1 - \cos(2m\theta)}{4m^2 - 1} \le |\sin\theta|$$
   (symbolic for arbitrary $M_0$ via `FixedGenWeilTransferFloor.abs_sin_fourier_trunc_le`), together with a 1-line diagonal variance bound $D_{M_0}^2 \le (1/4 - c^4)\mathbf{1}_V + D_{\mathrm{sq}} - 2c^2 D_{M_0}$ and frequency-split interval completion `PStar(p, 2^b)`, we push the conditional Bitcoin `secp256k1` BIP-340 even-$y$ floors far past Astra's `37M / 2.4M / 16 / 7` projection.

2. **Can smoother Raph-Levien plateau kernels beat the pure paired sine — and where are the exact anti-aliasing walls?**
   We proved **BOTH two exact unconditional conservation walls AND a real Lean-certified Raph-Levien plateau breakthrough!**
   - **Wall 6A (Uniform-Grid Light-to-Fourier-Mass Wall):** Among all origin-vanishing 1D parity-sign-agreeing masks $w : \mathbb{Z}/q\mathbb{Z} \to \mathbb{R}$ and all axis-vanishing (possibly non-separable!) 2D parity-sign-agreeing kernels $W : \mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z} \to \mathbb{R}$ ($n, p \ge 3$ odd),
     $$\frac{\frac{1}{np}\sum_{k \ne 0, y \ne 0}|W(k,y)|}{\|W\|_A} \le \frac{\cot(\pi/(2n))}{n}\cdot\frac{\cot(\pi/(2p))}{p},$$
     with **exact equality** attained by $s_n \otimes s_p$ and its positive scalar multiples.
   - **Wall 6B (Zero-Crossing Flattening Wall):** For *every* kernel $w : \mathbb{Z}/m\mathbb{Z} \to \mathbb{R}$ vanishing at $0$ (mandatory for every odd mask),
     $$\sum_{\alpha \ne 0} \bigl|\widehat{|w|}(\alpha)\bigr| \ge \frac{1}{m}\sum_{t \in \mathbb{Z}/m\mathbb{Z}} |w(t)|.$$
     No plateau can push the relative off-DC Fourier $\ell_1$ mass of $|w|$ below `1`, and `sineMask` already saturates `1`.
   - **Crucial Scope Distinction — Why Paul's `c = 1/10` Raph-Levien Plateau STILL Wins on Circuits!**
     Wall 6A optimizes only the uniform-grid ratio $\mathbb{E}[|W|]/\|W\|_A$, whereas concrete circuit certificates also depend on **peak amplitude $B$**, **Gram diagonals**, **higher-order collision terms ($B^8$)**, and **bias**. Flattening each factor via $r_q(t) = s_q(t)(11/10 + \frac{1}{5}\cos(2\pi t/q)) = (-1)^t(\sin(\pi t/q) + \frac{1}{10}\sin(3\pi t/q))$ drops the peak to $9/10$ per factor ($B = 0.81$ paired — cutting 3-party collision terms by $0.81^8 \approx 0.1853$, a **$5.4\times$ reduction!**) at lifted Fourier $\ell_1$ cost $A = 1.21$, while raising the positive minorant $Q_{10000}(\theta) = (1.1 + 0.2\cos 2\theta)L_{10000}(\theta)$ whole-box mass from `0.2026` to **`> 0.21635`**! In Lean 4, this strictly beats the pure paired sine on:
     - **`G4`-only `signRank`:** `65,250,000 → 73,800,000` (`+13.1%`, nearly `2×` Astra's `37M`!),
     - **`G4`-only `MAJ ∘ RealLTF`:** `5,200,000 → 5,650,000` (`+8.7%`),
     - **4-shift `MAJ ∘ Poly₂` (under `4-shift + G4`, zero `E1`):** `11 → 13` on `(46, 46, 163)` (and `12` on `(47, 47, 161)`),
     - **4-shift `SYM ∘ AND₂` (under `4-shift + G4`, zero `E1`):** `113 → 166` on `(46, 46, 163)` (and `129` on `(47, 47, 161)`),
     - **Compressed Bitcoin Key `(x, y_parity)` 4-shift inheritance (any party `j₀ : Fin 3`):** **`MAJ ∘ Poly₂ ≥ 13`**, **`SYM ∘ AND₂ ≥ 166`**, **`3-NOF ≥ 4`**!
   - *(Note on `c = 0.15` / `c = 0.20` continuum tradeoffs: at `c = 0.15`, the 1D peak is $29\sqrt{29}/180 \approx 0.867610$ and the 1D continuous $L^2$ variance of $|p_c(\theta)|$ around its mean drops by $\approx 32\%$ relative to pure sine, giving `+15%` Python `G4`-only sign-rank (`75.04M` vs `65.32M`) and `+0.12%` Python `G4 + E1` sign-rank (`85.97M` vs `85.86M` at `c = 0.20`) before Wall 6A dominates past `c = 0.20`; in Lean `raphLevien_2harm_plateau_properties` proves the exact factorization, sign-preservation on $[-1/3, 1]$, and peak $\le 9/10$ at $c = 1/5$ via $512/675 < 81/100$, while `raphLevien_c01_abs_le` proves exact peak $\le 9/10$ at $c = 1/10$.)*

### Exact Lean-Certified Floors vs Outward-Rounded Python Calculations (`secp256k1` over `PrimeWeierstrassFixedGen`)

| Observable, Witness & Explicit Analytic Hypotheses | Split | Lean-Certified Floors (`Track6.lean`) | Sharper Python Outward-Rounded Calc. |
|---|---|---|---|
| Track 1 raw `g_ev` (`G4 + E1`) | `(209, 46)` / `(210, 45)` | `signRank ≥ 2,145,761` · `MAJ ∘ RealLTF ≥ 148,995` · `THR ∘ THR ≥ 13` | — |
| Astra projection `T²` (`G4` only / `4-shift + G4`) | `(196, 59)` | *(projection: `> 37M / > 2.4M / 16 / MAJ ∘ Poly₂ ≥ 7`)* | — |
| **Pure paired-sine `|T|` minorant (`G4` ONLY, zero `E1`)** | `(197, 58)` (SR) / `(196, 59)` (LTF, THR) | **`signRank ≥ 65,250,000`** · **`MAJ ∘ RealLTF ≥ 5,200,000`** · **`THR ∘ THR ≥ 16`** | `SR ≥ 65,314,599` |
| **Raph-Levien `c = 1/10` plateau `T_{1/10}` (`G4` ONLY, zero `E1`)** | `(197, 58)` | **`signRank ≥ 73,800,000`** · **`MAJ ∘ RealLTF ≥ 5,650,000`** · **`THR ∘ THR ≥ 16`** | Lean rational encl.: `SR ≥ 73,843,800` · `LTF ≥ 5,659,750` (float est.: `73,867,606` / `5,663,041`) |
| **Pure paired-sine `|T|` minorant (`G4 + E1`)** | `(197, 58)` | **`signRank ≥ 85,800,000`** · **`MAJ ∘ RealLTF ≥ 7,750,000`** · **`THR ∘ THR ≥ 17` (NEW RECORD!)** | `SR ≥ 85,846,410` |
| **Compressed key `(x, y_parity)` `0x02`/`0x03` (`G4 + E1`, either party)** | `(197, 58)+1` | **`signRank ≥ 85,800,000`** · **`MAJ ∘ RealLTF ≥ 7,750,000`** · **`THR ∘ THR ≥ 17`** | — |
| **Pure paired-sine 4-shift (`4-shift + G4`, zero `E1`)** | `(47, 47, 161)` | **`MAJ ∘ Poly₂ ≥ 11`** · **`SYM ∘ AND₂ ≥ 113`** · **`3-NOF ≥ 4`** | — |
| **Raph-Levien `c = 1/10` 4-shift (`4-shift + G4`, zero `E1`)** | `(46, 46, 163)` & `(47, 47, 161)` | **`MAJ ∘ Poly₂ ≥ 13`** (`12` on `(47,47,161)`) · **`SYM ∘ AND₂ ≥ 166`** (`129`) · **`3-NOF ≥ 4`** | — |
| **Compressed key `(x, y_parity)` 4-shift (`4-shift + G4`, any party `j₀`)** | `(46, 46, 163)+1` | **`MAJ ∘ Poly₂ ≥ 13`** · **`SYM ∘ AND₂ ≥ 166`** · **`3-NOF ≥ 4`** | — |
| **Bonus `g_min` single-cosine `|cos|` minorant (`G4 + E1`)** | `(197, 58)` | **`signRank ≥ 132,300,000`** · **`MAJ ∘ RealLTF ≥ 10,390,000`** · **`THR ∘ THR ≥ 17`** | `SR ≥ 132,423,775` · `LTF ≥ 10,400,451` |

---

## 2. First Lean 4 Milestone Toward Discharging `HasLangSheafGenus4Bound` (Bombieri–Stepanov `(U_z, B_z)` Algebra — 100% Unconditional)

For **every** odd prime $p \ge 3$ (and odd-order curves $p \ge 5$), **every** short Weierstrass curve $H(Y) = Y^3 + aY + b$ over $\mathbb{F}_p$, and **every** field extension $K / \mathbb{F}_p$, we prove completely unconditionally in Lean 4:
- **Exact monicity & degree (`langPolyU_monic_and_natDegree`):** $U_z(Y) = H(Y)(H(Y)^{(p-1)/2} + 1)^2 - (z + Y^p + Y)(Y^p - Y)^2 \in K[Y]$ is **monic of exact degree $2p + 1$** (leading $Y^{3p}$ terms cancel identically).
- **Exact `𝔽_p`-fixed-factor stripping (`langPolyU_double_root_of_nonsquare`, `langPolyU_fixed_factor_strip_deg_n`):** Every $y \in \mathbb{F}_p$ with $H(y)$ a non-square is a root of $U_z(Y)$ of **multiplicity at least two** independent of $z$ (higher multiplicity can occur, e.g. over $\mathbb{F}_7$ with $H(X)=X^3+3, n=13, z=y=0$, where $y=0$ is a triple root). On every odd-order `E : PrimeWeierstrassFixedGen p n`, the $z$-independent polynomial $F_{\mathrm{ns}}(Y) = \prod_{\chi(H(y))=-1}(Y - y)^2$ of degree $2p + 1 - n$ divides $U_z(Y)$, leaving a monic primitive Lang-fiber polynomial $U_z^{\mathrm{prim}}(Y)$ of exact degree **$n$**.
- **Exact Lang-isogeny clearing identity (`langPolyU_iff_lang_x_eq`):** For $P = (Y, W) \in E(K)$ with $Y^p \ne Y$, $x(\mathrm{Frob}(P) - P) = z \iff U_z(Y) = 0$.
- **Universal Ordinate-Square Identity & 100% Quadratic-Twist Killing (`langPolyU_ordinate_square_identity`, `langPolyU_admits_twist_roots`, `langPolyB_kills_all_twist_leakage`):** For any $Y, z \in K$ with $Y^p \ne Y$ and $U_z(Y) = 0$, setting $\lambda_0 = (H(Y)^{(p-1)/2}+1)/(Y^p-Y)$ and $R = \lambda_0(Y^p - z) - H(Y)^{(p-1)/2} \in K$, we prove $H(Y) \cdot R^2 = H(z)$ unconditionally.
  - Whenever **$H(z) \ne 0$**: if $H(Y)$ is a non-square, then $H(z)$ is also a non-square (showing $U_z$ alone leaks quadratic-twist roots), AND adjoining a root $S \in K$ of $B_z(S) = (S^p - S)^2 - H(z) = 0$ forces $R \ne 0$ and lifts $Y$ to a genuine $K$-rational curve point $P = (Y, (S^p - S)/R) \in E(K)$ with $\mathrm{Frob}(P) - P = (z, S^p - S)$ — killing 100% of twist leakage whenever $H(z) \ne 0$!
  - *(Why $H(z) \ne 0$ is necessary: Astra exhibited the counterexample over $\mathbb{F}_{25} = \mathbb{F}_5[t]/(t^2 - 2)$ with $H(X) = X^3 + 1$, $Y = 4 + 2t$, $z = 3 + 2t$ where $R = H(z) = 0$, so $H(z) \ne 0$ is genuinely required to rule out division by $R = 0$.)*

---

## 3. Sharpest Remaining Fence

All algebraic, Fourier, anti-aliasing, spectral/circuit reduction theorems, and $(U_z, B_z)$ Lang-isogeny clearing/twist-killing theorems are **100% unconditional in Lean 4**, while the concrete numerical `secp256k1` floors depend explicitly on the stated analytic hypotheses (`G4`, `E1`, or `4-shift + G4`). The sharpest remaining fences are:
1. **Bombieri–Stepanov Steps 2–4 (Discharging `HasLangSheafGenus4Bound` in Lean without étale cohomology):** wire `PrimeWeierstrassFixedGen` to the literal elliptic-curve group homomorphism $k \mapsto kG$ on `secp256k1`, build the 2-shift coupled function field over $z_0 = r^p - r, z_1 = r^p - r + c$, and formalize the Stepanov auxiliary polynomial + Bombieri Galois-twist descent to deduce the sharp $14\sqrt{p}$ bound directly in Lean 4.
2. **Breaking Past `~10^8` on `secp256k1` Sign-Rank:** While peak-flattening plateaus ($c = 1/10$) gain $+13\%$ under `G4`-only and $+18\%$ on 4-shift `MAJ ∘ Poly₂`, across the explored paired-mask witness families (pure paired sine and low-harmonic plateaus) the `G4 + E1` Forster sign-rank estimates remain near `~8.6 × 10^7` *(note: neither Wall 6A nor Wall 6B proves a numerical circuit-certificate ceiling, since circuit bounds also depend on peak amplitude, Gram diagonals, and bias)*; pushing toward `p^{1/4} ≈ 2^{64}` requires either a fundamentally different witness family or moving beyond Forster's `√(|X||Y|)/‖M‖_op` bound / the `p^{1/2}` Gram exponent.
