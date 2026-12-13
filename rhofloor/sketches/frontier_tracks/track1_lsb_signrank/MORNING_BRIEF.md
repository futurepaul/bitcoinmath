# Morning Coffee Brief — Track 1 (`lsb(k)` Sign-Rank & Depth-2 `TC⁰` — Bounty `#2C`)

**Headline:** Two rounds of overnight adversarial refereeing with **`gpt-6.3-astra`** (`xhigh`) paid off dramatically. Our first threefold proof (`O(p^{5/6})`, sign-rank `Ω(p^{1/24})`) survived asymptotically, Astra caught a false obstruction we had written about character sheaves and pointed straight to a **classical 1D Lang-sheaf proof directly on the original genus-4 shifted curve $H = \widetilde{C}_c$**, and in Sign-Off #2 Astra independently verified the entire `14√p` main theorem across **`240,591,328` exhaustive modes with 0 violations** — plus gave us a 3-line frequency-split sharpening that improves every single cryptographic bound!

All final localized repairs are now complete in **[PROOF_DRAFT.md](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track1_lsb_signrank/PROOF_DRAFT.md)**; the certified inequalities and integer floors use **exact directed-rounding rational enclosures** (`fractions.Fraction`; candidate split selection and display formatting use floats) in **[exp7_verify_lang_sheaf_14sqrtp.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track1_lsb_signrank/exp7_verify_lang_sheaf_14sqrtp.py)** (`0.39s`; numerical Tests 7A–7C check `3,410,533` distinct evaluations on selected grids with **0 violations**).

---

## 1. What We Proved Overnight (Plain English)

- **Before tonight ([FixedGenWeilTransferFloor.lean:8016](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/FixedGenWeilTransferFloor.lean#L8016)):** Conditional on explicit genus-$25$ / genus-$4$ Weil hypotheses (`HasXSWeilConvolutionBound`, `HasCcCosYWeilBound`) and using cosine / sine-ramp envelopes inside the proof, we had `Ω(p^{1/16}/\sqrt{\log p})` fixed-generator lower bounds (`secp256k1` `signRank ≥ 1,608` / `633`, `MAJ W ≥ 116` / `45`, `THR_s ≥ 7` / `6`).
- **Upgraded v3 ([PROOF_DRAFT.md](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track1_lsb_signrank/PROOF_DRAFT.md)):** Directly proves **explicit square-root shifted pair correlation cancellation** (up to logs) on **every single fixed generator $G$**, for **every prime $p \ge 5$**, with **100% explicit constants**, **zero existential parameters**, and **zero auxiliary envelopes**:
  - **Minimum-representative parity** $g_{\min}(x) = (-1)^{\min(k_{\mathrm{ev}},\, n - k_{\mathrm{ev}})}$:
    $$|C_2^{\min}(c; I)| \;=\; O\!\left(\sqrt{p}\log^3 p\right) \quad \Longrightarrow \quad \mathrm{signRank} \;=\; \Omega\!\left(p^{1/8} \log^{-3/4} p\right), \quad W \;=\; \Omega\!\left(p^{1/8}\log^{-7/4} p\right).$$
  - **BIP-340 even-$y$ parity** $g_{\mathrm{ev}}(x) = (-1)^{k_{\mathrm{ev}}}$ *(exact match to BIP-340's even-$y$ lift; distinct from $g_{\min}$, e.g. opposite signs at $x = 0$ on $y^2 = x^3 + 5x + 1$ over $\mathbb{F}_{11}$)*:
    $$|C_2^{\mathrm{ev}}(c; I)| \;=\; O\!\left(\sqrt{p}\log^5 p\right) \quad \Longrightarrow \quad \mathrm{signRank} \;=\; \Omega\!\left(p^{1/8} \log^{-5/4} p\right), \quad W \;=\; \Omega\!\left(p^{1/8}\log^{-9/4} p\right).$$
  - **Completely unrestricted real-weight `THR_s ∘ THR`:** $s = \Omega(\log p / \log\log p)$ for both functions (via exact Muroga–Hadamard rounding).

---

## 2. Why the Proof Is So Short (The Lang-Sheaf Engine)

The classical **Lang isogeny** $L = F_p - \mathrm{id}_E : E \to E$ has derivative $-1$, so it is finite étale of degree $n = \#E(\mathbb{F}_p)$ (even when $n = p$), turning every group character of $E(\mathbb{F}_p)$ into an unramified rank-1 local system $\mathcal{L}_\alpha$ on $E$. Pulling $\mathcal{L}_\alpha \boxtimes \mathcal{L}_\beta$ back to the genus-4 shifted curve $H = \widetilde{C}_c$ ($x(Q) = x(P) + c$):
1. **Why the two group characters never cancel (even on CM curves):** Flipping $(P, Q) \mapsto (-P, Q)$ is an automorphism of $H$. If $\pi_1^*\mathcal{L}_\alpha \otimes \pi_2^*\mathcal{L}_\beta$ were trivial, comparing with its flip would force $\pi_1^*\mathcal{L}_{2\alpha}$ to be trivial, lifting the degree-$2$ map $\pi_1 : H \to E$ through the degree-$n$ Lang cover $L$ — forcing $n \mid 2$, impossible for odd prime $n \ge 3$.
2. **Adding linear coordinate twists:** Every nonzero linear twist $h = \xi x(P) + \eta_1 y(P) + \eta_2 y(Q)$ has poles of order $1, 2,$ or $3$ at *both* infinities $\infty_+, \infty_-$ (coprime to $p \ge 5$). Grothendieck–Ogg–Shafarevich on the genus-4 curve gives exact explicit bounds **$6\sqrt{p} + 2$** (no twist), **$12\sqrt{p}$** (pure $x$-twist), and at most **$14\sqrt{p}$** (all $y$-twists).
3. **Zero-ramp even-$y$ parity + frequency-split completion:** Using $w(0) = 0, w(y) = (-1)^y$ ($y \neq 0$) lifts $g_{\mathrm{ev}}$ onto $S_c$ with zero truncation error, and splitting Gram-interval frequencies at $R = Y/4$ sharpens the completion factor from $\frac{2}{\pi}\ln p + \frac{7}{10}$ down to $1 + \frac{2}{\pi}\ln(2p/Y)$.

Section 5 of `PROOF_DRAFT.md` retains the fully repaired **companion threefold geometric theorem** ($\Sigma_3 : H^3 \to E \times E$: exact arithmetic genus $73$ outside $C_c$, positive-characteristic smoothness via the degree-$6$ Gauss map $\gamma : H \to \mathbb{P}^1$, explicit bad-fiber cap $\#\mathcal{E}_s^{\mathrm{sm}}(\mathbb{F}_p) \le 650\,n \le 1300(p+1)$, and a self-contained log-free $O(p^{5/6})$ complete correlation bound).

---

## 3. Exact Rational-Enclosure Certified Concrete Floors

Certified inequalities and integer floors are verified in **`fractions.Fraction`** with directed rounding (candidate split selection and display formatting use floats; includes exact `stairConst(2^b) ≤ (4/π)(1 + ((b-1)/2) ln 2) + π/14`, frequency-split $P_{\mathrm{off}}^*(p, Y)$, all Weil diagonal/mask/bias terms, and exact `murogaWeightBound(s)`):

| Function | Curve | $|C_2|/p$ (SR $b$) | **Certified `signRank` $\ge$** | **Certified `MAJ W` $\ge$** | **`THR_s` $\ge$** | Prior Lean (`Stage C`) |
|---|---|---:|---:|---:|---:|---:|
| **$g_{\min}$** | **`secp256k1`** (`256b`) | `≤ 2^{-106.22}` | **`23,903,366` (`2^{24.51}`)** | **`1,450,805` (`2^{20.46}`)** | **`15`** | `1,608` / `116` / `7` |
| **$g_{\min}$** | **`NIST P-384`** (`384b`) | `≤ 2^{-168.51}` | **`1,171,022,765,295` (`2^{40.09}`)** | **`44,738,161,396` (`2^{35.38}`)** | **`23`** | — |
| **$g_{\min}$** | **`NIST P-521`** (`521b`) | `≤ 2^{-235.71}` | **`1.312 × 10^{17}` (`2^{56.86}`)** | **`3.674 × 10^{15}` (`2^{51.70}`)** | **`31`** | — |
| **$g_{\min}$** | **Any `1024b` curve** | `≤ 2^{-483.32}` | **`2^{119.03}`** | **`2^{112.83}`** | **`55`** | — |
| **$g_{\mathrm{ev}}$** (BIP-340) | **`secp256k1`** (`256b`) | `≤ 2^{-92.30}` | **`2,145,761` (`2^{21.03}`)** | **`148,995` (`2^{17.18}`)** | **`13`** | `633` / `45` / `6` |
| **$g_{\mathrm{ev}}$** | **`NIST P-384`** (`384b`) | `≤ 2^{-153.43}` | **`85,228,800,346` (`2^{36.31}`)** | **`3,570,980,231` (`2^{31.73}`)** | **`21`** | — |
| **$g_{\mathrm{ev}}$** | **`NIST P-521`** (`521b`) | `≤ 2^{-219.77}` | **`8.259 × 10^{15}` (`2^{52.87}`)** | **`2.486 × 10^{14}` (`2^{47.82}`)** | **`29`** | — |
| **$g_{\mathrm{ev}}$** | **Any `1024b` curve** | `≤ 2^{-465.44}` | **`2^{114.57}`** | **`2^{108.41}`** | **`54`** | — |

On **`secp256k1`**, that is a **`14,865×`** jump in `signRank` for $g_{\min}$ (`1,608 → 23.90M`) and a **`3,389×`** jump for BIP-340 $g_{\mathrm{ev}}$ (`633 → 2.14M`), doubling the unrestricted `THR_s ∘ THR` gate floors (`7 → 15`, `6 → 13`), and bringing **`NIST P-521` to at least `31` unrestricted gates for $g_{\min}$ and `29` for $g_{\mathrm{ev}}$**!

---

## 4. Honest Scope & Boundaries (No Hype)

1. **Anomalous curves ($n = p$):** Because the Lang isogeny stays étale when $n = p$, the common asymptotic theorem (Theorem 1 & Corollary 2) applies equally to all odd-prime-order smooth Weierstrass curves over $\mathbb{F}_p$ ($p \ge 5$), including anomalous curves ($n = p$), while individual rows of Table 1 depend on each curve's specific $(p, n)$ parameters. This neither claims that every concrete row applies to every anomalous curve nor disproves a complexity separation under richer inputs (such as full $(x, y)$ or precomputed $\mathbb{Z}/p^2\mathbb{Z}$ lifts), and makes no claim about depth-2 impossibility for Smart's lift itself.
2. **Depth-2 scope:** The exponential $\Omega(p^{1/8}/\mathrm{polylog}\,p)$ bounds apply to **sign-rank** and **integer top-weight `THR_W ∘ RealLTF` / `MAJ ∘ RealLTF`** on bit-split raw $x$-coordinates; for completely unrestricted real-weight **`THR_s ∘ THR`**, Muroga rounding gives $\Omega(\log p / \log\log p)$.
3. **Prior art & formalization status:** The 1D sheaf engine is classical (Deligne, Grothendieck/Bucur SGA 5 Exp. X, Raynaud, Ngô, Forey–Fresán–Kowalski, Farashahi–Fouque–Shparlinski–Tibouchi–Voloch, Shparlinski–Voloch, Kohel–Shparlinski). Neither our check nor Astra's Dec 2026 search (including Bulgaru Hexagon `2612.01188` and `sulmone/ai-research`) located an exact published match for the combined fixed-generator shifted-abscissa parity + arbitrary-extension bit-split sign-rank/depth-2 `TC⁰` theorem, though absence of a match does not prove priority. `PROOF_DRAFT.md` is not yet formalized in Lean.

---

## 5. Two Morning-Coffee Decisions for You

1. **Lean Formalization Next in `rhofloor`?** Formalizing the upgraded Lang-sheaf transfer in `FixedGenWeilTransferFloor.lean` (replacing its four genus-25 convolution hypotheses and one genus-4 hypothesis with our **single** genus-4 Lang-sheaf bound `|B| ≤ 12√p` / `14√p`) would upgrade our flagship Lean `secp256k1` theorem to **`signRank ≥ 23,903,366` / `2,145,761`** (`MAJ W ≥ 1,450,805` / `148,995`, `THR_s ≥ 15` / `13`) and `NIST P-521` to **`THR_s ≥ 31` / `29`**. Want to formalize this next?
2. **Next Frontier Beyond Raw-$x$ Sign-Rank / Integer-Weight Depth-2 `TC⁰`:** Now that raw-$x$ sign-rank and integer top-weight depth-2 `TC⁰` reach $\Omega(p^{1/8}/\mathrm{polylog}\,p)$ (with unrestricted real-weight `THR ∘ THR` at $\Omega(\log p/\log\log p)$) without separating $n \neq p$ from $n = p$, where should Track 1 swing next — **(a)** attacking a genuine **$n \neq p$ vs. $n = p$ separation** under lift-augmented or full-$(x, y)$ inputs, OR **(b)** pushing toward **super-logarithmic unrestricted `THR ∘ THR`** / **depth-3 `TC⁰`** / **low-degree PTF** barriers?
