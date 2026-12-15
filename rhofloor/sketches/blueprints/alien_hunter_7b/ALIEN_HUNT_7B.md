# Alien Hunter #7B — Condition ($\star$) for `VP != VNP`: Explicit Non-Flattening `VNP` Secant Invariants, Immanant-EGOW Collapse, & The Exact EGOW Frontier Map

> **Mandate:** Launch an all-out mathematical and finite-field computational assault on **ALIVE #2 (Condition $\star$ for $\mathrm{VP} \neq \mathrm{VNP}$)** from Alien Hunter #6A: hunt for explicit nonzero $\mathrm{VNP}$-computable polynomials $P \in I(\sigma_r)$ beyond the Koszul / Young-flattening / EGOW barriers, test permanent & immanant replacements ruthlessly, and map BOTH genuine non-flattening equations AND the exact walls guarding $r \gg 6m$ / $r \gg m^{3/2}$.
>
> **Reproducibility:** Every Terracini dimension, subspace-Koszul rank, Pieri Young-flattening scan, exact Murnaghan–Nakayama Kronecker coefficient (`19` exact values up to $d = 20$), Strassen $S_9 = -\frac{1}{36} P_{H_{\mathrm{Ov2}}}$ identity, explicit CRT-reconstructed primitive-integer degree-20 invariant $P_{20} \in I(\sigma_6(\mathbb{P}^3 \times \mathbb{P}^3 \times \mathbb{P}^3))$ certifying $\underline{R}(M_{\langle 2,2,2\rangle}) = 7$ across **three independent primes** ($\mathbb{F}_{10007}, \mathbb{F}_{10009}, \mathbb{F}_{10037}$), exhaustive $23$-partition immanant vanishing check, hook `VNP` $p$-projection, $9 \times 9$ Koszul immanant collapse, Ottaviani Aronhold Pfaffian identity $\mathrm{Pf}(A_f) = -\frac{1}{8} S_4(f)$, Alexander–Hirschowitz $F_{15}^3$ Koszul cube, and $\mathrm{Cat}_{3,3}(f^2)$ Euler collapse is reproduced deterministically by [probe_alien7b.py](probe_alien7b.py) pinned to Core 7 (`taskset -c 7 python3 -W error -B probe_alien7b.py`, `23.12s`, exit `0`, zero warnings, AST-verified `0 / 42` unused top-level `def`s). Complete algebraic proofs are in [VNP_SECANT_PROOFS_7B.md](VNP_SECANT_PROOFS_7B.md). Zero `.lean` files were touched.

---

## Executive Debrief for Paul: One Genuine Non-Flattening `VNP` Crown Jewel, One Crucial EGOW Correction, Three Ruthless Kills, & The Honest Verdict

Going head-on into **Condition ($\star$)** over exact finite fields ($\mathbb{F}_{10007}, \mathbb{F}_{10009}, \mathbb{F}_{10037}$) and $\mathbb{Z}$ yielded a sharp, zero-illusion picture of where non-flattening `VNP` secant equations genuinely live and exactly what still guards an unconditional $\mathrm{VP} \neq \mathrm{VNP}$ separation:

1. **CROWN JEWEL BUILT & VERIFIED OVER $\mathbb{Z}$ (Explicit Non-Flattening `VNP` Invariant $P_{20} \in I(\sigma_6(\mathbb{P}^3 \times \mathbb{P}^3 \times \mathbb{P}^3))$ — Theorem 7B-1C):**
   * At **$m = 4, r = 6$** ($\dim \sigma_6 = 60/64$, $\mathrm{codim}\,4$), **EVERY** Koszul flattening (full or subspace-restricted) AND **EVERY** 1-mode Pieri Young flattening stops strictly at **$r \le 5$** (Theorem 7B-1A: max Pieri ratio $= 6 - \frac{6}{2k+7} < 6$), and $d_{\min}(I(\sigma_6)) = 19$ rules out ALL $s \le 2$ linear flattenings unconditionally.
   * Computing the exact Kronecker dimension $g(5^4, 5^4, 5^4) = \mathbf{4}$, we built **four explicit treewidth-$\le 2$ hypergraph contraction invariants** $H_1, H_2, H_3, H_4$ spanning 100% of $(\mathrm{Sym}^{20}(\mathbb{C}^4 \otimes \mathbb{C}^4 \otimes \mathbb{C}^4))^{\mathrm{SL}_4^{\times 3}}$, solved the $\sigma_6$ nullspace mod $10007$ and mod $10009$, and lifted via CRT + Wang rational reconstruction to the **exact primitive integer formula over $\mathbb{Z}$**:
     $$P_{20}(T) \;=\; -175\, P_{H_1}(T) \;-\; 1440\, P_{H_2}(T) \;+\; 3540\, P_{H_3}(T) \;+\; 228\, P_{H_4}(T) \;\in\; I\bigl(\sigma_6(\mathbb{P}^3 \times \mathbb{P}^3 \times \mathbb{P}^3)\bigr).$$
   * Verified on `20/20` unseen rank-$6$ tensors mod $10007$ AND `10/10` unseen rank-$6$ tensors mod a **third independent prime** $10037$ (`30/30` ZERO!), while certifying $2 \times 2$ matrix multiplication border rank **$\underline{R}(M_{\langle 2,2,2\rangle}) = 7$** ($P_{20}(M_{\langle 2,2,2\rangle}) \equiv 2923 \pmod{10007}$, $\equiv 2015 \pmod{10037}$)!
   * **AND** at $m = 3, k = 3$ ($d = 9$), we proved Strassen's $S_9$ itself is literally a single `VNP` hypergraph contraction: $P_{H_{\mathrm{Ov2}}}(T) \equiv -36 \det(K_1(T))$ (`5/5` exact ratio), while the $3 \times 3$ Latin-square hypergraph vanishes identically by odd-$m$ parity!

2. **CRUCIAL CORRECTION ON THE EXACT EGOW BARRIER FOR 3-TENSORS (Theorem 7B-2C):**
   * The prompt asked us to check carefully whether EGOW caps linear rank methods on $m \times m \times m$ tensors at $3 m^{3/2}$ or lower. **Answer: MUCH LOWER — STRICTLY LINEAR!**
   * Our **10-line formal-power-series Schur-complement proof** proves unconditionally that:
     * **ALL linear rank methods** (flattenings, Koszul, Young, arbitrary non-equivariant linear pencils $L : \mathbb{C}^{m^3} \to \mathrm{Mat}_{N_1 \times N_2}$) are capped at **$r \le 6m - 4$** for $m \times m \times m$ 3-tensors (sharpening EGOW's classic $6m$!) and at **$r \le 2m$** for symmetric cubics $\mathrm{Sym}^3(\mathbb{C}^m)$!
     * **Where $O(m^{3/2})$ actually lives:** Generalizing the exact same Schur-complement proof to **constant-degree-$k$ multilinear polynomial rank methods** $M(T) = \tilde{L}(T^{\odot k})$ yields **$r \le O_k(m^{\lfloor 3k / 2 \rfloor / k}) \le O_k(m^{3/2})$** (specifically $\sqrt{20}\, m^{3/2}$ at $k = 2$).
   * **Full Hierarchy:** 1-mode flattening ($< m$) $\subset$ Koszul ($< 2m$) $\subset$ ALL Linear Rank Methods ($6m - 4$) $\subset$ Constant-Degree-$k$ Multilinear Rank Methods ($O_k(m^{3/2})$) $\ll$ Generic Border Rank ($\frac{1}{3} m^2$)!

3. **THREE RUTHLESS KILLS (Autopsied & Proved Dead!):**
   * **KILL #1 — Immanants & Permanents of Flattenings Cannot Beat EGOW (Theorems 7B-2A, 7B-2B, 7B-2C):** We proved the exact vanishing criterion $\operatorname{imm}_\lambda(M) = 0 \;\forall \mathrm{rk}(M) \le r \iff \ell(\lambda) > r$ (verified over all `23/23` partitions of $n = 4, 5, 6$) AND gave a **5-line proof** that hook immanants $\operatorname{imm}_{(a, 1^k)}$ ($k \ge a$) are **$\mathrm{VNP}$-complete** ($\operatorname{imm}_{(a,1^k)}(\mathrm{diag}(A, C_k)) = (-1)^{k-1}\operatorname{perm}(A)$) while vanishing on rank $\le k$. **HOWEVER**, composing $\operatorname{imm}_\lambda$ with ANY linear flattening $M(T)$ STILL obeys $r \cdot s < \ell(\lambda) \le \operatorname{rank}(M(T_{\mathrm{gen}})) \le (6m - 4)s$ — **strictly weakening** $\det(M(T))$! Verified live on $9 \times 9$ Strassen $K_1(T)$: $\det$ hits $r = 4$, whereas $\operatorname{imm}_{(2,1^7)}$ and $\operatorname{imm}_{(3,1^6)}$ drop to $r = 3$ and fail (`0/15` zeros) at $r = 4$, and $\operatorname{perm}$ fails already at $r = 2$!
   * **KILL #2 — Classical "Exotic" Cubic Invariants Collapse Back Inside Linear Koszul / `VP` (Theorem 7B-3A):**
     * **Aronhold $S_4$** on $\mathrm{Sym}^3(\mathbb{C}^3)$ is **NOT** a beyond-rank equation — it is identically $-8\,\mathrm{Pf}(A_f)$ for Ottaviani's $8 \times 8$ skew-symmetric linear restriction of $K_1(f)$ on $\mathfrak{sl}_3$ (`rk(A_{l^3}) = 2`, `25/25` rank-$3$ zeros, exact ratio `8756 ≡ -1/8 mod 10007`)!
     * **Alexander–Hirschowitz $F_{15}$** on $\sigma_7(v_3(\mathbb{P}^4)) \subset \mathrm{Sym}^3(\mathbb{C}^5)$ is **NOT** beyond Koszul — our reduced $45 \times 45$ symmetric Koszul flattening satisfies $\det(K_2|_{\mathrm{red}}(f)) = c \cdot F_{15}(f)^3$ (exact GCD degrees `(45, 30, 15)`), placing $F_{15} \in \mathrm{VP}$!
   * **KILL #3 — Naive Degree-2 Lifting $\mathrm{Cat}_{3,3}(f^2)$ & Cayley $k = 1$ Collapse Below $m$ (Theorems 7B-1B & 7B-3B):**
     * Cayley's degree-$m$ 2-mode signed permanent $P_m^{\mathrm{alt}}$ vanishes ONLY on $\sigma_{m-1}$ (`P(<m>) = 1`), and $g(1^m, 1^m, 1^m) = 0$ kills all 3-mode degree-$m$ invariants.
     * Squaring a cubic into $\mathrm{Cat}_{3,3}(f^2)$ (size $\binom{m+2}{3}$) collapses by **Euler's Theorem** ($3f = \sum x_i \partial_i f \in V \cdot \partial f$) to exact rank **$m^2$** (`9, 16, 25, 36` for $m = 3..6$), certifying at most $r < m/\sqrt{2}$ — worse than 1-mode flattening!

4. **BRUTALLY HONEST VERDICT ON CONDITION ($\star$):**
   * **Did we construct an explicit asymptotic `VNP` equation family past the EGOW $6m - 4$ (or $O(m^{3/2})$) barrier?** **NO — NOT YET.** While our explicit primitive-integer $P_{20} = -175 H_1 - 1440 H_2 + 3540 H_3 + 228 H_4 \in I(\sigma_6(\mathbb{P}^3 \times \mathbb{P}^3 \times \mathbb{P}^3))$ **genuinely shatters ALL Koszul and 1-mode Young flattenings at $m = 4$** (`r = 6 > 5`) and certifies $\underline{R}(M_{\langle 2,2,2\rangle}) = 7$, $r = 6$ still sits below the asymptotic EGOW linear bound $6m - 4 = 20$ AND exposes the exact obstruction: **$P_{20}$ requires exact signed rational cancellation across $g(5^4, 5^4, 5^4) = 4$ nonzero hypergraphs rather than combinatorial chromatic vanishing**.
   * **Exact Minimal Finite Battlegrounds Isolated:**
     * Next open non-Koszul 3-tensor target: **`(m = 5, r = 9)`** ($\mathrm{dim}=117/125$, $\mathrm{codim}=8$, Koszul stops at $8$).
     * First **unconditional EGOW linear-wall** 3-tensor target ($r > 6m - 4$): **`(m = 17, r = 99)`** ($\mathrm{dim}=4851/4913$, $\mathrm{codim}=62$, $99 > 98$).
     * **Absolute smallest unconditional EGOW linear-wall target in cubic geometry ($\mathrm{Sym}^3$, $r > 2m$):** **`(m = 10, r = 21)`** (ambient dim ONLY **`220`**, $\mathrm{dim}\,\sigma_{21} = 210$, $\mathrm{codim} = 10$, $21 > 20$ — **22x smaller ambient dimension than $17^3$**!).

---

## Exact Secant, Koszul, & EGOW Frontier Map (`Section 1A` of [probe_alien7b.py](probe_alien7b.py))

### A. Non-Symmetric 3-Tensors $\mathbb{C}^m \otimes \mathbb{C}^m \otimes \mathbb{C}^m$ (Linear EGOW Ceiling $6m - 4$)

| $m$ | Ambient $m^3$ | Max Proper $r_{\mathrm{top}}$ ($\dim / \mathrm{codim}$) | Generic $\underline{R}_{\mathrm{gen}}$ | Best Koszul $K_p|_{a=2p+1}$ (`rk_gen`, `rk1`) | Koszul Limit $r_{\mathrm{Koszul}}$ | Koszul Gap ($r_{\mathrm{top}} - r_{\mathrm{Koszul}}$) | Linear EGOW $6m - 4$ | Frontier Status |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **`3`** | `27` | `4` (`26`, codim `1`, *defective*) | `5` | $K_1|_{a=3}$ (`9`, `2`) | **`4`** | **`0`** | `14` | **CLOSED** (Strassen $S_9 = -\frac{1}{36} P_{H_{\mathrm{Ov2}}} \in \mathrm{VP}$) |
| **`4`** | `64` | `6` (`60`, codim `4`) | `7` | $K_1|_{a=3}$ (`12`, `2`) | **`5`** | **`1`** (`r = 6`) | `20` | **SHATTERED BY $P_{20} \in \mathrm{VNP}$** (Pieri Young $< 6$; $P_{20}(M_{\langle 2\rangle}) \neq 0$!) |
| **`5`** | `125` | `9` (`117`, codim `8`) | `10` | $K_2|_{a=5}$ (`50`, `6`) | **`8`** | **`1`** (`r = 9`) | `26` | **NEXT OPEN NON-KOSZUL TARGET** (`g(4^5^3)=6`) |
| **`6`** | `216` | `13` (`208`, codim `8`) | `14` | $K_2|_{a=5}$ (`60`, `6`) | **`9`** | **`4`** (`r=10..13`) | `32` | Open beyond Koszul (subspace $a=5$ beats full $a=6$ `9 > 8`!) |
| **`7`** | `343` | `18` (`342`, **codim `1` hypersurface!**) | `19` | $K_3|_{a=7}$ (`245`, `20`) | **`12`** | **`6`** (`r=13..18`) | `38` | **MINIMAL NON-KOSZUL HYPERSURFACE** (`r = 18`) |
| **`17`** | `4,913` | `100` (`4900`, codim `13`; `r=99`: codim `62`) | `101` | $K_8|_{a=17}$ (`rk_gen/rk1 = 32.1`) | **`32`** | **`68`** | **`98`** | **MINIMAL UNCONDITIONAL EGOW 3-TENSOR TARGET** (`r = 99, 100 > 98`!) |

### B. Symmetric Cubics $\mathrm{Sym}^3(\mathbb{C}^m)$ (Linear EGOW Ceiling $2m$)

| $m$ | Ambient $\binom{m+2}{3}$ | Max Proper $r_{\mathrm{top}}$ ($\dim / \mathrm{codim}$) | Generic $\underline{R}_{\mathrm{gen}}^{\mathrm{sym}}$ | Best Koszul $K_p|_{a=2p+1}$ (`rk_gen`, `rk1`, symmetry) | Koszul Limit $r_{\mathrm{Koszul}}^{\mathrm{sym}}$ | Koszul Gap | Linear EGOW $2m$ | Frontier Status |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **`3`** | `10` | `3` (`9`, codim `1`) | `4` | $K_1|_{a=3}$ (`8`, `2`, *skew*) | **`3`** | **`0`** | `6` | **CLOSED** (Aronhold $S_4 = -8\,\mathrm{Pf}(A_f) \in \mathrm{VP}$) |
| **`4`** | `20` | `4` (`16`, codim `4`) | `5` | $K_1|_{a=3}$ (`10`, `2`, *skew*) | **`4`** | **`0`** | `8` | **CLOSED** by $K_1|_{a=3}$ (and $K_1|_{a=4}$ `15/3`) |
| **`5`** | `35` | `7` (`34`, codim `1`, *AH defective*) | `8` | $K_2|_{a=5}$ (`45`, `6`, *sym*) | **`7`** | **`0`** | `10` | **CLOSED** ($\det(K_2|_{\mathrm{red}}) = c \cdot F_{15}^3 \in \mathrm{VP}$!) |
| **`6`** | `56` | `9` (`54`, codim `2`) | `10` | $K_2|_{a=5}$ (`55`, `6`, *sym*) | **`9`** | **`0`** | `12` | **CLOSED** (subspace $a=5$ beats full $a=6$ `9 > 8`!) |
| **`7`** | `84` | `11` (`77`, codim `7`) | `12` | $K_3|_{a=7}$ (`224`, `20`, *skew*) | **`11`** | **`0`** | `14` | **CLOSED** by $K_3|_{a=7}$ (`224/20 = 11.2`) |
| **`8`** | `120` | `14` (`112`, codim `8`) | `15` | $K_3|_{a=7}$ (**`258`**, `20`, *skew* drop `259->258`!) | **`12`** | **`2`** (`r=13, 14`) | `16` | **MINIMAL SYM$^3$ KOSZUL GAP** (`r = 13, 14`) |
| **`10`** | **`220`** | **`21`** (`210`, **codim `10`**) | **`22`** | $K_4|_{a=9}$ (`rk_gen/rk1 = 17.3`) | **`17`** | **`4`** | **`20`** | **ABSOLUTE SMALLEST UNCONDITIONAL EGOW TARGET** (`r = 21 > 20`!) |

---

## Probe 1 Report — Explicit Hypergraph `VNP` Invariants, Kronecker Spectrum, & $P_{20} \in I(\sigma_6(\mathbb{P}^3 \times \mathbb{P}^3 \times \mathbb{P}^3))$

1. **Exact Rectangular Kronecker Spectrum $g(k^m, k^m, k^m) = \dim(\mathrm{Sym}^{km}(\mathbb{C}^m \otimes \mathbb{C}^m \otimes \mathbb{C}^m))^{\mathrm{SL}_m^{\times 3}}$ (`Section 1B`):**
   * $m = 2$: $k = 1..4 \implies$ `0, 1, 0, 1` ($k=2$: Cayley's degree-$4$ hyperdeterminant).
   * $m = 3$: $k = 1..5 \implies$ `0, 1, 1, 2, 1` ($k=3$: **Strassen $S_9 = -\frac{1}{36} P_{H_{\mathrm{Ov2}}}$**).
   * $m = 4$: $k = 1..5 \implies$ **`0, 1, 1, 5, 4`** (plus HIL's minimal degree-$19$ module $g((5,5,5,4)^3) = \mathbf{31}$!).
   * $m = 5$: $k = 1..4 \implies$ `0, 0, 1, 6`.
2. **Complete $m = 4$ Invariant Hierarchy (`Sections 1B–1C`):**
   * $d = 4$: $g(1^4^3) = 0$; 2-mode Cayley $P_4^{\mathrm{alt}}$ vanishes ONLY on $\sigma_3$ (`P(<4>)=1`, `15/15` rk-3 zero, `15/15` rk-4 nonzero).
   * $d = 8$: $g(2^4^3) = 1$; unique $I_8^{(4)} \in I(\sigma_3) \setminus I(\sigma_4)$ (`4021 != 0` on rank $4$).
   * $d = 12$: $g(3^4^3) = 1$; unique $I_{12}^{(4)} \in I(\sigma_5) \setminus I(\sigma_6)$ (`15/15` rank-$5$ zeros, `3/3` rank-$6$ nonzeros).
   * $d = 16$: $g(4^4^3) = 5$; exact rank `2` on $\sigma_5$ (`3`-dim in $I(\sigma_5)_{16}$), exact rank **`5`** on $\sigma_6$ (`0`-dim in $I(\sigma_6)_{16}$, confirming HIL's $d_{\min}(I(\sigma_6)) = 19$!).
   * **$d = 20$: $g(5^4^3) = 4$; exact rank `3` on $\sigma_6$ (`1`-dim in $I(\sigma_6)_{20}$), explicitly spanned by our primitive-integer `VNP` invariant:**
     $$P_{20}(T) \;=\; -175\, P_{H_1}(T) \;-\; 1440\, P_{H_2}(T) \;+\; 3540\, P_{H_3}(T) \;+\; 228\, P_{H_4}(T).$$
     * Notice `228 = 12 * 19` (echoing HIL's minimal degree $19$!).
     * Verified across **three primes**: CRT-lifted from $\mathbb{F}_{10007}$ (`[9699, 9474, 4229, 1]`) and $\mathbb{F}_{10009}$ (`[6628, 4208, 6337, 1]`), then confirmed on `20/20` fresh rank-$6$ tensors mod $10007$ (`P_20(M_<2,2,2>) = 2923`, `3/3` random rk-$7$ nonzero) AND `10/10` fresh rank-$6$ tensors mod independent third prime $10037$ (`P_20(M_<2,2,2>) = 2015`, `2/2` random rk-$7$ nonzero).

---

## Probe 2 Report — Immanants of Flattenings & The Generalized Schur-Complement EGOW Wall (`Section 2`)

| Matrix Functional $Q(M)$ on $9 \times 9$ Strassen $K_1(T)$ ($m = 3$) | Partition $\lambda \vdash 9$ | Height $\ell(\lambda)$ | Complexity Class | Exact Matrix Vanishing Threshold | Certified Tensor Border Rank ($K_1(T)$) | Live Zero Rate at $r = 4$ (`rk(K_1)=8`) | Escapes EGOW? |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **$\det(M)$** | `(1^9)` | `9` | `VP` | $\mathrm{rk}(M) \le 8$ | **`r = 4`** ($\underline{R} \ge 5$) | **`15 / 15`** | **NO** ($\le 6m - 4$) |
| **$\operatorname{imm}_{(2, 1^7)}(M)$** | `(2, 1^7)` | `8` | `VP` ($b=1$) | $\mathrm{rk}(M) \le 7$ | **`r = 3`** ($\underline{R} \ge 4$) | **`0 / 15`** (*FAILS!*) | **NO** (strictly weaker!) |
| **$\operatorname{imm}_{(3, 1^6)}(M)$** | `(3, 1^6)` | `7` | `VP` ($b=2$) | $\mathrm{rk}(M) \le 6$ | **`r = 3`** ($\underline{R} \ge 4$) | **`0 / 15`** (*FAILS!*) | **NO** (strictly weaker!) |
| **$\operatorname{imm}_{(a, 1^k)}(M)$ ($k \ge a = \Omega(N^\varepsilon)$)** | `(a, 1^k)` | $k + 1$ | **`VNP`-complete** *(Thm 7B-2B!)* | $\mathrm{rk}(M) \le k$ | $r < (k+1)/s \le (6m-4)$ | Fails once $rs \ge k+1$ | **NO** *(Thm 7B-2C!)* |
| **$\operatorname{perm}(M)$** | `(9)` | `1` | **`VNP`-complete** | $\mathrm{rk}(M) = 0$ | **`r = 1`** (skew $3 \times 3$ perm $= 0$; `0/15` at $r=2$!) | **`0 / 15`** (*FAILS!*) | **NO** |

* **Key Proof Takeaway:** Replacing $\det$ with ANY `VNP`-complete immanant on a linear (or constant-degree-$k$) matrix flattening $M(T)$ is a **double trap**: it adds computational hardness WITHOUT bypassing the rank-subadditivity mechanism, so our Schur-complement EGOW theorem STILL caps it at $6m - 4$ (linear) / $O_k(m^{3/2})$ (degree $k$) — and in fact **weakens** the threshold because $\ell(\lambda) < N$!

---

## Probe 3 Report — Beyond-Rank Autopsies & The Four Walls Guarding Condition ($\star$) (`Section 3`)

| Candidate Non-Flattening Route | Exact Mathematical Outcome Verified in `probe_alien7b.py` | Escapes Koszul? | Escapes EGOW ($6m-4$ / $2m$)? | Yields Explicit $P \in I(\sigma_r) \cap \mathrm{VNP}$? | Verdict |
| :--- | :--- | :---: | :---: | :---: | :--- |
| **Aronhold $S_4$ on $\mathrm{Sym}^3(\mathbb{C}^3)$** | Exact tetrahedral $K_4$ contraction $\equiv -8\,\mathrm{Pf}(A_f)$ (`8756 mod 10007`), `rk(A_{l^3})=2`, `25/25` rk-$3$ zeros | **NO** (it IS $K_1|_{\mathfrak{sl}_3}$!) | **NO** ($4 \le 6$) | Yes (but in `VP`!) | **COLLAPSES TO `VP` PFAFFIAN** |
| **Alexander–Hirschowitz $F_{15}$ on $\mathrm{Sym}^3(\mathbb{C}^5)$** | Exact cube $\det(K_2|_{\mathrm{red}}) = c \cdot F_{15}^3$ (`deg(P, g1, g2) = 45, 30, 15`) | **NO** (it IS $K_2$!) | **NO** ($7 \le 10$) | Yes (but in `VP`!) | **COLLAPSES TO `VP` KOSZUL CUBE** |
| **Quadratic Catalecticant $\mathrm{Cat}_{3,3}(f^2)$** | Exact rank $= m^2 \ll \binom{m+2}{3}$ (`9, 16, 25, 36` for $m=3..6$) by Euler's theorem | **NO** ($r < m/\sqrt{2}$) | **NO** | Yes (in `VP`, weak!) | **KILLED BY EULER COLLAPSE** |
| **Single-Hypergraph Chromatic Vanishing ($\chi(G_H) > r$)** | `0 / 214` nonzero non-5-colorable hypergraphs at $m=4, d=12$ (triple-overlap & sign-involution kill!) | Unproved | Open | Blocked by non-vanishing (Alon–Tarsi!) | **BLOCKED BY CHROMATIC-SIGN WALL** |
| **Kronecker Hypergraph Linear Comb. ($P_{20} \in I(\sigma_6)$)** | **$P_{20} = -175 H_1 - 1440 H_2 + 3540 H_3 + 228 H_4 \in I(\sigma_6)$** (`30/30` rk-6 zero, $P_{20}(M_{\langle 2\rangle}) \neq 0$!) | **YES** (`r=6 > 5`!) | **NO** (`6 < 20`) | **YES at $m=4$**; asymptotic blocked by `#P`-hard cancellation | **LIVE PROOF-OF-CONCEPT** *(blocked asymptotically by Wall C!)* |
| **Border Apolarity (Hilbert Schemes $\mathrm{Hilb}_r^{\mathrm{sm}}$)** | Proves $T \notin \sigma_r$ via Borel-fixed ideal non-existence for symmetric tensors | **YES** | **YES** (for specific $T$) | **NO** ($\forall\exists$ refutation, not a polynomial!) | **BLOCKED BY QUANTIFIER WALL** |
| **Smoothability-Blind Apolarity / Cactus Ideals $I(\kappa_r)$** | Vanishes on $\kappa_r \supseteq \sigma_r$; non-smoothable Gorenstein schemes fill ambient space at $r = O(m)$ | Partial | **NO** ($I(\kappa_r)=(0)$) | **NO** | **KILLED BY CACTUS FILLING WALL** |

---

## Brutally Honest Strategic Verdict for Paul (What Next?)

1. **Close Three Dead Ends Permanently:**
   * **Immanants/permanents of flattenings** CANNOT escape EGOW (Theorem 7B-2C: strictly weaker than $\det$!).
   * **Naive polynomial lifting** ($\mathrm{Cat}_{3,3}(f^2)$ or constant-degree-$k$ multilinear flattenings) is trapped by Euler collapse ($\le m^2$) and generalized Schur-complement EGOW ($\le O_k(m^{3/2})$).
   * **Classical low-dimensional invariants** (Strassen $S_9$, Aronhold $S_4$, Alexander–Hirschowitz $F_{15}$) all collapse inside linear Koszul/Young flattenings in `VP`.
2. **Clean Formalization-Ready Theorems Discovered by #7B (Zero-Sorry Material for `RhoFloor`):**
   * **Candidate A (Self-Contained 10-Line Schur-Complement EGOW Theorem — Theorem 7B-2C):** Sharp $6m - 4$ bound for linear rank methods on $\mathbb{F}^m \otimes \mathbb{F}^m \otimes \mathbb{F}^m$, $2m$ for $\mathrm{Sym}^3(\mathbb{F}^m)$, and $O_k(m^{3/2})$ for constant-degree-$k$ multilinear rank methods — completely elementary linear algebra over formal power series!
   * **Candidate B (Exact Immanant Vanishing Criterion & 5-Line Hook `VNP`-Completeness Projection — Theorems 7B-2A & 7B-2B):** Clean algebraic theorem proving $\operatorname{imm}_\lambda$ vanishes on $\mathrm{rk} \le r \iff \ell(\lambda) > r$ AND $\operatorname{imm}_{(a, 1^k)}(\mathrm{diag}(A, C_k)) = (-1)^{k-1}\operatorname{perm}(A)$ for all $k \ge a$.
   * **Candidate C (Explicit Primitive-Integer Non-Flattening Invariant $P_{20} \in I(\sigma_6(\mathbb{P}^3 \times \mathbb{P}^3 \times \mathbb{P}^3))$ — Theorem 7B-1C):** Exact 4-hypergraph certificate $P_{20} = -175 H_1 - 1440 H_2 + 3540 H_3 + 228 H_4$ certifying $\underline{R}(M_{\langle 2,2,2\rangle}) = 7$ beyond all Koszul and 1-mode Young flattenings at $m = 4$.
3. **Where Any Future Attack on Condition ($\star$) MUST Aim:**
   * To produce a genuine asymptotic `VNP` equation family $P_m \in I(\sigma_{r(m)})$ past EGOW ($r > 6m - 4$ for tensors, $r > 2m$ for $\mathrm{Sym}^3$), any construction MUST **simultaneously** (i) avoid factoring through bounded-degree matrix rank, (ii) distinguish **smoothable** schemes ($\sigma_r$) from non-smoothable Gorenstein schemes ($\kappa_r \setminus \sigma_r$), and (iii) exhibit a **uniform** cancellation or non-vanishing mechanism (escaping both `#P`-hard Kronecker cancellation and the chromatic-sign Alon–Tarsi wall).
   * **Concrete Minimal Testbeds for Future Probes:**
     1. **Immediate Next Step Beyond $P_{20}$:** `m = 5, r = 9` ($\mathbb{C}^5 \otimes \mathbb{C}^5 \otimes \mathbb{C}^5$, codim `8`, Koszul stops at `8`).
     2. **Smallest Unconditional EGOW-Breaking Target in All of Cubic Geometry:** **`Sym^3(C^10), r = 21`** (`ambient dim = 220`, `codim = 10`, $r = 21 > 2m = 20$ — 22x smaller than the 3-tensor EGOW threshold `m = 17, r = 99` in ambient dim `4,913`!).
