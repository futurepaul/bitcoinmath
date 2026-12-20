# Seam 76X · `SPLIT PORT: 75N.grobnerkk → 76X.f3footprint`, Ganz–Veronese `RM(2,h)` & `B8` Barriers, Trace-Smoothed $a^{-10}$ Thorp vs. Zero-TV Toeplitz Lock, & `SPLIT PORT: 75W.frobcube → 76X.nonprodmpo`

Stage 1, Lane X, base `b1bf1cb`, Core 4. [Exact rational replay](probe_seam76x.py). Binary logs ($\log=\log_2$, $\ln$ natural). Unconditional proofs strictly separated from cited preprints/hypotheses.

[64X]: ../seam_64x_moonshot_unrestricted_ac0p_and_formula_isolation/SEAM_REPORT.md
[69X]: ../seam_69x_general_ac0p_kernel_rep_and_arbsplit_wh_rigidity/SEAM_REPORT.md
[71X]: ../seam_71x_adelic_nof3_and_mediantree_bns/SEAM_REPORT.md
[72X]: ../seam_72x_nof3_pencil_rigidity_and_dualbch_regime3/SEAM_REPORT.md
[73X]: ../seam_73x_rm2_veronese_nof3_and_mpo_kernels/SEAM_REPORT.md
[74X]: ../seam_74x_irred_rm2_and_subexp_menu_kernels/SEAM_REPORT.md
[75N]: ../seam_75n_endtoend_kbatch_rcp_and_nonnet_psd_sp/SEAM_REPORT.md
[75W]: ../seam_75w_nonradial_thr_and_paley_d2_entropy/SEAM_REPORT.md
[75X]: ../seam_75x_rm2_past_sqrt_h_and_nonabelian_thorp/SEAM_REPORT.md

| Target | Verdict & Headline Result |
|---|---|
| **Target A (`T8`+`B8`)** | **`SPLIT PORT: 75N.grobnerkk→76X.f3footprint` (`Thm 1.1`) + $F_{\mathrm{GV}}$ & Shared-Party Collapse (`Thm 1.2`) + `B8` Barriers (`Prop 1.3`); NO break past $2^{\sqrt h}$.** Gröbner–KK certifies $\mathbb F_3/\mathbb F_2$ subrect rank $\ge\frac{7}{27}N_d=2^{\Omega(h)}$ on $K_{\le d}^{(3)}$, yet mod-$3$ Chu–Vandermonde collapses Hamming rank to $2^{O(\sqrt h\log h)}$ (`42→22`). Unit-UT $F_{\mathrm{GV}}$ escapes $\mathrm{Sym}^{\mathrm{off}}_{T,1}$ on all $z^*\neq 0$ and hits $\operatorname{rk}_{\mathbb F_2}=h,\operatorname{rk}_{\mathrm{off}}\ge h/2$ at $z^*=1^h$; Shared-Party $H_M$ Pullback kills ALL chained $F_{\mathrm{tri}}^{(m)}$. Exact walls block `04054v1`, `04434v1`, & `F379`. |
| **Target B (`B10`)** | **Shatters `75X`'s $\varepsilon^2=1/4$ Thorp Floor to $a^{-10}$ (`Thm 2.1`) + Zero-TV Pigeonhole Lock on Toeplitz `2/5` & `4/7` (`Thm 2.2`); NO break of full-menu `2/5`.** $\|AQ\|_{\mathrm{op}}^2\le\delta+\varepsilon^2\min(1,\frac{1-\delta}{\delta})$ + `OAI238_TraceSmoothThorpHyp` boost 1-wire gap `8/3x`, cut $q=a-1$/$a-2$ step counts by $\Theta(\log a)/\Theta(2\log a)$ (`S_3` KL **`-70.1%`**), hit $t^{-2c\log t}$ in deg $O(\log^2 t)$, and bypass $d_0\ge\gamma m$ (`OAI238_CondSweepSchattenHyp`). At $d_{\mathrm{TV}}=0$, hypergeometric means + $\ell\gg a^2$ lock `2/5` & `4/7` ($\ell=\Theta(a)$ is the sole `2/5→1/2` separator). |
| **Target C (`T7`+`T9`)** | **`SPLIT PORT: 75W.frobcube→76X.nonprodmpo` (`Thm 3.1`) + Arity-2 Regime-3 Low-Codim `PORT` vs. Polynomial-Tail Wall (`Prop 3.2`).** Gold Radical-Shift Parity Law ($Q_c=\operatorname{tr}(cu^3)$, odd $a\ge 3$) lifts `75X Thm 2.1` via deg-3 $A_{\mathrm{fc}}^{(m)},A_{\mathrm{alt\text{-}fc}}^{(m)}$ ($\eta^2\le\frac34,\frac58$ vs. linear `1`) to correlated affine sources ($h_0\ge\frac{a+1}{2}$), independent nonlinear sources ($h_0+h_\lambda\ge a+2$), & full-rank orbits; `STOP` on rank-1 $\lambda_i$-correlated $S_{\mathrm{adv}}$ ($H_\infty=a-1$) & sharp $h_0=\frac{a-1}{2}$. `75W` arity-2 pairing breaks uncapped Regime-3 graphs for $s_0<\frac12\log D_0-\omega(1)$ (`OAI127`), blocked at linear $s_0$ by $\Theta(m^{-1/2})$ deg-2 PTF tails. |

---

## Named External Hypotheses & Scoping Ledger

| Tag | Source & Statement | Scope |
|---|---|---|
| `CQW_WH_UpperLower` | `Cao–Qi–Wang arXiv:2612.21418v1, Thms 1.1,1.5`: $2^{\sqrt h}<\operatorname{rk}_{\mathbb F_3}(H_h,1/512)\le 2^{C\sqrt h}$. | Drops $\log M$ in `Thm 1.2(2)`. |
| `Hex04054_IntegralTensorLGHyp` | `Alasmari Hexagon:2612.04054v1`: sharp order-$d$ integral diagonal local–global at $m_0=(d-1)(r-1)+1$. | `Prop 1.3(1)` audit. |
| `Hex04434_SliceRankCertHyp` | `Nunley Hexagon:2612.04434v1`: poly-time $d/2$-approx slice rank + energy dual certificates. | `Prop 1.3(2)` audit. |
| `Hex04006_OscillatingARHyp` | `Ganz Hexagon:2612.04006v1`: $B((\lambda,\gamma),(u,v))=(\lambda v,\lambda u+\gamma v^q)$ oscillates $\mathrm{AR}\to 4$ vs. $3=\mathrm{GR}$. | Motivates `Thm 1.2(1)`. |
| `OAI379_GridVPVNPHyp` | `openai/math F379` (*Paths, trees and grids*, Nov 24, 2026): $n\times n$ grid state sums give $\mathsf{VP}\ne\mathsf{VNP}$ ($n^{\Omega((\log n)^{1/12})}$). | `Prop 1.3(3)` audit. |
| `OAI238_TraceSmoothThorpHyp` | `openai/math F238` (*Random-subspace tests and trace smoothing*, Sep 26, 2026): $O(1)$ Thorp sweeps on $a=2^r$ hit $d_{\mathrm{TV}}\le\frac12 a^{-5}$. | Solely `Thm 2.1(2)`. |
| `OAI238_CondSweepSchattenHyp` | `openai/math F238` (*Conditional coordinate sweeps* / *Conditional information*, Sep 26, 2026): mixing given $k\le ca$ trajectories. | Solely `Thm 2.1(3)`. |
| `CHLLTV_TR26_208` | `Chattopadhyay–Hatami–Lee–Lovett–Tal–Viola ECCC TR26-208 rev. 1, Thm 1` ([64X][64X], [69X][69X]). | `Thm 2.2`, `Thm 3.1`. |
| `OAI127_GotsmanLinialHyp` | `openai/math #127` ([75W, Thm 2.1][75W]): $\sum_{|S|\ge a}c_S^2\le\frac{16\kappa}{(1-e^{-1})\sqrt a}$ for deg-$\kappa$ PTFs. | Solely `Prop 3.2(1)`. |

*(All core theorems — `Thm 1.1`, `Thm 1.2` [uncond. part], `Prop 1.3`, `Thm 2.1(1)`, `Thm 2.2`, `Thm 3.1`, `Prop 3.2(2)` — are **100% unconditional**.)*

---

## Loops 1–2 · `SPLIT PORT: 75N.grobnerkk → 76X.f3footprint`, Ganz–Veronese `RM(2,h)`, & `B8` Barriers (`Target A`)

### Theorem 1.1 (`SPLIT PORT: 75N.grobnerkk → 76X.f3footprint` — Unconditional)
**Verdict: `SPLIT PORT` (`SPLIT PORT 75N.grobnerkk → 76X.f3footprint`).** Put $N_d:=\sum_{j=0}^d\binom h j$, $\mathcal P_{\le d}(\{0,1\}^h;\mathbb F)$ for degree-$\le d$ multilinear polynomials over any field $\mathbb F$, and $K_{\le d}^{(3)}(x,y):=\sum_{|S|\le d}\chi_S(x)\chi_S(y)\pmod 3$ ($\chi_S(x)=(-1)^{\langle x,\mathbf 1_S\rangle}\in\{\pm 1\}\subset\mathbb F_3$, exact $\mathbb F_3$-rank $N_d$).

1. *(Unconditional `PORT` — characteristic-free $\mathbb F_3/\mathbb F_2$ footprint & subrectangle $\mathbb F_3$-rank):*
   Under graded-lex $\prec$ on $2^{[h]}$, pivots $\mathcal S(A)\subseteq 2^{[h]}$ of $(\mathbf x^U)_{x\in A}$ over **every** field $\mathbb F$ form a simplicial complex ($|\mathcal S(A)|=|A|$, $\operatorname{rk}_{\mathbb F}(\mathcal P_{\le d}|_A)=|\mathcal S_{\le d}(A)|$). For integer $m=h-k\ge d$ and $|A|>N_{d-1}+2^m$,
   $$\operatorname{rank}_{\mathbb F}\!\big(\mathcal P_{\le d}\big|_A\big)\;=\;\big|\mathcal S_{\le d}(A)\big|\;\ge\;\frac{\binom{h-k}{d}}{\binom{h}{d}}\,N_d. \tag{1}$$
   - **Dense $\delta_0$-fibers ($k=1$):** For $|A|>N_{d-1}+2^{h-1}$ (holds at $|A|\ge(1-2\delta_0)2^h,\delta_0<\frac14,d\le\frac h 2-O(\sqrt h)$), `(1)` gives $\operatorname{rk}_{\mathbb F_3}(\mathcal P_{\le d}|_A)\ge(1-\frac d h)N_d$ (vanishing-ideal codim $\le\frac d h N_d$), beating Schwartz–Zippel's $1-2^{-d}$ for all $d\ge\log\frac{1}{2\delta_0}$.
   - **Sparse `RM(2,h)` & subrectangle $\mathbb F_3$-rank ($k=\lfloor\frac h{3d}\rfloor, d\le\frac h{10}$):** `(1)` gives $\ge\frac{17}{27}N_d$ at density $2^{-h/(4d)}$ — certifying $\dim_{\mathbb F_2}(\mathrm{RM}(2,h)|_A)\ge\frac{17}{27}N_2$ at density $2^{-h/6}\ll\frac14=d_{\min}/2^h$, and via $\mathbb F_3$-Sylvester on $K_{\le d}^{(3)}|_{A\times B}=P_A^{\mathbb F_3}(P_B^{\mathbb F_3})^\top$:
     $$\operatorname{rank}_{\mathbb F_3}\!\left(K_{\le d}^{(3)}\big|_{A\times B}\right)\;\ge\;\left(\frac{2\binom{h-k}{d}}{\binom{h}{d}}-1\right)N_d\;\ge\;\frac{7}{27}\,N_d \qquad\big(|A|,|B|>N_{d-1}+2^{h-k}\big), \tag{2}$$
     hitting **$2^{\Omega(h)}$** at $d=\lfloor h/10\rfloor$ (repairing [75X, Thm 3.1][75X]'s $1/N^2$-fragility on subrectangles).
2. *(Unconditional `STOP` — exact exponential subrectangle-vs.-Hamming separation on $K_{\le d}^{(3)}$ & Zarankiewicz wall):*
   Since $x_i\oplus y_i\equiv 2+(-1)^{x_i}(-1)^{y_i}\pmod 3$, expanding $\binom{\|x\oplus y\|_1}{r}=\sum_{|S|=r}\prod_{i\in S}(x_i\oplus y_i)$ gives the **exact division-free identity** ($\forall\,h,r\ge 0$):
   $$\binom{\|x\oplus y\|_1}{r}\;\equiv\;\sum_{j=0}^r 2^{r-j}\binom{h-j}{r-j}\sum_{|T|=j}\chi_T(x)\chi_T(y) \pmod 3. \tag{3}$$
   Chu–Vandermonde interpolation of $w\mapsto\sum_{j=0}^d K_j(w;h)\bmod 3$ on $[a,a+D]$ ($D=2\lceil\sqrt{\frac h 2\ln\frac 2{\delta_0}}\rceil$, $a=\max(0,\lfloor h/2\rfloor-D/2)$) collapses $K_{\le d}^{(3)}$ for **every** $d\le h$ (incl. $d=\lfloor h/10\rfloor$, where `(2)` hits $2^{\Omega(h)}$!) to **$\delta_0$-Hamming $\mathbb F_3$-rank**
   $$\operatorname{rank}_{\mathbb F_3}\!\big(K_{\le d}^{(3)},\,\delta_0\big)\;\le\;N_D\;=\;\sum_{j=0}^D\binom{h}{j}\;=\;2^{O(\sqrt{h\ln(1/\delta_0)}\,\log h)}. \tag{4}$$
   Thus `(1)` cannot lift Hamming rigidity past $2^{\sqrt h}$: *(i)* $|\mathcal S_{\le d}(A_y)|$ is support-only (identical for rank-`1` $J$ and collapsing $H_h,F_{\mathrm{rk2}},F_{\mathrm{Gold}}$); *(ii)* under $\delta_0$-Hamming error, a common agreement set $|A_B|>2^{h-k}$ across $t=|B|$ columns caps $t\le O(k/\delta_0)=O(h/(d\delta_0))\ll N_d$ ($d\ge 2$), blocking two-sided Sylvester.

*Proof.* **(1)** In [75N, Thm 2.1(2)][75N], if $f=\mathbf x^S+\sum_{U\prec S}c_U\mathbf x^U$ vanishes on $A$ and $T=S\sqcup R$, $\mathbf x^R f\bmod(x_i^2-x_i)=\mathbf x^T+\sum_{U\prec S}c_U\mathbf x^{U\cup R}$ keeps leading coeff $1$ over every $\mathbb F$; Kruskal–Katona gives `(1)`, and unitriangularity of $\chi_S(x)=\prod_{i\in S}(1+x_i)\pmod 3$ + Sylvester give `(2)`. **(2)** Expanding $\prod_{i\in S}(2+\tilde x_i\tilde y_i)=\sum_{T\subseteq S}2^{r-|T|}\chi_T(x)\chi_T(y)$ and counting $S\supseteq T$ gives `(3)`. Hoeffding puts $\|x\oplus y\|_1\in[a,a+D]$ w.p. $\ge 1-\delta_0$, and `(3)` bounds rank by $N_D$, proving `(4)`. Jensen/Zarankiewicz cap $|B|$. $\square$

### Theorem 1.2 (Unit-Upper-Triangular Ganz–Veronese $F_{\mathrm{GV}}$ Escape & Shared-Party $H_M$ Pullback — Unconditional)
1. *(Explicit $O(h^4)$-gate `RM(2,h)` $F_{\mathrm{GV}}$ defeating [75X, Thm 1.1(3)][75X]'s self-dual $F_{\mathrm{Ver}}$ trap):*
   For $h\equiv 0\pmod 4$ ($h\ge 4$), set $W:=\frac{h(h+1)}{4}$, $[h]=L\sqcup R$ ($|L|=|R|=\frac h 2$), and self-dual basis $\{b_0,\dots,b_{W-1}\}$ of $\mathbb F_{2^W}/\mathbb F_2$ ($\sum b_r=1$). Split $\nu_2(x)$ into $(u(x),v(x))\in\mathbb F_{2^W}^2$: place $x_{0..h-1}$ in $v_{0..h-1}$, $\binom{R}{2}$ in $v_{h..h+\binom{h/2}{2}-1}$, and $\binom{h/2}{2}-\frac h 4$ of $\binom{L}{2}$ in the remaining $v$-coords; place in $u$ the $\frac h 2$ matching pairs $\{(i,i+\frac h 2)\}$ in $u_{0..h/2-1}$, leftover $\frac h 4$ of $\binom{L}{2}$ in $u_{h/2..3h/4-1}$, $\frac h 4$ upper $L\times R$ in $u_{3h/4..h-1}$, all $\binom{h/2}{2}$ strictly lower $L\times R$ in $u_{h..h+\binom{h/2}{2}-1}$, and remaining upper $L\times R$ in $u_{h+\binom{h/2}{2}..W-1}$. Lifting Ganz's $B((\lambda,\gamma),(u,v))=(\lambda v,\lambda u+\gamma v^2)$ (`Hex04006_OscillatingARHyp`; $\mathbb F_2$ zeros `40, 2464`) via $(\lambda,\gamma)=(v(y),u(y))$ defines
   $$F_{\mathrm{GV}}(x,y,z)\;:=\;\operatorname{tr}_{\mathbb F_{2^W}/\mathbb F_2}\!\Big(u(x)\,v(y)\,v(z)\;+\;v(x)\big(v(y)\,u(z)+u(y)\,v(z)^2\big)\Big). \tag{5}$$
   $F_{\mathrm{GV}}$ is explicit multidegree-$(2,2,2)$ ($O(h^4)$ gates, preserving [73X, Thm 1.3][73X] Goldilocks amplification) and obeys:
   - *(All $z^*\neq 0$):* $v(z^*)\neq 0\implies\det B(\cdot,(u(z^*),v(z^*)))=v(z^*)^3\neq 0$, giving full span $\mathrm{Alt}_h(\mathbb F_2)$ ([74X, Thm 1.1(2)][74X] kurtosis-9 $D=\Omega(h)$) AND injectivity of $y\mapsto v(y)v(z^*)\mapsto A_{y,z^*}$ ($2^h>2^h-h=|\mathrm{Sym}^{\mathrm{off}}_{T,1}|$), **escaping $\mathrm{Sym}^{\mathrm{off}}_{T,1}$ for every $T\in\mathrm{GL}_h(\mathbb F_2)$ on every $z^*\neq 0$**.
   - *(Exact $z^*=1^h$ linear escape):* At $z^*=1^h$ (where [75X, (5)][75X]'s $F_{\mathrm{Ver}}$ collapsed to $\operatorname{rk}_{\mathrm{off}}\le 1$) and $y^*=(1^{h/2},0^{h/2})$, $(A_{y^*,1^h})_{L,R}$ is **unit upper-triangular** and $(A_{y^*,1^h})_{R,R}=0$, giving **$\operatorname{rk}_{\mathbb F_2}=h$** (escapes $\mathrm{Pf}_{2s}$, $s<h/2$), **$\operatorname{rk}_{\mathrm{off}}\ge h/2$** (escapes $\mathrm{Sym}^{\mathrm{off}}_{I,r}$, $r<h/2$), and **$\rho_{\mathrm{cut}}=h/2$**.
2. *(Master Shared-Party $H_M$ Pullback — killing ALL chained MPOs $F_{\mathrm{tri}}^{(m)}$ & fixed-$C$ Frobenius/Ganz `RM(2,h)`):*
   For **any** $P,Q:(\mathbb F_2^h)^2\to\mathbb F_2^M$ (arbitrary degree or non-abelian coupling), $F(x,y,z):=\langle P(x,y),Q(y,z)\rangle_{\mathbb F_2}$ obeys unconditionally ($\beta_\ell(x,z)\equiv 1$):
   $$\operatorname{rank}_{\mathbb F_3}^{\mathrm{NOF}_3}\!\big((-1)^F,\delta_0\big)\;\le\;\operatorname{rank}_{\mathbb F_3}(H_M,\delta_0)\;\le\;\sum_{d=0}^{2\lceil\sqrt{\frac M 2\ln\frac 2{\delta_0}}\rceil}\binom M d\;=\;2^{O(\sqrt{M\ln(1/\delta_0)}\,\log M)} \tag{6}$$
   ($\le 2^{C\sqrt M}$ under `CQW_WH_UpperLower`). Hence **every** $m$-step Frobenius-cube MPO $F_{\mathrm{tri}}^{(m)}=\operatorname{tr}(\sum_{i=1}^m(\lambda_{<i}(x,y)u_i(x))^3(R_{<i}(y,z)v_i(z)))$ ($M=ma\le h$) collapses to NOF $\mathbb F_3$-rank $\le 2^{O(\sqrt h)}$ (and fixed-$C$ Frobenius/Ganz sums collapse inside $W_{Ch}\subset\mathcal H$ to $2^{O(\sqrt h)}$).

*Proof.* **(1)** $|\mathrm{Sym}^{\mathrm{off}}_{T,1}|=2^h-h$. Every $z^*\neq 0$ has $v(z^*)\neq 0$ (linear bits in $v_{0..h-1}$), making $y\mapsto v(y)v(z^*)$ injective into the $W$ pairs of $u(x)$ and $B(\cdot,(u(z^*),v(z^*)))$ invertible. At $z^*=1^h$, self-duality gives $u(1^h)=v(1^h)=1$, so $c_1=v(y^*)$, $c_2=v(y^*)+u(y^*)$. Since $y^*_R=0$, coords $h..h+\binom{h/2}{2}-1$ vanish in both $v(y^*),u(y^*)$, forcing $(A_{y^*,1^h})_{R,R}=0$ and strictly lower $L\times R$ entries $=0$, while $y^*_L=1^{h/2}$ sets all $h/2$ diagonal $L\times R$ entries $=1$. Thus $(A_{y^*,1^h})_{L,R}=U$ is unit upper-triangular ($\det A=(\det U)^2=1\implies\operatorname{rank}_{\mathbb F_2}=h$; any diagonal $D$ preserves $U\implies\operatorname{rank}_{\mathrm{off}}\ge h/2$). **(2)** Random shift $(a_0,b_0)\in(\mathbb F_2^M)^2$ pulls back $\widetilde H_M=\sum\phi_\ell\psi_\ell$ via $\alpha_\ell(x,y)=(-1)^{\langle a_0,b_0\rangle+\langle P,b_0\rangle}\phi_\ell(P\oplus a_0)$, $\beta_\ell\equiv 1$, $\gamma_\ell(y,z)=(-1)^{\langle a_0,Q\rangle}\psi_\ell(Q\oplus b_0)$, averaging error to $\delta_0$. $\square$

### Proposition 1.3 (Three Exact `B8` Barriers Blocking `04054v1`, `04434v1`, & `F379` Past $2^{\sqrt h}$ — Unconditional)
1. *($3$-adic local–global `Hex04054_IntegralTensorLGHyp` vs. `#382` $Q=1$ lock):* At $E=0$, pure $3$-adic valuation counting ($\#\{\nu_3(s_j)=0\}=\operatorname{rank}_{\mathbb F_3}$) bypasses [71X, (8)][71X]'s $Q_{\mathrm{crit}}=\frac h 2\log_3 2$. Under $\delta_0$-Hamming error ($E\neq 0$): *(i)* at $Q=1$, every prime $p\neq 3$ is vacuous since $3\in\mathbb Z_{(p)}^\times$ ($Z=0,G=3^{-1}(M-E)$); *(ii)* at $p=3$, $M-E=Z+3G$ constrains nothing beyond $M-E\equiv Z\pmod 3$; *(iii)* **even at $Q=\infty$ ($G=0$)** without Frobenius control, exact integer Chu–Vandermonde $Z_{\mathrm{CV}}\in\mathbb Z^{2^h\times 2^h}$ matches $H_h$ **over $\mathbb Z$** on $1-\delta_0$ entries at rank $2^{O(\sqrt h\log h)}$ ($H_4$: rk `11`, Hamming err `5/128`, `G=0`, while $\|E_{\mathrm{CV}}\|_F^2=640>256$, $\max|E|=8$).
2. *(Exact slice-rank saturation of `Hex04434_SliceRankCertHyp` by NOF rank-`1`):*
   - *Raw:* NOF rank-`1` $Q_{\mathrm{NOF}}=q^{\otimes h}$ ($q=(-1)^{xy+xz+yz}$) satisfies $q=\frac{1+i}{2}(-i)^{x+y+z}+\frac{1-i}{2}i^{x+y+z}$ over $\mathbb C,\mathbb F_9$, giving $Q_{\mathrm{NOF}}\cong_{\mathbb C,\mathbb F_9}\langle 2^h\rangle$ and **exact max slice rank $\operatorname{sr}_{\mathbb C}(Q_{\mathrm{NOF}})=\operatorname{sr}_{\mathbb F_3}(Q_{\mathrm{NOF}})=2^h$**.
   - *Pair-encoded:* Over any $\overline{\mathbb F}$, if $\operatorname{sr}_{\overline{\mathbb F}}(\langle N,N,N\rangle)=r_1+r_2+r_3$ with $r_1<N^2$, write $N^2-r_1=Nk+t$ ($1\le t\le N$); $\dim\{u_a\}^\perp>Nk$ gives (Flanders) $v\in\{u_a\}^\perp$ of $\operatorname{rank}(v)\ge k+1$, contracting mode $1$ to $v\otimes I_N$ of rank $\ge N(k+1)$, so $r_2+r_3\ge N(k+1)$ and $r_1+r_2+r_3\ge N^2+N-t\ge N^2$. Thus **$\operatorname{sr}_{\overline{\mathbb F}}(\langle N,N,N\rangle)=N^2$** (NOF rank-`1` $\widetilde T_R$ saturates at **exact max $4^h$**).
3. *(Three `OAI379_GridVPVNPHyp` walls):* *(i)* Planar separator of an $n\times n$ grid ($h=\Theta(n^2)$) cuts $O(\sqrt h)$ edges, capping **exact** ($\delta_0=0$) spatial-cut flattening $\mathbb F_3$-rank at $q^{O(\sqrt h)}=2^{O(\sqrt h)}$ ($2\times 3$ grid, $q=2$, $8\times 16$: rk `4=2^2<8`); *(ii)* single-party $\alpha(x)=Z_{G_{\sqrt h},q}(x)$ keeps `F379` border size $h^{\Omega((\log h)^{1/12})}$ at **exact NOF rank `1`**; *(iii)* $2^{\Omega((\log h)^{13/12})}\ll 2^{\sqrt h}$ and degree $\Theta(h)$ breaks Goldilocks amplification. $\square$

---

## Loops 3–4 · Trace-Smoothed $a^{-5}$-TV Thorp vs. Zero-TV Binary Toeplitz AM–GM Lock (`Target B`)

### Theorem 2.1 (Sharpened $\delta+\varepsilon^2\min(1,\frac{1-\delta}{\delta})$ Gap, Trace-Smoothed $a^{-10}$ Thorp, & $d_0=m$ Bypass)
1. *(Unconditional refinement of [75X, (13)][75X] & sharp $2d_{\mathrm{TV}}$ transfer):*
   For $0\preceq A\preceq I$ on $\mathbb C^{\mathcal O}$ with $\delta:=\|Av_{\mathcal O}\|_2^2=1-\eta_0\in(0,1)$ and $Q=v_{\mathcal O}v_{\mathcal O}^*+E$ ($Ev_{\mathcal O}=E^*v_{\mathcal O}=0$, $\|E\|_{\mathrm{op}}\le\varepsilon<1$),
   $$\|AQ\|_{\mathrm{op}}^2\;\le\;\min\!\left(\delta+\varepsilon^2,\;\; \frac{\delta}{2}+\sqrt{\frac{\delta^2}{4}+\varepsilon^2(1-\delta)}\right)\;\le\;\delta+\varepsilon^2\min\!\left(1,\;\frac{1-\delta}{\delta}\right), \tag{7}$$
   with $\|E\|_{\mathrm{op}}\le 2d_{\mathrm{TV}}(\pi,\mathrm{Unif}(S_a))$ (sharp on $S_2$ at $\mu=\delta_I$: $d_{\mathrm{TV}}=\frac12,\|E\|_{\mathrm{op}}=1$).
2. *(Shattering [75X][75X]'s $\varepsilon^2=1/4$ floor under `OAI238_TraceSmoothThorpHyp`):*
   $O(1)$ trace-smoothed sweeps on $a=2^r$ cards hit $d_{\mathrm{TV}}\le\frac12 a^{-5}\implies\varepsilon\le a^{-5}$ ($\varepsilon^2\le a^{-10}$):
   - **1-wire ($q=1,\delta=1-\frac1 a$):** $\gamma_{\mathcal O}\ge\frac1 a-\frac{1}{(a-1)a^{10}}$ (**`8/3x`** over [74X, Thm 3.1(2)][74X]'s $\frac{3}{8a}$, `4/3x` over $\frac{3}{4a}$).
   - **Dense $q$-wire:** On $S_a\ltimes\mathbb F_p^{a\times d}$ ($q=a-1$), $\delta\le\frac1 a$ ($0$ on $r_\chi\ge 2$) gives $\|AQ\|_{\mathrm{op}}^2\le\frac1 a+a^{-10}$ ($\log a$ bits/step, cutting $m$ by **$\Theta(\log a)$** to $\Theta(\frac{au\log p}{\log a})$). On $S_a\ltimes_{\mathrm{cong}}\mathrm{Alt}_a(\mathbb F_p)$ ($q=a-2$), $2r_\Psi\ge 2$ gives $\delta\le\binom a 2^{-1}$ and $\|AQ\|_{\mathrm{op}}^2\le\frac{2}{a(a-1)}+a^{-10}$ ($2\log a-1$ bits/step, cutting $m$ by **$\Theta(2\log a)$**). On [75X][75X]'s $S_3\ltimes\mathbb F_2^3$ 2-wire benchmark ($\delta=\frac13,\varepsilon=\frac1{243}$), `(7)` cuts `7/12 → 19684/59049` (`59045/236196` gain) and $m=4,d_0=1$ KL by **`-70.1%`** (`1715/2187 → 76858214334378229760/328256967394537077627`, `3.35x`).
   - **Deg-$O(\log^2 t)$ quasipoly vs. $\log a$ cancellation:** $m=c\log t$ steps fit [69X, Loop 2][69X]'s $\lceil\log^2(t+2)\rceil$ cap with contraction $t^{-2c\log t}$ (discharging $J\le 2^{c'(\log t)^2}$ & $au\log p=O(\log^2 t)$ standalone), while full $a=\Theta(t)$ cancels $\log a$ ($\Omega(m\log a)=\Omega(au\log p)\gg\log^2 t$).
3. *(Bypassing [74X, Prop 3.2(1)][74X]'s $d_0\ge\gamma m$ wall under `OAI238_CondSweepSchattenHyp`):*
   Revealing $k\le ca$ wire trajectories across all $m$ steps has $d_0=m$ (vacuous in [74X, (10)][74X]), yet conditional sweeps mix the $a'=a-k$ free wires, retaining $\gamma'\ge 1-(\delta'+(\varepsilon')^2)$ on free-wire orbits.

*Proof.* **(1)** $\sqrt{\frac{\delta^2}{4}+\varepsilon^2(1-\delta)}=\frac\delta 2\sqrt{1+\frac{4\varepsilon^2(1-\delta)}{\delta^2}}\le\frac\delta 2+\frac{\varepsilon^2(1-\delta)}{\delta}$ gives `(7)`; triangle inequality gives $\|E\|_{\mathrm{op}}\le 2d_{\mathrm{TV}}$. **(2–3)** Orbit count $\delta(\mathcal O,q)=\binom{a-q}{r_\chi}/\binom{a}{r_\chi}$ enters `(7)` and [74X, (10)][74X]; conditional mixing yields (3). $\square$

### Theorem 2.2 (Zero-TV Pigeonhole Lock on Binary Toeplitz `2/5` & `4/7` and $\theta>\alpha/2$ Invariance — Unconditional)
In [64X, Loop 2][64X] / [75X, Thm 2.3][75X]'s binary Toeplitz framework (flat codim $r=\widetilde O(t^{\alpha_r})$, guard $|G_b|=\widetilde\Theta(t^{\alpha_g})$, votes $v=k\ell$, cutoff $a$):
1. *(Zero-TV information-theoretic AM–GM lock):* Even under an **ideal $d_{\mathrm{TV}}=0$ uniform random permutation** (hence every trace-smoothed or conditionally-swept Thorp guard), any pivot basis $P\subset[M]$ ($|P|=r$) and surjective retention set $R\subset[M]$ ($|R|\ge v=k\ell$) obey exact hypergeometric means
   $$\mathbb E\big[|G_b\cap P|\big]\;=\;\frac{r\,|G_b|}{M},\qquad \mathbb E\big[|G_b\cap R|\big]\;=\;\frac{|R|\,|G_b|}{M}\;\ge\;\frac{k\ell\,|G_b|}{M}. \tag{8}$$
   Avoiding $1-o(1)$ guard deletion forces $M\ge\frac{r|G_b|}{a}$ and $M\ge\frac{k\ell|G_b|}{a}$. With `CHLLTV_TR26_208`'s $\ell\gg a^2$, $a$ cancels identically:
   $$M^2\;\gg\;\left(\frac{r|G_b|}{a}\right)\!\left(\frac{k a^2 |G_b|}{a}\right)\;=\;rk|G_b|^2\quad\Longrightarrow\quad M\;=\;\widetilde\Omega\!\big(\sqrt r\,|G_b|\big)\;=\;\widetilde\Omega\!\big(t^{\alpha_g+\alpha_r/2}\big), \tag{9}$$
   **unconditionally locking** full-menu Toeplitz at **`2/5`** ($\alpha_g=\alpha_r=1$) and subexp-menu Toeplitz at **$\frac{2}{2+3\alpha}$** (**`4/7`** at $\alpha=1/2$).
2. *(Block-XOR degree wall & exact `2/5 → 1/2` separator):* On any $\bigoplus_{j=1}^k f_j(W^{(j)})$, $\deg_{\mathbb F_2}(\bigoplus P_j)=\max_j\deg_{\mathbb F_2}(P_j)$ forces block size $s>a$ (ruling out $O(2^s)$-gate truth tables for $a=\omega(\log t)$; $\mathrm{Maj}_3\oplus\mathrm{Maj}_3$ has deg `2`, corr `1`). **Only** an $m^{1+o(1)}$-gate linear-degree $\mathbb F_2$-hard block ($\ell=\Theta(a)$ vs. $\ell=\Theta(a^2)$) lifts `2/5 → 1/2` ($M=\widetilde\Theta(|G_b|)$ at $a=\Theta(r/k)$, `+1/10`). Likewise [75X, Prop 2.2][75X] holds at $d_{\mathrm{TV}}=0$, keeping [75X, (10)][75X] locked at $\theta>\alpha/2$. $\square$

---

## Loops 5–6 · `SPLIT PORT: 75W.frobcube → 76X.nonprodmpo` (`T7`) & Arity-2 Regime-3 Graphs (`T9`) (`Target C`)

### Theorem 3.1 (`SPLIT PORT: 75W.frobcube → 76X.nonprodmpo` — Unconditional)
**Verdict: `SPLIT PORT` (`SPLIT PORT 75W.frobcube → 76X.nonprodmpo`).** For odd $a\ge 3$ ($\gcd(3,2^a-1)=1$), define **Frobenius-Cube Matrix MPOs** $A_{\mathrm{fc}}^{(m)}:=\sum_{i=1}^m(M_{\lambda_{<i}^3}u_i^3)(R_{<i}v_i)^\top\in\mathbb F_2^{a\times d}$ (constant entry $\mathbb F_2$-deg `3` at $H_L=H_R=\{I\}$) and $A_{\mathrm{alt\text{-}fc}}^{(m)}:=\sum_{i=1}^m M_{\lambda_{<i}^3}(u_i^3\wedge v_i)M_{\lambda_{<i}^3}^\top\in\mathrm{Alt}_a(\mathbb F_2)$, with uniform $v_i$ and bilateral adjoint $\eta_{\mathcal O,i}^2=\max_{\beta\in\mathcal O,\gamma}\Pr_{x_i}[L_\beta((\lambda_i^{-1}u_i)^3)=\gamma]$ ([73X, Thm 2.1][73X], [75W, Thm 1.2(2)][75W]).

1. *(Unconditional `PORT` — Gold Radical-Shift Parity Law & correlated affine non-product lift of [75X, Thm 2.1][75X]):*
   For every $c\in\mathbb F_{2^a}^\times$, $Q_c(u):=\operatorname{tr}_{\mathbb F_{2^a}/\mathbb F_2}(cu^3)$ has alternating rank $a-1$ and unique nonzero radical $r_c:=c^{-1/3}$ with $Q_c(r_c)=\operatorname{tr}(1)=1$ (odd $a$). On **every** affine flat $W=u_0+V\subseteq\mathbb F_2^a$ of dim $h_0=a-s\ge\frac{a+1}{2}$ ($0\le s\le\frac{a-1}{2}$):
   $$\Big|\mathbb E_{u\sim\mathrm{Unif}(W)}\big[(-1)^{\operatorname{tr}(cu^3)}\big]\Big|\;\le\;\begin{cases} 0 & (r_c\in V), \\ 2^{-\left(h_0-\frac{a-1}{2}\right)}\le\frac12 & (r_c\notin V). \end{cases} \tag{10}$$
   By Fourier inversion over $\mathbb F_2^r$, for **every** nonzero rank-$r$ dual $\beta$ ($r\ge 1$) and **every** $\lambda_i$-correlated affine non-product source $u_i\mid\lambda_i\sim\mathrm{Unif}(W_{\lambda_i})$ ($\dim W_{\lambda_i}\ge h_0\ge\frac{a+1}{2}$, even at $\lambda_i\equiv 1$):
   $$\big(\eta_{\mathcal O,i}^{\mathrm{fc}}\big)^2\;\le\;2^{-r}+(1-2^{-r})\,2^{-\left(h_0-\frac{a-1}{2}\right)}\;\le\;\frac34\;\;(\text{sq}),\qquad \big(\eta_{\mathcal O,i}^{\mathrm{alt\text{-}fc}}\big)^2\;\le\;\frac{1+3\cdot 2^{-(h_0-(a-1)/2)}}{4}\;\le\;\frac58\;\;(\text{alt},2r_\Psi\ge 2), \tag{11}$$
   beating linear [73X, Thm 2.1][73X] ($\eta=1$ on $u_0=u_1$) and **unconditionally lifting [75X, Thm 2.1][75X]** (`8/17, 1/2, 10/21, 5/12`) to correlated affine sources in constant deg `3`. Also: *(i)* for **independent** arbitrary nonlinear sources $(u_i,\lambda_i)$ ($h_0+h_\lambda\ge a+2$), Lindsey's lemma on bijective $(-1)^{\operatorname{tr}(c\lambda^{-3}u^3)}$ ($M^\top M=2^a I_{2^a-1}-J$) gives $(\eta_{\mathcal O,i}^{\mathrm{fc}})^2\le 2^{-r}+(1-2^{-r})(2^{-h_0}+2^{-(h_0+h_\lambda-a)/2})<1$; *(ii)* on full-rank orbits $\mathcal O_0$ ($r=a$), [75W, (5)][75W] ports verbatim ($\eta\le 2^{-H_\infty(u_i\mid\lambda_i)/2}$).
2. *(Unconditional `STOP` — rank-1 dual collision on $\lambda_i$-correlated nonlinear sources & sharp $h_0=\frac{a-1}{2}$ floor):*
   Since $\mathcal V_W=\mathcal K_W^\perp$ in [75X, Thm 2.1][75X] contains rank-$1$ duals $\beta=\alpha w^\top$, $u_i\mid\lambda_i\sim\mathrm{Unif}(\{u:\operatorname{tr}(\alpha\lambda_i^{-3}u^3)=0\})$ has **$H_\infty(u_i\mid\lambda_i)=a-1$** (even for uniform $\lambda_i\in\mathbb F_{2^a}^\times$) yet forces $\operatorname{tr}(\alpha\lambda_i^{-3}u_i^3)\equiv 0$ w.p. `1` ($\|B_{\beta,i}\|_{\mathrm{op}}=1$). At $H_L=\{I\}$, $h_0\ge\frac{a+1}{2}$ is **sharp**: isotropic dim-$\frac{a-1}{2}$ flats avoiding $r_c$ make $Q_c|_W$ constant (`3` in $\mathbb F_8$, `45` pairs in $\mathbb F_{32}$).

*Proof.* **(1)** $A_{Q_c}(u,v)=\operatorname{tr}(v(cu^2+(cu)^{2^{-1}}))$ vanishes for all $v$ iff $u\in\{0,c^{-1/3}\}$ ($\operatorname{rank}_{\mathbb F_2}=a-1$). If $r_c\in V$, $Q_c(u+r_c)\oplus Q_c(u)=\operatorname{tr}(1)=1$ flips $Q_c$ across $W$ (bias `0`). If $r_c\notin V$, $V\hookrightarrow\mathbb F_2^a/\langle r_c\rangle$ has codim $s-1$, so $\operatorname{rank}(A_{Q_c}|_V)\ge(a-1)-2(s-1)=2h_0-a+1$; Dickson gives `(10)`, Fourier inversion gives `(11)`, and $\|H_a\|_{\mathrm{op}}=2^{a/2}$ gives Lindsey. **(2)** Bijectivity of $u\mapsto u^3$ gives $|S_{\mathrm{adv}}|=2^{a-1}$ ($H_\infty=a-1$) w.p. `1`; maximal isotropic subspaces of $\mathbb F_2^{a-1}$ witness sharpness. $\square$

### Proposition 3.2 (`T9` Arity-2 Vertex-Fiber Pairing on Regime-3 Overlap Graphs — Low-Codim `PORT` vs. Polynomial-Tail Wall)
Let $G=(V_G,E_G)$ ($|V_G|=m, |E_G|=Q\le\binom m 2$) be a Regime-3 overlap graph on disjoint vertex fibers $[k]=\bigsqcup_{\tau=1}^m B_\tau$ ($|B_\tau|\le b_{\mathrm{vert}}$) with edge events $B_e(X_{B_u},X_{B_v})$, OR $V=\bigvee_{e\in E_G}B_e=\mathbf 1[N\ge 1]$ (uncapped $\kappa_{\mathrm{ov}}=\binom m 2$), and linear code $I\le\mathbb F_2^k$ of codim $s_0$ and block-dual distance $d^\perp_{\mathrm{blk}}(I)\ge D_0$.
1. *(Conditional `PORT` for low-codim codes — `OAI127_GotsmanLinialHyp`):*
   Writing $2V-1=\operatorname{sgn}(2\sum_{e\in E_G}\mathbf 1_{B_e}-1)$ and applying [75W, Thm 2.1(1)][75W]'s arity-$2$ pairing $\Omega$ gives $\deg_z(p_\Omega)\le 2$ pointwise (zero Shearer/$\Delta$/$Q$/peel), yielding $W_{\ge D_0}^{\mathrm{vert}}(V)\le\frac{64}{(1-e^{-1})\sqrt{\lfloor D_0/2\rfloor}}$ and
   $$\big|\mu_I(V)-\mu(V)\big|\;=\;\Big|\sum_{w\in I^\perp\setminus\{0\}}\widehat V(w)\Big|\;\le\;\sqrt{2^{s_0}-1}\cdot\sqrt{W_{\ge D_0}^{\mathrm{vert}}(V)}\;=\;O\!\big(2^{s_0/2}\,D_0^{-1/4}\big), \tag{12}$$
   **breaking all three walls of [72X, Thm 2.1(2)][72X]** for $s_0\le\frac12\log D_0-\omega(1)$ (and compressing $V$ to $H_{\mu,\le D}(2V-1)=O_\zeta(B^2/d)$).
2. *(Unconditional polynomial-tail wall at $s_0=\Omega(b_{\mathrm{vert}})$):*
   Degree-$2$ PTFs — including graph threshold $\mathbf 1[\sum_{i<j}(1-z_i)(1-z_j)\ge\binom{\lceil m/2\rceil}{2}]=\mathrm{Maj}_m$ ($m=5$: `0/32` errs, $|\widehat F([5])|=\frac38$) — attain $|\widehat F([m])|=\Theta(m^{-1/2})$ ($K_3,K_4$ graph-OR gaps `1/4, 3/16`), making `(12)` diverge for $s_0\ge\frac12\log D_0$ and blocking linear-codim ($s_0=2b+O(\log k)$) uncapped Regime 3 without an exponential tail. $\square$

---

## Replay, Exact Witnesses, and Mutation Audit (Core 4)

```sh
p=rhofloor/sketches/blueprints/seam_76x_f3_footprint_3adic_and_tracesmooth_thorp/probe_seam76x.py
taskset -c 4 python3 -B "$p" && taskset -c 4 python3 -O -W error -B "$p"
taskset -c 4 ./tools/mutate "$p" --data-checks --check-opt
taskset -c 4 ./tools/mutate "$p" --seed 76 --limit 8 --check-opt
```

* **Hygiene & `-O` parity:** [probe_seam76x.py](probe_seam76x.py) (`19,210` B, `0.129 s`, SHA-256 `76502f8e080f9be162939f3cfdbc5a5564d6c718154a0ef4cd50c7f6462c0b89`): `int`/`Fraction` only (`0` `assert`s/floats, `raise RuntimeError`), byte-identical `1,185`-B stdout (`ea8198bd4bfb79f53d5d281c32b6eb6dc5a7ceb74bed11320fd3f55a464054f3`), empty stderr.
* **Witnesses (`6` records, `98` coords):** `gk` (`0` mod-3 errs; $A_{40}=[24,63]$ `(40,0,20)` over $\mathbb F_3,\mathbb F_2$; $K_{\le 2}^{(3)}$ `22→19`; $K_{\le 3}^{(3)}$ `42,42` vs. $D=2$ Hamming `22`, err `7/32`; KK gaps `61246/877743, 122492/877743`); `gv` (Ganz `(40,2464)`; $F_{\mathrm{GV}}$ $h=4$ `15/15`: `span=6, alt=4, off=3, dist=16>12`, `z=1^4` rk `16`, `(15,16)`; unit-UT $h=4,8$ `(0,0,4,2,2),(0,0,8,4,5)`; shared $H_3$ rk `4`, `err=mean=5/32`, min `35/256`); `b8` ($H_4$ int CV rk `11`, err `5/128`, `frob=640>256`, `max|E|=8`; $Q_{\mathrm{NOF}}$ `0`; Flanders `40/40`; $2\times 3$ grid rk `4<8`); `ts` ($S_2$ `(1/2,1)`; `4` margins $>0$; $S_3$ `19684/59049` [gain `59045/236196`], KL `1715/2187 → 76858214334378229760/328256967394537077627`; $a=8$ gaps `587202559/7516192768`, `134217729/1073741824`, `268435463/7516192768`, deltas `(1/8,0,1/28)`); `tz` (`(56,3/2,70,2)`, AM–GM `0`, block-XOR `0`, `(2/5,4/7,+1/10)`); `fc` (Gold $\mathbb F_8$ `(1,7,0,3/4)`, $\mathbb F_{32}$ `(1,31,0,5/8)`, codim-2 `(3/4,96)`, sharp `(3,45)`; MPO `(1,3/4,1/2)`; Lindsey `0`; $S_{\mathrm{adv}}$ `(4,1)`; $K_3$ `(1/2,3/4,1/4)`, $K_4$ `(11/16,7/8,3/16)`, $\mathrm{Maj}_5$ `(0,3/8)`).
* **Mutation kills:** `--data-checks --check-opt`: **98/98 `TARGETED`** (`196/196`); `--seed 76 --limit 8 --check-opt`: **8/8 `KILLED_EXC`** (`100%`, both modes, `2,202` candidates, `0` survived; `--limit 16`: **16/16 `KILLED_EXC`**).
