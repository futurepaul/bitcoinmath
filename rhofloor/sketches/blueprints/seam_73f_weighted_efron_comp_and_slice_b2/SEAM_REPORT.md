# Seam 73F · All-Tilt $\mathrm{MAJ}_3^{\circ t}$ Exponential Tail Past $9/13$, Bin-Retained `68F` & Read-Once $s^{1/3}$ Cap, Johnson–Khrapchenko Slice-Swap $B_2$, and `STOP 72W.mpo → 73F.qchannel`

Stage 1, base `a6dd9bd`, CPU Core 6. [Exact rational replay](probe_seam73f.py). Binary logs ($\log=\log_2$, $\ln$ natural), $N=2^k, D=N/2$. Unconditional proofs (`Thms 1.1–1.2`, `Thms 2.1–2.2`, `Thm 3.1`, `Thm 3.2(1)`), named-hypothesis results (`OAI238_ThorpMixingHyp` from `github.com/openai/math #238` in `Thm 3.2(2)` only), transfer verdicts, and open boundaries are separated explicitly.

[68F]: ../seam_68f_cat0_tensor_comp_and_uncapped_b2/SEAM_REPORT.md
[70F]: ../seam_70f_breaking_twothirds_and_joint_b2_cover/SEAM_REPORT.md
[71F]: ../seam_71f_sperner_cheb_comp_and_b2_wire_entropy/SEAM_REPORT.md
[72F]: ../seam_72f_iterated_maj3_and_fanout1_b2/SEAM_REPORT.md
[72W]: ../seam_72w_multireg_shell_rank_and_shortcycle_entropy/SEAM_REPORT.md

| Target | Headline Result & Verdict |
|---|---|
| **A.1 · $\mathrm{MAJ}_3^{\circ t}$ & $\mathrm{MAJ}_3^{\circ t}\!\circ\!\mathrm{PAR}_r$ tail** (`Thm 1.1`) | **Unconditional (zero external citations):** Excess $D_v(\rho)=G_v^{\mathbb P}(\rho)-1$, $\phi(m_a)\phi(m_b)\le 2\phi(m_v)$, and barrier $B(r)=\frac{r}{1-3r}$ prove $W_{>d}^{\mathbb P}(\mathrm{MAJ}_3^{\circ t})\le\frac43\exp(-\frac{d}{7(3/2)^t})$ across all $\mathbb P$, lifting size-bounded $\mathrm{MAJ}_3^{\circ t}$ from `72F`'s $0.6771$ past $9/13$ to **$v_{\mathrm{MAJ}_3}=\frac{3}{4+\log_5(3/2)}\approx 0.7056$** (eliminating Reichardt–Špalek) and the full mixed family $\mathrm{MAJ}_3^{\circ t}\!\circ\!\mathrm{PAR}_r$ to **$v_{\mathrm{mix}}=\frac{3}{4+\log_{45}(9/2)}\approx 0.6826 > \frac23$** ($3/4$ for $r\ge 4\cdot 3^t+64k$). |
| **A.2 · Weighted Khrapchenko, RO $s^{1/3}$, & bin-retained `68F`** (`Thm 1.2`) | **Unconditional:** Product-measure $\sum\frac{(\mathrm{Inf}_i^{\mathbb P})^2}{h_i}\le\mathrm{Var}_{\mathbb P}(f)$ isolates the exact 1st-order $2/3$ wall $L^{3/4}/\sqrt D$; exact $(1-u)(1-v)(1-uv)\ge 0$ proves **$I_{01}^{\mathbb P}(f)\le 4^{-1/3}s^{1/3}(p(1-p))^{2/3}$** for every arbitrary-depth read-once De Morgan formula across all $\mathbb P$; retaining bin $K_i\in\mathcal B(w_i)$ in `68F (6)–(7)` decouples $d(w)$ from global $d$, jumping mixed `Tribes` + $\mathrm{PAR}_{N^{1/3-\eta/2}}$ from $\frac23+\frac\eta8$ to **$3/4$**; same-variable $\mathrm{PAR}_{3^t}\!\oplus\!\mathrm{MAJ}_3^{\circ t}$ saturates $\sum h_i\mathrm{Inf}_i^U=(1-2^{-t})L$. |
| **B · Johnson–Khrapchenko slice-swap $B_2$ & barriers** (`Thms 2.1–2.2`) | **Unconditional:** Exact $t$-free **$t$-block Johnson–Khrapchenko** $\mathcal I_{\mathrm{blk}}(G)\le 2\sqrt{\alpha(1-\alpha)L_P}\le\sqrt{L_P}$ annihilates `72F Thm 2.2`'s $\sqrt N$-XOR slice parity $S_m(P)$ (even at $m=N$), `71F`'s $\bigoplus P_j$, and arbitrary $t$-block-symmetric subformulas of unlimited `XOR`/`NOT` count & multiplicity, giving $L_f=\Omega(\frac{N^{9/4}}{(\kappa_{\mathrm{ns}}(K_{\oplus,\mathrm{ns},\max}+1))^{1/4}\log^{23}N})$. **Sharp (`Thm 2.2`):** transverse half-slice parity $H_m^{(B)}$ escapes every fixed $t$-block conditioning at $\Theta(m\sqrt N)$ ($\frac{Nb}{4(b-1)}$ at $m=N/2$), and pure monotone $G_H$ ($K_\oplus=K_\neg=0$) hits $\frac{N^2}{4(N-1)}\gg\sqrt N$ on $\mathcal S_{N/2}$. |
| **C · `TRY 72W.mpo → 73F.qchannel`** (`Thms 3.1–3.2`) | **Unconditional `STOP` (`STOP 72W.mpo → 73F.qchannel`) + Native Rank-1 Strengthening:** Blocked by $A_5$/$A_{M_{\mathrm w}}$ simplicity, exact $d_\rho$ attainment at $d=0$, table-tilt fiber overlap ($t/4=1/8$), and split-row $\|A_A\|_*=2^{bd/2}$ blowup. Natively, the backwards rank-1 adjoint channel proves **$d_\rho$-free** $\|\Pi_{\le d}^{\mathbb P}(\rho(Z)w)\|_{L^2}^2\le\|w\|_2^2\alpha^{-d}\prod(1-(1-\alpha)\gamma_{\rho,i})$, removing `71F Thm 3.1`'s $M_{\mathrm w}^{q_0}\le N$ cap under `OAI238_ThorpMixingHyp` and beating $\alpha=1/4$. |

---

## Loop 1 · All-tilt $\mathrm{MAJ}_3^{\circ t}$ & $\mathrm{MAJ}_3^{\circ t}\!\circ\!\mathrm{PAR}_r$ tails, RO $s^{1/3}$ cap, and bin-retained `68F` (`Target A`)

Use [68F, Loops 2–3][68F] and [71F, Lemma 1.1][71F] parameters on $[D]^m$ ($D=N/2$, $0\le\delta\le 1/3$, $p=\lfloor\sqrt k\rfloor$, $v=(3-\delta)/4$, $\gamma=2v-1=(1-\delta)/2$, $s=2^{\lfloor vk\rfloor-C_0 p}$, $H=2^{\lfloor\gamma k\rfloor}$, $\mathbb P_{z,t}=\prod_{i=1}^m\rho_i^{(t)}$, $\rho_i^{(t)}(x)=\frac{1+tz_ig(x)}{D}$).

### Theorem 1.1 (Unconditional All-Tilt Exponential Tail for $\mathrm{MAJ}_3^{\circ t}$ & $\mathrm{MAJ}_3^{\circ t}\!\circ\!\mathrm{PAR}_r$ Past $9/13$ — Zero External Citations)
*Let $f_t:=\mathrm{MAJ}_3^{\circ t}:\{-1,1\}^{3^t}\to\{-1,1\}$ ($n=3^t, L=5^t$) under any product law $\mathbb P=\prod_{u=1}^{3^t}\rho_u$ with leaf means $m_u=\mathbb E_{\mathbb P}[Z_u]\in[-1,1]$, $\phi(m):=\sqrt{1-m^2}$, and $G_v^{\mathbb P}(\rho):=\sum_{j\ge 0}\rho^j W_j^{\mathbb P}(Y_v)$.*
1. *(All-tilt exponential tail & size-bounded $\mathrm{MAJ}_3^{\circ t}$ past $9/13$):* *For all $t\ge 1$, all $\mathbb P$, and all $d\ge 1$,*
$$
 G_t^{\mathbb P}\!\left(1+\frac{1}{6}\Big(\frac{3}{2}\Big)^{-t}\right)\le\frac{4}{3},\qquad
 W_{>d}^{\mathbb P}\big(\mathrm{MAJ}_3^{\circ t}\big)\le\frac{4}{3}\exp\!\left(-\frac{d}{7(3/2)^t}\right). \tag{1}
$$
   *If after heavy-row fixing $f_j(X)$ is an $O(1)$-state combination of $\mathrm{MAJ}_3^{\circ t}(g_1(X),\dots,g_{3^t}(X))$ ($5^t\le C_1 s$) over pairwise row-disjoint $\Delta=O(1)$ read-once `AC^0` leaves ([72F, Thm 1.1][72F], $w_0\le C_w k$), then w.p. $1-o(1)$ over uniform $g$ simultaneously for all $m\ge 1$:*
$$
 \log T\ge m+v_{\mathrm{MAJ}_3}k-O(\sqrt k),\qquad
 v_{\mathrm{MAJ}_3}:=\frac{3}{4+\log_5(3/2)}=0.70556\dots>\frac{9}{13}>\frac{2}{3}\qquad\Big(\frac{705}{1000}<v_{\mathrm{MAJ}_3}<\frac{706}{1000}\Big). \tag{2}
$$
2. *(Full two-parameter mixed family $\mathrm{MAJ}_3^{\circ t}\!\circ\!\mathrm{PAR}_r$ past $2/3$):* *For $F_{t,r}(Y):=\mathrm{MAJ}_3^{\circ t}(\mathrm{PAR}_r(Y^{(1)}),\dots,\mathrm{PAR}_r(Y^{(3^t)}))$ on disjoint $r$-blocks under any product law $\mathbb P$,*
$$
 W_{>d}^{\mathbb P}\big(F_{t,r}\big)\le\frac{4}{3}\exp\!\left(-\frac{d}{21 r(3/2)^t}\right)\qquad(\forall d\ge 1). \tag{3}
$$
   *For uniform-width light syndromes $F_{t,r}$ of De Morgan size $5^t r^2\le C_1 s$, w.p. $1-o(1)$ over uniform $g$ simultaneously for all $m\ge 1$, $\log T\ge m+\frac34 k-O(\sqrt k)$ if $r\ge 4\cdot 3^t+64k$, and unconditionally for all $(t,r)$:*
$$
 \log T\ge m+v_{\mathrm{mix}}k-O(\sqrt k),\qquad
 v_{\mathrm{mix}}:=\frac{3}{4+\log_{45}(9/2)}=0.68257\dots>\frac{2}{3}\qquad\Big(\frac{682}{1000}<v_{\mathrm{mix}}<\frac{683}{1000}\Big). \tag{4}
$$

*Proof.* **(1)** Setting $D_v(\rho):=G_v^{\mathbb P}(\rho)-1\ge 0$ ($\rho\ge 1$) in [72F, (3)][72F] cancels $4$ and gives the exact excess recurrence
$$
 D_v(\rho)=\sum_{\{a,b,c\}}\frac{1-m_b m_c}{2}\,D_a(\rho)+\frac{1}{4}\sum_{a<b}D_a(\rho)D_b(\rho)+\frac{1}{4}D_1(\rho)D_2(\rho)D_3(\rho). \tag{5}
$$
With $a_i:=1-m_i, b_i:=1+m_i\in[0,2]$ ($a_i+b_i=2$, $a_i b_i=\phi(m_i)^2$), $4(1-m_v)=2a_1a_2+a_1b_2a_3+b_1a_2a_3\ge 2a_1a_2$ and $4(1+m_v)=2b_1b_2+b_1a_2b_3+a_1b_2b_3\ge 2b_1b_2$; multiplying gives $16(1-m_v^2)\ge 4\phi(m_1)^2\phi(m_2)^2$, so $\phi(m_a)\phi(m_b)\le 2\phi(m_v)$ and $\phi(m_1)\phi(m_2)\phi(m_3)\le 2\phi(m_v)$ ($S_3$-symmetry, $\phi\le 1$). Put $r_0:=\frac16(3/2)^{-t}$, $r_h:=r_0(3/2)^h\le\frac16$, $\rho:=1+r_0$, and $B(r):=\frac{r}{1-3r}$. At leaves ($h=0$), $D_u(\rho)=r_0(1-m_u^2)\le B(r_0)\phi(m_u)$. For $0\le h<t$ ($r_h\le\frac19$, $1-\frac92 r_h\ge\frac12$), [72F, Thm 1.2(2)][72F] and `(5)` yield $D_v(\rho)\le(\frac32 B(r_h)+\frac32 B(r_h)^2+\frac12 B(r_h)^3)\phi(m_v)\le B(r_{h+1})\phi(m_v)$, certified on $r\in[0,\frac16]$ after clearing $(2-9r)(1-3r)^3>0$ by the positive Bernstein identity
$$
 6(1-3r)^3-(2-9r)\big(3(1-3r)^2+3r(1-3r)+r^2\big)=r\Big(3(1-6r)^2+\frac{25}{6}(6r)(1-6r)+\frac{17}{12}(6r)^2\Big)\ge 0. \tag{6}
$$
At $h=t$, $B(1/6)=1/3$ gives $G_t^{\mathbb P}(\rho)\le 4/3$, and Markov + $1+x\ge e^{6x/7}$ on $[0,1/6]$ yield `(1)`. For `(2)`, fix $\mathbb P=\mathbb P_{z,t}$ and $D_t:=\lceil 2100 p\ln N\cdot(3/2)^t\rceil$. Pinning $y_u=2g_u-1$ where $\sigma_u^2=1-m_u^2<N^{-260p}$ costs $\le N^{-125p}$ in $L^2(\mathbb P)$. Direct truncation $Q_t^{\mathrm{pin}}:=\Pi_{\le D_t}^{\mathbb P}f_t^{\mathrm{pin}}=\sum_{|S|\le D_t}c_{S,\mathbb P}\prod_{u\in S}\frac{y_u-m_u}{\sigma_u}$ ($\sum c_{S,\mathbb P}^2\le 1$) has tail $\le\frac43 N^{-300p}$ by `(1)`; substituting [72F, Thm 1.1][72F]'s $P_u$ ($\|g_u-P_u\|_{L^2}^2\le N^{-600p}$) telescopes $\mathbb P$-orthogonally to squared error $\le 4 D_t N^{-340p}+N^{-250p}\le N^{-240p}$ at row degree $k^{O(1)}s^{\log_5(3/2)}$. Setting $\delta=v_{\mathrm{MAJ}_3}\log_5(3/2)$ in [71F, Lem 1.1][71F] proves `(2)` ($3^3<5\cdot 2^3$, $3^{141}<2^{141}5^{36}$, $3^{353}>2^{353}5^{88}$).

**(2)** For $Y_u=\prod_{j=1}^r y_{u,j}$ with $a_j:=1-m_{u,j}^2$, $S:=\sum a_j\le r$, and $\varepsilon\in[0,\frac{1}{18r}]$, $D_{Y_u}(1+\varepsilon)=\prod(1+\varepsilon a_j)-1\le e^{\varepsilon S}-1\le\frac32\varepsilon S$. If $S\le 1$, $\phi(m_u)\ge\sqrt{1-e^{-S}}\ge S/\sqrt 2$; if $S>1$, $\phi(m_u)>1/\sqrt 2$; in both cases $D_{Y_u}(1+\varepsilon)\le(3\varepsilon r)\phi(m_u)$. Putting $\varepsilon:=\frac{1}{18r}(3/2)^{-t}$ feeds `(5)–(6)` to give `(3)`. If $r\ge 4\cdot 3^t+64k$, [70F, Thm 1.3][70F] on $G=\mathbb Z_2^{3^t}$ ($d_0=0$, $\log_2|G|=3^t\le\sqrt s\ll\sqrt N$) gives $3/4$; if $r<4\cdot 3^t+64k$, maximizing $r(3/2)^t$ under $5^t r^2\le C_1 s$ peaks at $3^t=\Theta(r)$ ($45^t=\Theta(s)$) with degree $O(k^{5/2}s^{\log_{45}(9/2)})$, proving `(4)` ($9^2<45\cdot 2^2$, $9^{341}<2^{341}45^{136}$, $9^{683}>2^{683}45^{268}$). $\square$

### Theorem 1.2 (Product-Measure Weighted Khrapchenko, Read-Once $s^{1/3}$ Cap, Bin-Retained `68F`, & Saturation Boundary — Unconditional)
1. *(Weighted Khrapchenko & 1st-order $2/3$ wall):* *For any De Morgan formula $f:[D]^m\to\{-1,1\}$ with row multiplicities $(h_i)$ ($\sum h_i=L$, single-row leaf predicates) and any product law $\mathbb P=\prod\rho_i$ ($\mathrm{Inf}_i^{\mathbb P}(f):=\frac12\mathbb E[(f(X)-f(X^{(i)}))^2]$),*
$$
 \sum_{i=1}^m\frac{\big(\mathrm{Inf}_i^{\mathbb P}(f)\big)^2}{h_i}\le\mathrm{Var}_{\mathbb P}(f),\qquad
 \sum_{i=1}^m\sqrt{h_i\,\mathrm{Inf}_i^{\mathbb P}(f)}\le L^{3/4}\,\mathrm{Var}_{\mathbb P}(f)^{1/4}. \tag{7}
$$
   *Hence `68F`'s 1st-order singleton sum $\frac{1}{\sqrt D}\sum_i\sqrt{h_i\mathrm{Inf}_i^{\mathbb P}}$ hits $N^{(3v-2)/4}$ precisely at $v=2/3$; furthermore, $\sum_i h_i\mathrm{Inf}_i^{\mathbb P}\ge cL$ forces $\ge\frac c2 L$ leaf mass onto $S:=\{i:\mathrm{Inf}_i^{\mathbb P}\ge c/2\}$ of size $|S|\le\frac2c\sqrt L$ and average multiplicity $\ge\frac{c^2}{4}\sqrt L$.*
2. *(Arbitrary-depth read-once tilted influence cap):* *For every read-once De Morgan formula $f:[D]^s\to\{0,1\}$ and every product law $\mathbb P$ ($p:=\Pr_{\mathbb P}[f=1]$, $I_{01}^{\mathbb P}(f):=\sum_i\Pr[f(X)=1,f(X^{(i)})=0]$),*
$$
 I_{01}^{\mathbb P}(f)\le 4^{-1/3}s^{1/3}\big(p(1-p)\big)^{2/3}\le\frac{1}{4}s^{1/3}\qquad\Big(\sum_i\sqrt{h_i\mathrm{Inf}_i^{\mathbb P}}\le s^{2/3}\ll s^{3/4}\Big). \tag{8}
$$
3. *(Bin-retained `68F` price system past $2/3$ without global degree):* *Group light rows into dyadic bins $\mathcal B(w):=\{i:w\le h_i<2w\}$ of mass $s(w):=\sum_{i\in\mathcal B(w)}h_i\le s$. If $F=(F_j)$ satisfies [71F, Lem 1.1(1)][71F] and for all $(j,z,t)$ ($t\in[0,1-N^{-4}]$) its tilted tail outside $\bigcap_w\{|S\cap\mathcal B(w)|\le d(w)\}$ has $L^2(\mathbb P_{z,t})$ norm $\le N^{-110p}$ with*
$$
 s(w)\,d(w)\le k^C N^{1-\varepsilon_0}\quad\text{and}\quad\frac{d(w)}{w}\le k^C N^{\delta_0}\qquad\big(\forall w\in[1,H],\;0\le\delta_0\le 1/3,\;\varepsilon_0>0\big), \tag{9}
$$
   *then retaining $K_i\in\mathcal B(w_i)$ in [68F, (6)–(7)][68F] and dyadic-binning singletons yields w.p. $1-o(1)$ simultaneously for all $m\ge 1$, $\log T\ge m+\frac{3-\delta_0}{4}k-O_C(\sqrt k)$. Mixing read-once `AC^0`/LTF cells ($w=1,d(1)=k^{O(1)}$) with arbitrary repeated-variable subformulas of $s(w)\le N^{2/3-\eta}, d(w)\le w$ (e.g. $\mathrm{PAR}_{N^{1/3-\eta/2}}$, where unbinned `68F` stuck at $\frac23+\frac\eta8$) jumps unconditionally to **$3/4$**.*
4. *(Sharp saturation enemy):* *On the same $n=3^t$ variables, $F_{\mathrm{pm\text{-}same}}(x):=\mathrm{PAR}_n(x)\oplus\mathrm{MAJ}_3^{\circ t}(x)$ ($L=2(9^t+5^t)=\Theta(n^2)$) has exact $\mathrm{Inf}_i^U=1-2^{-t}$, saturating $\sum_i h_i\mathrm{Inf}_i^U=(1-2^{-t})L$ and $s(w)d(w)=\Theta(s^{3/2})$.*

*Proof.* **(1)** Karchmer–Wigderson induction partitions $f^{-1}(+1)\times f^{-1}(-1)=\bigsqcup_{\ell=1}^L(A_\ell\times B_\ell)$ by first separating leaf $\ell$ (row $i(\ell)$). For sensitive $(x,x^{(i)})\in A\times B$, $p_\ell(x_{-i}):=\rho_i(A_\ell(x_{-i})), q_\ell(x_{-i}):=\rho_i(B_\ell(x_{-i}))\in[0,1]$ give $\mathbb E[p_\ell q_\ell]\le\min(\mathbb P(A_\ell),\mathbb P(B_\ell))\le\sqrt{\mathbb P(A_\ell)\mathbb P(B_\ell)}$. Cauchy–Schwarz over $\ell:i(\ell)=i$ yields $\frac14\mathrm{Inf}_i^{\mathbb P}(f)^2/h_i\le\sum_{\ell:i(\ell)=i}\mathbb P(A_\ell)\mathbb P(B_\ell)$; summing over $i$ and applying Hölder $(4,4/3)$ proves `(7)`. For $\sum h_i\mathrm{Inf}_i^{\mathbb P}\ge cL$, $\mathrm{Inf}_i^{\mathbb P}\le 1$ gives $\sum_{i\in S}h_i\ge\frac c2 L$ while `(7)` gives $\sum_{i\in S}h_i^{-1}\le 4/c^2$, forcing $|S|\le\frac2c\sqrt L$.

**(2)** At $s=1$, $I_{01}^{\mathbb P}=p(1-p)\le 4^{-1/3}(p(1-p))^{2/3}$; complementation preserves `(8)`. For $f=g\wedge h$ ($s_1+s_2=s, p=p_1p_2$), induction + Hölder $(3,3/2)$ give $I_{01}^{\mathbb P}(f)\le 4^{-1/3}s^{1/3}(p_1p_2)^{2/3}(\sqrt{p_2}(1-p_1)+\sqrt{p_1}(1-p_2))^{2/3}\le 4^{-1/3}s^{1/3}(p(1-p))^{2/3}$ via ($u:=\sqrt{p_1},v:=\sqrt{p_2}$)
$$
 (1-p_1p_2)-\big(\sqrt{p_2}(1-p_1)+\sqrt{p_1}(1-p_2)\big)=(1-u)(1-v)(1-uv)\ge 0. \tag{10}
$$

**(3)** Dyadic-binning singletons in `68F` costs $\le(\log_2 H)^u\le k^p$ and retaining $K_i\in\mathcal B(w_i)$ upon release in `68F (6)` replaces $(|S|)_n$ in `68F`'s energy recursion by $\prod_{q=1}^n|S\cap\mathcal B(w'_q)|\le\prod_{q=1}^n d(w'_q)$ off $L^2$-tail $\le N^{-210p}$ (after $p$-pinning via [71F, Lem 1.1][71F]). Cauchy–Schwarz in bin $w$ ($\sum_{\mathcal B(w)}h_i=s(w)$, $|\mathcal B(w)|\le s(w)/w$) gives singleton cost $\sqrt{s(w)d(w)/D}\le k^{O(1)}N^{-\varepsilon_0/2}$, released pair cost $\frac{\sqrt{s\,s(w)Hd(w)}}{D\sqrt w}\le\frac{s\sqrt{H\,d(w)/w}}{D}\le k^{O(1)}N^{2v+\delta_0/2-3/2}$, and terminal pair cost $\frac{\sqrt{s\,s(w)H}}{D\sqrt w}\le k^{O(1)}N^{2v-3/2}$, yielding $v=(3-\delta_0)/4$. **(4)** Flipping any bit flips $\mathrm{PAR}_n$ always and $\mathrm{MAJ}_3^{\circ t}$ w.p. $2^{-t}$. $\square$

---

## Loop 2 · $t$-block Johnson–Khrapchenko slice-swap $B_2$ & sharp half-slice/monotone barriers (`Target B`)

Retain [72F, Loop 2][72F]'s fan-out-1 $B_2$ selector $P_{c(X)}$ (`65F (17)`, $Q\le\max(1,\frac{12L_f}{w_{\mathrm{par}}S})$ 2-hole pieces $F_v(X,P;y_1,y_2)$). For $1\le t\le N/2$ ($b:=N/t$ even) and $[N]=A_1\sqcup\cdots\sqcup A_t$ ($|A_q|=b$), put $\mathcal S_{\vec w}:=\prod_{q=1}^t\binom{A_q}{b/2}$ and define
$$
 \mathcal I_{\mathrm{blk}}(G):=\frac{N}{2}\,\Pr_{\substack{P\sim\mathrm{Unif}(\mathcal S_{\vec w}),\,q\sim\mathrm{Unif}([t])\\ i\in P\cap A_q,\,j\in A_q\setminus P}}\!\big[G(P)\ne G(P\oplus e_i\oplus e_j)\big]\qquad\big(\mathcal I_{\mathrm{slice},N/2}\text{ at }t=1\big). \tag{11}
$$

### Theorem 2.1 (Unconditional $t$-Block Johnson–Khrapchenko & Slice-Swap $B_2$ Bound Breaking `72F Thm 2.2`)
1. *($t$-block Johnson–Khrapchenko — sharp constant $1$, $t$-free):* *Every De Morgan formula $G:\mathcal S_{\vec w}\to\{0,1\}$ of payload-leaf size $L_P$ and density $\alpha:=|G^{-1}(1)\cap\mathcal S_{\vec w}|/|\mathcal S_{\vec w}|$ obeys*
$$
 \mathcal I_{\mathrm{blk}}(G)\le 2\sqrt{\alpha(1-\alpha)\,L_P}\le\sqrt{L_P}, \tag{12}
$$
   *attained sharply ($1=\sqrt 1$) on every dictator $P_r$ and every $t$.*
2. *(Slice-swap super-Nečiporuk bound with unlimited $t$-block-symmetric `XOR`s):* *Collapse all $t$-block-symmetric payload subtrees (functions of $(|P_{A_1}|,\dots,|P_{A_t}|)$—at $t=1$, all symmetric functions of $|P|$, including `72F Thm 2.2`'s $S_m(P)=\bigoplus_{r=1}^m\mathbf 1[|P|\ge a_r]$ at arbitrary $m\le N$ and `71F`'s $\bigoplus_{j=1}^N P_j$, with unlimited `XOR`/`NOT` count & leaf multiplicity) to constants on $\mathcal S_{\vec w}$, and let $K_{\oplus,\mathrm{ns},v},\kappa_{\mathrm{ns}}$ count only remaining non-block-symmetric $\{\oplus,\leftrightarrow\}$ gates and payload-leaf multiplicities per piece. W.p. $1-o(1)$ over uniform balanced $g$, whenever $\kappa_{\mathrm{ns}}(2K_{\oplus,\mathrm{ns},\max}+1)\le N/k^{92}$,*
$$
 L_f=\Omega\!\left(\frac{N^{9/4}}{\big(\kappa_{\mathrm{ns}}(K_{\oplus,\mathrm{ns},\max}+1)\big)^{1/4}\log^{23}N}\right). \tag{13}
$$
3. *(Slice-averaged swap bound):* *$I_{\mathrm{swap}}(G):=\mathbb E_{w\sim\mathrm{Bin}(N,1/2)}[\mathbf 1_{1\le w\le N-1}\frac N2\Pr_{P\in\mathcal S_w,i\in P,j\notin P}(G(P)\ne G(P\oplus e_i\oplus e_j))]$ obeys $I_{\mathrm{swap}}(G)\le 6 I_P(G)+Ne^{-N/8}$ and $I_{\mathrm{swap}}(\widetilde G\oplus\phi(|P|))=I_{\mathrm{swap}}(\widetilde G)$, lifting [72F, Thm 2.1(1)][72F]'s $\sigma$-unate bound past arbitrary symmetric-slice `XOR` perturbations.*

*Proof.* **(1)** Push negations to leaves ($L_P$ unchanged) and KW-partition $A\times B=\bigsqcup_{\ell=1}^{L_P}(A_\ell\times B_\ell)$ ($A=G^{-1}(1)\cap\mathcal S_{\vec w}, B=G^{-1}(0)\cap\mathcal S_{\vec w}$). An intra-block swap $(x,y)\in A_\ell\times B_\ell$ ($y=x\oplus e_i\oplus e_j$) must separate at leaf $\ell$'s coordinate $r\in A_q$, forcing $q'=q$ and (WLOG positive $P_r$) $i=r$, $z:=x\setminus\{r\}=y\setminus\{j\}\in\mathcal S_{b/2-1}(A_q\setminus\{r\})\times\prod_{q'\ne q}\mathcal S_{b/2}(A_{q'})$. With $a_\ell(z):=\mathbf 1[z\cup\{r\}\in A_\ell]\in\{0,1\}$ and $b_\ell(z):=\#\{j\in A_q\setminus(z\cup\{r\}):z\cup\{j\}\in B_\ell\}\in[0,b/2]$, $\sum a_\ell=|A_\ell|$ and $\sum b_\ell=\frac b2|B_\ell|$ give $|E_\ell|=\sum a_\ell b_\ell\le\min(\frac b2|A_\ell|,\frac b2|B_\ell|)\le\frac b2\sqrt{|A_\ell|\,|B_\ell|}$. Cauchy–Schwarz over $\ell\in[L_P]$ yields $|E_{\mathrm{blk}}|\le\frac b2\sqrt{L_P|A|\,|B|}$; dividing $2|E_{\mathrm{blk}}|$ by $|\mathcal S_{\vec w}|\frac{Nb}{4}$ and multiplying by $\frac N2$ cancels $b,t$ identically to prove `(12)`.

**(2)** For every $(P,q,i,j)$ ($P'=P\oplus e_i\oplus e_j\in\mathcal S_{\vec w}$), $f(X,P)\ne f(X,P')$ on $D_i$; [71F, Thm 4.2(1)–(2)][71F]'s global 8-skeleton union bound holds uniformly across all $(P,P')$, so averaging over $(P,q,i,j)$ and multiplying by $\frac N2$ gives
$$
 \frac{N}{4}\big(1-o(1)\big)\le\sum_{v=1}^Q\sum_{(y_1,y_2)\in\{0,1\}^2}\mathbb E_{X\sim\mu}\!\Big[\mathcal I_{\mathrm{blk}}\big(F_v(X,\cdot\,;y_1,y_2)\big)\Big]. \tag{14}
$$
Freezing $t$-block-symmetric subtrees on $\mathcal S_{\vec w}$ and Steiner-cutting at the $K_{\oplus,\mathrm{ns},v}$ remaining $\{\oplus,\leftrightarrow\}$ gates and their LCAs gives $\le 2K_{\oplus,\mathrm{ns},v}+1$ De Morgan subpieces with disjoint leaves summing to $\le\kappa_{\mathrm{ns}}N$; `(12)` + Cauchy–Schwarz bound $\mathcal I_{\mathrm{blk}}(T_v)\le 4\sqrt{(2K_{\oplus,\mathrm{ns},\max}+1)\kappa_{\mathrm{ns}}N}$, and [71F, Thm 4.2(2)][71F] proves `(13)`. **(3)** On $w\in[N/4,3N/4]$, triangle inequality through $P\setminus\{i\}$ gives $\Pr[G(P)\ne G(P\oplus e_i\oplus e_j)]\le(1+\frac{N-w+1}{N-w})\Pr[G(P)\ne G(P\setminus\{i\})]\le 3\Pr[G(P)\ne G(P\setminus\{i\})]$; weighting by $\frac wN\ge\frac14$ and $\Pr[\mathrm{Bin}\notin[N/4,3N/4]]\le 2e^{-N/8}$ finishes. $\square$

### Theorem 2.2 (Sharp Transverse Half-Slice Parity Barrier & Single-Slice Monotone-vs-Formula Separation — Unconditional)
1. *(Transverse half-slice parity escapes every fixed $t$-block slice):* *For any fixed $[N]=\bigsqcup_{q=1}^t A_q$ ($|A_q|=b=N/t$ even), taking $B$ to pick $b/2$ indices from each $A_q$, $H_m^{(B)}(P):=\bigoplus_{r=1}^m\mathbf 1[|P_B|\ge a_r]$ ($K_\oplus=m-1$, `0` negations, $a_r=\lfloor\frac{N/2-m}{2}\rfloor+r$) obeys $\mathcal I_{\mathrm{blk}}(H_m^{(B)})=\Theta(m\sqrt N)$ ($\Omega(N)$ at $K_\oplus=\Theta(\sqrt N)$); at full parity $m=N/2$,*
$$
 \mathcal I_{\mathrm{blk}}\big(|P_B|\bmod 2\big)=\frac{Nb}{4(b-1)}>\frac{N}{4}\qquad\Big(\frac{N^2}{4(N-1)}\text{ at }t=1\Big). \tag{15}
$$
2. *(Single-slice monotone-vs-formula separation):* *At $t=1$ ($|A|=N/2$), the pure monotone function $G_H(P):=\mathbf 1[|P|\ge\frac N2+1]\vee(\mathbf 1[|P|\ge\frac N2]\wedge(|P_A|\bmod 2))$ ($K_\oplus=K_\neg=0$, cube influence $I_P(G_H)=\Theta(\sqrt N)$) obeys*
$$
 \mathcal I_{\mathrm{slice},N/2}(G_H)=\frac{N^2}{4(N-1)}>\frac{N}{4}\gg\sqrt N\qquad\Big(\text{forcing }L_P\ge\frac{N^4}{16(N-1)^2}=\Omega(N^2)\text{ via }(12)\Big). \tag{16}
$$

*Proof.* **(1)** Independent $X_q:=|P\cap A_q\cap B|\sim\mathrm{Hypergeom}(b,b/2,b/2)$ have $\mathbb E[X_q]=b/4, \mathrm{Var}(X_q)=\frac{b^2}{16(b-1)}$ ($\mathrm{Var}(|P_B|)=\Theta(N)$), and expected crossing swap fraction $\mathbb E[\frac{X_q^2+(b/2-X_q)^2}{(b/2)^2}]=\frac{b}{2(b-1)}$, giving `(15)` and $\Theta(m\sqrt N)$. **(2)** Incomparability on $\mathcal S_{N/2}$ makes $G_H$ monotone while matching $|P_A|\bmod 2$ on $\mathcal S_{N/2}$. $\square$

---

## Loop 3 · Mandatory `TRY 72W.mpo → 73F.qchannel`: Unconditional **`STOP`** + Native Rank-1 Adjoint Channel (`Target C`)

**Verdict: UNCONDITIONAL `STOP` (`STOP 72W.mpo → 73F.qchannel`).** Direct transfer of [72W, Thm 3.1(3)][72W]'s Unitary-Fiber MPO contraction into [70F, Lem 1.1][70F] / [71F, Thm 3.1][71F] fails for four structural reasons (`Thm 3.1`); natively, starting the adjoint quantum channel from rank-1 $w w^*$ eliminates $d_\rho$ and beats $\alpha=1/4$ (`Thm 3.2`).

### Theorem 3.1 (`STOP 72W.mpo → 73F.qchannel`: Four Structural Obstructions — Unconditional)
1. *(Simple-group obstruction):* *`72W Thm 3.1(3)` requires a semidirect product $H\ltimes\mathbb F_p^{a\times l}$ with abelian normal subgroup. Barrington's $S_5$ ($A_5$ simple, class sizes $(1,15,20,12,12)$, trivial $Z(S_5)$) and Thorp's $S_{M_{\mathrm w}}$ ($M_{\mathrm w}\ge 5$) have **no nontrivial abelian normal subgroup** and zero unitary-fiber representations $\rho_{\mathcal O}$.*
2. *(Exact $d_\rho$ tightness at $d=0$):* *For any symmetric step law $M_i=\lambda I_{d_\rho}$ (`70F`'s $D_4$, `71F`'s Thorp sweeps), $\|\Pi_{\le 0}^{\mathbb P}\rho(Z)\|_F^2=d_\rho|\lambda|^{2m}$ attains $d_\rho$ with exact equality.*
3. *(Table-tilt coupling breaks same-row fiber orthogonality):* *Under $\rho_i^{(t)}(x,y)=\frac{1+tz_ig(x,y)}{D}$ on $D=8$ ($x\in\mathbb F_2^2,y\in\mathbb F_2,\phi(x)=x_0$) with balanced $g(x_0,x_1,y)=(-1)^{y\oplus(x_0\wedge x_1)}$, $g(0,0,y)=g(1,0,y)=(-1)^y$ produces nonzero distinct-fiber overlap*
$$
 \big(B_\psi B_\psi^*\big)_{(0,0),(1,0)}=\sum_{y\in\mathbb F_2}\sqrt{\rho_i^{(t)}(0,0,y)\rho_i^{(t)}(1,0,y)}\,(-1)^y=\frac{t}{4}\ne 0\qquad\big(1/8\text{ at }t=1/2\big), \tag{17}
$$
   *breaking `72W (9)`'s rank-1 block diagonalization.*
4. *(Split-row degree-$2d$ nuclear-norm blowup):* *Even on disjoint rows ($\mathbb P=\mathbb P_X\otimes\mathbb P_Y$), $A(X,Y)=\prod_{i=1}^d(-1)^{\langle x_i,y_i\rangle}$ ($x_i,y_i\in\mathbb F_2^b,\|A\|_{L^2}=1$) has $A_A A_A^\top=2^{-bd}I_{2^{bd}}$ and exact $\|A_A\|_*=2^{bd/2}$ ($D^{d/2}$), making `72W` duality $\|A_A\|_*\|A_G\|_{\mathrm{op}}$ exponentially weaker than `70F (1)`'s alphabet-free $4^{2d}$.* $\square$

### Theorem 3.2 (Native Rank-1 Adjoint Channel & Optimized $\alpha$ — Unconditional; Thorp Corollary Under `OAI238_ThorpMixingHyp`)
1. *(Unconditional $d_\rho$-free vector-state contraction):* *For any finite group $G$, unitary rep $\rho:G\to U(d_\rho)$, independent $h_i(X_i)\in G$ under $\mathbb P=\prod\mu_i$ ($M_i=\mathbb E_{\mu_i}[\rho(h_i)]$, $\gamma_{\rho,i}=1-\|M_i\|_{\mathrm{op}}^2$), $w\in\mathbb C^{d_\rho}$, $\alpha\in(0,1)$, and $d\ge 0$,*
$$
 \big\|\Pi_{\le d}^{\mathbb P}\big(\rho(Z)w\big)\big\|_{L^2(\mathbb P;\ell^2)}^2\le\|w\|_2^2\cdot\alpha^{-d}\prod_{i=1}^m\big(1-(1-\alpha)\gamma_{\rho,i}\big)\qquad\text{($d_\rho$-free)}. \tag{18}
$$
   *On uniform $\gamma_{\rho,i}\ge\gamma$ ($d<\gamma m$), optimal $\alpha_*:=\frac{d(1-\gamma)}{\gamma(m-d)}$ yields $(1-\gamma)^m(\frac{\gamma}{1-\gamma})^d\frac{m^m}{d^d(m-d)^{m-d}}$ ($2^{-2m+d\log_2(3em/d)}$ at $\gamma=3/4$, beating `70F`'s $\alpha=1/4$, e.g. $\frac19<\frac{2401}{16384}$ at $m=4,d=1$).*
2. *(Thorp Corollary — Conditional on `OAI238_ThorpMixingHyp`, [71F, Loop 3][71F]):* *Applying `(18)` to $w=e_{\vec a_0}\in V_{q_0}$ ($\|e_{\vec a_0}\|_2=1$) in [71F, Thm 3.1][71F] eliminates $d_\rho=M_{\mathrm w}^{q_0}$ from the contraction bound and removes `71F`'s $M_{\mathrm w}^{q_0}\le N$ ceiling: whenever $M_{\mathrm w}^{q_0}\alpha^{-d}(1-\frac34(1-\alpha))^B\le N^{-12}$ ($B\ge 2q_0 d_{\mathrm{net}}+4d+24k$ at $\alpha=1/4$, or $B\ge\frac12 q_0 d_{\mathrm{net}}+6k+O(d\log(B/d))$ at $\alpha_*$), w.p. $1-o(1)$ over uniform $g$, $\log T\ge m+\frac{3-\delta}{4}k-O(\sqrt k)$ even for $M_{\mathrm w}^{q_0}\gg N$.*

*Proof.* **(1)** Running adjoint CP maps $\widetilde{\mathcal M}_i(A):=M_i A M_i^*$ and $\widetilde{\mathcal E}_i(A):=\mathbb E[\Delta_i A\Delta_i^*]$ backwards from rank-1 $w w^*$ ($\operatorname{tr}(w w^*)=\|w\|_2^2$), trace preservation of $\widetilde{\mathcal M}_i+\widetilde{\mathcal E}_i$ and $\operatorname{tr}(\widetilde{\mathcal M}_i(A))\le(1-\gamma_{\rho,i})\operatorname{tr}(A)$ on $A\succeq 0$ contract $\widetilde{\mathcal T}_i^{(\alpha)}:=\widetilde{\mathcal M}_i+\alpha\widetilde{\mathcal E}_i$ by $\le 1-(1-\alpha)\gamma_{\rho,i}$ per step, proving `(18)`. **(2)** Pairing $A_{j,Z}-\frac1K\sum_\sigma A_{j,\sigma}=\langle u_j,\rho_{V_{q_0}}(\pi)e_{\vec a_0}\rangle$ ($K=M_{\mathrm w}^{q_0}, \mathbb E[\|u_j\|_2^2]\le K$) with `(18)` bounds each cell error by $\sqrt{K\alpha^{-d}(1-\frac34(1-\alpha))^B}\le N^{-6}$; `71F`'s Hoeffding–Serfling event unions only over single-row Boolean controls, needing no $M_{\mathrm w}^{q_0}\le N$ cap. $\square$

---

## Replay and verification boundary (CPU Core 6)

```sh
d=rhofloor/sketches/blueprints/seam_73f_weighted_efron_comp_and_slice_b2 && p="$d/probe_seam73f.py"
taskset -c 6 python3 -B "$p" && taskset -c 6 python3 -O -W error -B "$p"
taskset -c 6 ./tools/mutate "$p" --data-checks --check-opt
taskset -c 6 ./tools/mutate "$p" --seed 73 --limit 8 --check-opt
```

* **Hygiene & `-O` parity:** [probe_seam73f.py](probe_seam73f.py) (`19,946` B, `0.032 s`, SHA-256 `ea4f1c7bffd3077ef285a9acc16ab9e41a821c245fb0c4c058bcb51b0cf265c7`) uses `int` and `fractions.Fraction` only (`0` `assert`s, `0` floats). Normal and `-O -W error -B` runs exit `0` with empty stderr and byte-identical `500`-B stdout, SHA-256 `bd884418863bc9f2bba49e494fb2aa7ec2aec34c3b12977fb33207972be85625`.
* **Witnesses (`5` obligations, `25` coords):** **(1)** `maj3_exp_tail`: Bernstein `(3, 25/6, 17/12)`, `125`-pt $\phi_1\phi_2\le 2\phi_v$ (`min=0`), `512`-state 9-bias $\mathrm{MAJ}_3^{\circ 2}$ exact $D_v$ at $\rho=29/27$ (`340037307169523441/292822943423500800 < 4/3`), `64`-state $\mathrm{MAJ}_3\!\circ\!\mathrm{PAR}_2$ (`520673155157033/495898225920000 < 4/3`), integer certs $v_{\mathrm{MAJ}_3}\in(0.705,0.706)$ ($>9/13$), $v_{\mathrm{mix}}\in(0.682,0.683)$ ($>2/3$); **(2)** `weighted_khrap_ro`: biased $\mathrm{MAJ}_3$ `323033/12960000 < 899/3600`, `25`-pt `(1-u)(1-v)(1-uv)`, RO4 `I=2993/18000` (`I^3 < Var^2`), bin-`68F` `65/96 -> 3/4` (`sing=-1/16`), `512`-state $\mathrm{PAR}_9\!\oplus\!\mathrm{MAJ}_3^{\circ 2}$ ($E_h=159=\frac34 L$); **(3)** `johnson_khrap`: $N=6$ dict `1`, `S3` `75/16 -> 0`, 6-leaf `G6` KW partition (`40` edges, slack `896/225`, `I=4/3`), $N=8$ $t=2$ dict `1`, `H4_A -> 0`, $N=4$ swap `5/8` (`I_cube(g4^sym)=2`); **(4)** `halfslice_barrier`: `H3=9/5`, `64`-state monotone `G_H` (`9/5` vs `15/8`), $N=8$ $t=2$ trans `8/3` ($\alpha=4/9$), $N=16$ `64/15 > 4` ($L\ge 19$); **(5)** `stop_mpo_rank1`: $A_5$ simple (`[1,60]`, $Z(S_5)=1$), $D_4$ $d=0$ `1/32`, $D=8$ tilt `1/8`, $H_4$ $\|A\|_*=2$, $D_4$ rank-1 ES `(1/32,3/16,13/32,3/8)` (`sum=1`, `d<=1: 7/32`) vs Frob (`sum=2`), $\alpha=1/9$: `1/9 < 2401/16384`.
* **Mutations & open scope:** `--data-checks --check-opt`: **25/25 `TARGETED`** (normal & `-O`); `--seed 73 --limit 8 --check-opt` and `--limit 16`: **100% `KILLED_EXC`** (`8/8` and `16/16` in both modes / `1,843` candidates). Unrestricted universal composition across arbitrary non-group high-$h_i$ formulas remains $2/3$ (and arbitrary-depth read-once exponential Efron–Stein tail beyond `Thm 1.2(2)`'s $s^{1/3}$ influence cap remains open); unrestricted fan-out-1 $B_2$ with $\kappa_{\mathrm{ns}}(K_{\oplus,\mathrm{ns},\max}+1)=\Omega(N/\log^{88}N)$ remains open beyond `Thm 2.1`.
