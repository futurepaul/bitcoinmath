# Seam 74F · All-Tilt Read-Once Exponential Tail to $9/13$, Unequal-Block Venn JK & CRT–Paley Evasion, and `STOP 73W.shearer → 74F.mixedcomp` + Same-Row $\mathbb Z_2$ Collapse

Stage 1 (`v2` post-audit), base `50e22ed`, CPU Core 6. [Exact rational replay](probe_seam74f.py). Binary logs ($\log=\log_2$, $\ln$ natural), $N=2^k, D=N/2$. All five main theorems (`Thm 1.1`, `Thms 2.1–2.2`, `Thms 3.1–3.2`) are **100% unconditional (zero external hypotheses)**; external preprint context (`OAI127_GotsmanLinialHyp` from `github.com/openai/math #127`, scoped in [73W][73W]), transfer verdicts, and open boundaries are separated explicitly.

[68F]: ../seam_68f_cat0_tensor_comp_and_uncapped_b2/SEAM_REPORT.md
[70F]: ../seam_70f_breaking_twothirds_and_joint_b2_cover/SEAM_REPORT.md
[71F]: ../seam_71f_sperner_cheb_comp_and_b2_wire_entropy/SEAM_REPORT.md
[72F]: ../seam_72f_iterated_maj3_and_fanout1_b2/SEAM_REPORT.md
[73F]: ../seam_73f_weighted_efron_comp_and_slice_b2/SEAM_REPORT.md
[73W]: ../seam_73w_dense_corr_shells_and_simplicial_entropy/SEAM_REPORT.md

| Target | Headline Result & Verdict |
|---|---|
| **A · All-RO tail & $9/13$** (`Thm 1.1`) | **Unconditional:** $G_{g_1\wedge g_2}^{\mathbb P}=G_{g_1}^{\mathbb P}G_{g_2}^{\mathbb P}$, $D_{\neg h}^{\mathbb P}=D_h^{\mathbb P}$, and $\Psi(s,p)=\varepsilon s^{1/3}(p(1-p))^{3/4}$ ($\varepsilon=\frac{1}{400}S^{-1/3}$) prove **$W_{>d}^{\mathbb P}(f)\le\frac27\exp(-\frac{d}{401 S^{1/3}})$** for **every** arbitrary-depth read-once De Morgan $f$ of size $S$ and **all** $\mathbb P$, giving **$v_{\mathrm{RO}}=\frac{9}{13}\approx 0.6923$** (**$v_{\mathrm{RP}}=\frac{27}{40}=0.675$** on $T\circ\mathrm{PAR}_r$; $3/4$ for $r\ge\frac{4}{\gamma_0}(4S+34k)$). |
| **B · Unequal JK & CRT–Paley** (`Thms 2.1–2.2`) | **Unconditional:** Unequal-block JK $\mathcal I_{\Pi,\vec w}(G)\le 2\sqrt{\alpha(1-\alpha)L_P}\le\sqrt{L_P}$ holds for **all** $(b_q,w_q)$; Venn $\Pi=\bigvee_{u=1}^r\{B_u,\bar B_u\}$ crushes **all $r\le k-1$ overlapping half-slice parities $H_m^{(B_u)}$ simultaneously**. Conversely (`Thm 2.2`): uniform random $\Pi$ collapses to $t=1$, while three monotone CRT–Paley functions ($K_\oplus=K_\neg=0,I_P=\Theta(\sqrt N)$) on $p_1<p_2<p_3\in(N^{1/3},8N^{1/3})$ evade **every** even-block $\Pi$ at $\max_\ell\mathcal I_{\Pi,\vec b/2}(G_{\mathrm{mon},\ell})=\Omega(N)$. |
| **C · `73W.shearer → 74F.mixedcomp`** (`Thms 3.1–3.2`) | **Unconditional `STOP` + Same-Row $\mathbb Z_2$ Collapse:** Blocked by $W_k^U(\mathrm{PAR}_n\oplus f)=W_{n-k}^U(f)$ ($W_{>4}^U=\frac{219}{256}$), $D\le n/2$ entropy blindness ($H_{\le D}\to 0$ vs. $W_{>D}\to 1$), $\Delta_{\mathrm{bag}}=N_{\mathrm{bags}}$, and tilt coupling. Natively (`Thm 3.2`), $L^2(\mathbb P_{z,1})$ & $L^2(U^m)$ $\mathbb Z_2$-contraction decouples same-row $\mathrm{PAR}_n(y)\oplus T(y)$, reaching **$v_{\mathrm{pRO}}=\frac{18}{25}=0.72$** and **$v_{\mathrm{pM}}=\frac{6}{8+\log_3(3/2)}\approx 0.7169>v_{\mathrm{MAJ}_3}>\frac{9}{13}$**. |

---

## Loop 1 · All-tilt read-once exponential tail & $9/13$ composition (`Target A`)

Use [68F, Loops 2–3][68F] and [71F, Lemma 1.1][71F] parameters on $[D]^m$ over **uniform balanced sign tables** $g:[D]\to\{-1,1\}$ ($\bar g:=\mathbb E_U[g]=0$, $|g^{-1}(\pm 1)|=D/2$, $D=N/2$, $0\le\delta\le 1/3$, $p_*:=\lfloor\sqrt k\rfloor$, $v=(3-\delta)/4$, $\gamma=(1-\delta)/2$, $s=2^{\lfloor vk\rfloor-C_0 p_*}$, $H=2^{\lfloor\gamma k\rfloor}$, $\mathbb P_{z,t}=\prod_{i=1}^m\rho_i^{(t)}$ with row densities $\rho_i^{(t)}(x)=\frac{1+tz_ig(x)}{D}$ summing to $1+tz_i\bar g=1$). For $\{0,1\}$-valued $h$ on $(\mathcal X,\mathbb P)$ with mean $p_h=\mathbb E_{\mathbb P}[h]\in[0,1]$ and $\mathbb P$-orthogonal Efron–Stein decomposition $h=\sum_U h_U$ ($W_j^{\mathbb P}(h):=\sum_{|U|=j}\mathbb E_{\mathbb P}[h_U^2]$, $W_0^{\mathbb P}(h)=p_h^2$, $\sum_{j\ge 1}W_j^{\mathbb P}(h)=p_h(1-p_h)$, $W_j^{\mathbb P}(2h-1)=4W_j^{\mathbb P}(h)$ for $j\ge 1$), set for $\rho\ge 1$:
$$
 G_h^{\mathbb P}(\rho):=\sum_{j\ge 0}\rho^j W_j^{\mathbb P}(h),\qquad
 D_h^{\mathbb P}(\rho):=G_h^{\mathbb P}(\rho)-p_h=\sum_{j\ge 1}(\rho^j-1)W_j^{\mathbb P}(h)\ge 0. \tag{1}
$$

### Theorem 1.1 (Unconditional All-Tilt Read-Once Exponential Tail to $v_{\mathrm{RO}}=9/13$ & $T\circ\mathrm{PAR}_r$ to $27/40$)
*Let $f:\mathcal X_1\times\cdots\times\mathcal X_S\to\{0,1\}$ be **any** arbitrary-depth read-once De Morgan formula of leaf size $S\ge 1$ over $\{\wedge,\vee,\neg\}$ with single-coordinate Boolean leaf predicates, under **any** product law $\mathbb P=\prod_{u=1}^S\rho_u$ ($p_f:=\Pr_{\mathbb P}[f=1]\in[0,1]$).*
1. *(Universal all-tilt excess barrier & exponential degree tail):* *At $\varepsilon:=\frac{1}{400}S^{-1/3}$ ($\rho:=1+\varepsilon$),*
$$
 D_f^{\mathbb P}\!\left(1+\frac{1}{400\,S^{1/3}}\right)\le\frac{1}{400}\big(p_f(1-p_f)\big)^{3/4},\qquad
 W_{>d}^{\mathbb P}(f)\le\frac{2}{7}\exp\!\left(-\frac{d}{401\,S^{1/3}}\right)\quad(\forall d\ge 1), \tag{2}
$$
   *so $W_{>d}^{\mathbb P}(2f-1)\le\frac87\exp(-\frac{d}{401 S^{1/3}})$. Suppose after heavy-row fixing each light cell $f_j(X)\in[0,1]$ ($\sum_j f_j\le B_0=O(1)$) is built from read-once De Morgan formulas $T_\nu(g_{\nu,1}(X),\dots,g_{\nu,S_\nu}(X))$ ($S_\nu\le C_1 s$) over pairwise row-disjoint $\Delta=O(1)$ read-once `AC^0` leaves ([72F, Thm 1.1][72F], $w_0\le C_w k$; single-row leaves at $\Delta=0,w_0=1$) either (a) by an $O(1)$-term affine combination on arbitrary rows, or (b) by an $O(1)$-state Boolean combination $L_{j,Z(X)}(X)$ across **pairwise row-disjoint** syndromes $Z=(T_1,\dots,T_{r_0})\in\{0,1\}^{r_0}$ ($r_0=O(1)$). Then w.p. $1-o(1)$ over uniform balanced $g$ simultaneously for all $m\ge 1$:*
$$
 \log T_{\mathrm{prot}}\ge m+v_{\mathrm{RO}}\,k-O(\sqrt k),\qquad
 v_{\mathrm{RO}}:=\frac{3}{4+1/3}=\frac{9}{13}=0.692307\dots>\frac{2}{3}. \tag{3}
$$
2. *(Read-once composition with disjoint parities $T\circ\mathrm{PAR}_r$ past $2/3$):* *For any read-once De Morgan formula $T:\{0,1\}^S\to\{0,1\}$ on disjoint $r$-parities $F_{T,r}(Y):=T(\mathrm{PAR}_r(Y^{(1)}),\dots,\mathrm{PAR}_r(Y^{(S)}))$ ($r\ge 1$) under any product law $\mathbb P$ ($p_F:=\Pr_{\mathbb P}[F_{T,r}=1]$),*
$$
 D_{F_{T,r}}^{\mathbb P}\!\left(1+\frac{1}{800\,r\,S^{1/3}}\right)\le\frac{1}{400}\big(p_F(1-p_F)\big)^{3/4},\qquad
 W_{>d}^{\mathbb P}\big(F_{T,r}\big)\le\frac{2}{7}\exp\!\left(-\frac{d}{801\,r\,S^{1/3}}\right)\quad(\forall d\ge 1). \tag{4}
$$
   *For pairwise distinct single-row parity leaves $y_{u,j}:[D]\to\{0,1\}$ of **$B_2$-circuit size $\le k^2 H$** and uniform variance $\gamma_{u,j}^{\mathrm{unif}}=4p_{u,j}^U(1-p_{u,j}^U)\ge\gamma_0>0$, under De Morgan budget $S r^2\le C_1 s$, w.p. $1-o(1)$ over uniform balanced $g$ simultaneously for all $m\ge 1$, $\log T_{\mathrm{prot}}\ge m+\frac34 k-O(\sqrt k)$ if $r\ge\frac{4}{\gamma_0}(4S+34k)$, and unconditionally for all $(T,S,r)$:*
$$
 \log T_{\mathrm{prot}}\ge m+v_{\mathrm{RP}}\,k-O(\sqrt k),\qquad
 v_{\mathrm{RP}}:=\frac{3}{4+4/9}=\frac{27}{40}=0.675>\frac{2}{3}. \tag{5}
$$

*Proof.* **(1)** For any subformula $g$ of leaf size $s\in[1,S]$ and mean $p_g=\mathbb E_{\mathbb P}[g]\in[0,1]$: at $s=1$, $W_0^{\mathbb P}(g)=p_g^2,W_1^{\mathbb P}(g)=p_g(1-p_g),W_{j\ge 2}^{\mathbb P}(g)=0$, so $D_g^{\mathbb P}(1+\varepsilon)=\varepsilon p_g(1-p_g)$; for $g=\neg h=1-h$, $(1-h)_U=-h_U$ ($\forall U\ne\varnothing$) gives $D_{\neg h}^{\mathbb P}(\rho)=D_h^{\mathbb P}(\rho)$. For $g=g_1\wedge g_2=g_1 g_2$ on disjoint $V_1\sqcup V_2$ ($p_g=p_1 p_2$), product independence yields $\mathbb E_{X_i}[g_{1,U_1}g_{2,U_2}]=0$ ($\forall i\in U_1\sqcup U_2$), so $(g_1 g_2)_{U_1\sqcup U_2}=g_{1,U_1}g_{2,U_2}$, $W_{U_1\sqcup U_2}^{\mathbb P}(g_1 g_2)=W_{U_1}^{\mathbb P}(g_1)W_{U_2}^{\mathbb P}(g_2)$, $G_{g_1\wedge g_2}^{\mathbb P}(\rho)=G_{g_1}^{\mathbb P}(\rho)G_{g_2}^{\mathbb P}(\rho)=(p_1+D_1)(p_2+D_2)$, and
$$
 D_{g_1\wedge g_2}^{\mathbb P}(\rho)=p_2 D_{g_1}^{\mathbb P}(\rho)+p_1 D_{g_2}^{\mathbb P}(\rho)+D_{g_1}^{\mathbb P}(\rho)D_{g_2}^{\mathbb P}(\rho), \tag{6}
$$
while $g_1\vee g_2=\neg(\neg g_1\wedge\neg g_2)$ gives $D_{g_1\vee g_2}^{\mathbb P}(\rho)=(1-p_2)D_{g_1}^{\mathbb P}(\rho)+(1-p_1)D_{g_2}^{\mathbb P}(\rho)+D_{g_1}^{\mathbb P}(\rho)D_{g_2}^{\mathbb P}(\rho)$.

Set $c_*:=\frac{1}{400}$ ($\sqrt{c_*}=\frac{1}{20}$), $\varepsilon:=c_* S^{-1/3}$, and $\Psi(s,p):=\varepsilon s^{1/3}(p(1-p))^{3/4}=\Psi(s,1-p)$. We induct $D_g^{\mathbb P}(1+\varepsilon)\le\Psi(s,p_g)$ bottom-up. At $s=1$, $p_g(1-p_g)\le\frac14\implies(p_g(1-p_g))^{1/4}\le 2^{-1/2}<1$, so $\varepsilon p_g(1-p_g)\le\Psi(1,p_g)$; negation preserves $\Psi$. By $\Psi(s,1-p)=\Psi(s,p)$ and monotonicity of `(6)` on $\mathbb R_{\ge 0}^2$, `AND` and `OR` reduce to proving for all $s_1,s_2\ge 1$ ($s:=s_1+s_2\le S$) and $p_1,p_2\in[0,1]$:
$$
 p_2\Psi(s_1,p_1)+p_1\Psi(s_2,p_2)+\Psi(s_1,p_1)\Psi(s_2,p_2)\le\Psi(s,p_1 p_2). \tag{7}
$$
If $p_1=0$ or $p_2=0$, both sides vanish; if $p_1=1$, $\Psi(s_1,1)=0$ and $\Psi(s_2,p_2)\le\Psi(s,p_2)$ ($s_2<s$), and symmetrically for $p_2=1$. On $(p_1,p_2)\in(0,1)^2$, put $\lambda:=s_1/s\in(0,1)$, $u_s:=\varepsilon s^{1/3}\le c_*$, $q_i:=1-p_i\in(0,1)$, $Q:=1-p_1 p_2\in(0,1)$, $a:=q_1/Q\in(0,1)$, $b:=q_2/Q\in(0,1)$, and $w:=q_1 q_2/Q\in(0,1)$. Since $a+b-1=\frac{q_1+q_2-Q}{Q}=w$, $1=\frac{b}{1+w}+\frac{a}{1+w}\le b+a$. Dividing `(7)` by $\Psi(s,p_1 p_2)=u_s(p_1 p_2 Q)^{3/4}>0$, splitting $c_*\lambda^{1/3}(1-\lambda)^{1/3}w^{3/4}\le\lambda^{1/3}\Delta_1+(1-\lambda)^{1/3}\Delta_2$ ($\Delta_1:=c_* b w^{3/4},\Delta_2:=c_* a w^{3/4}$), and applying Hölder $(3,3/2)$ with $X_1:=p_2^{1/4}a^{3/4},X_2:=p_1^{1/4}b^{3/4}$ yield $\text{LHS}/\text{RHS}\le((X_1+\Delta_1)^{3/2}+(X_2+\Delta_2)^{3/2})^{2/3}$. From $(X^{3/2}+\frac32\sqrt X\,\Delta+\Delta^{3/2})^2-(X+\Delta)^3=X^{1/2}\Delta^{3/2}(2X+3\Delta-\frac34\sqrt{X\Delta})\ge 0$ ($\forall X,\Delta\ge 0$) and $\sqrt{X_1}\le a^{3/8},b<b^{3/8},\sqrt{X_2}\le b^{3/8},a<a^{3/8},a^{3/2}+b^{3/2}<2$,
$$
 (X_1+\Delta_1)^{3/2}+(X_2+\Delta_2)^{3/2}\le X_1^{3/2}+X_2^{3/2}+3c_*\,a^{3/8}b^{3/8}w^{3/4}+2c_*^{3/2}w^{9/8}. \tag{8}
$$
Put $\mu:=\sqrt{p_1},\nu:=\sqrt{p_2},x:=1-\mu,y:=1-\nu\in(0,1)$. By 4-term AM-GM and $\sqrt a\le\frac{1+a}{2}$, $X_1^{3/2}=(\nu a)^{3/4}(a^{3/2})^{1/4}\le\frac34\nu a+\frac18(a+a^2)$, so $X_1^{3/2}+X_2^{3/2}\le H(\mu,\nu):=\frac34(\nu a+\mu b)+\frac18(a+a^2+b+b^2)$. Using [73F, (10)][73F] ($Q-(\nu q_1+\mu q_2)=xy(1-\mu\nu)$) and $q_1+q_2=Q+q_1 q_2$ gives
$$
 8Q^2\big(1-H(\mu,\nu)\big)=xy\,R(\mu,\nu),\qquad
 R(\mu,\nu):=6(1-\pi^2)(1-\pi)+(1+\sigma+\pi)\big(\sigma^2+2\pi^2-2\pi-2\big), \tag{9}
$$
with $\pi:=\mu\nu\in(0,1),\sigma:=\mu+\nu\in[2\sqrt\pi,1+\pi]$ (also certified on $[0,1]^2$ by the $9\times 9$ $(8,8)$ Bernstein matrix of $R(1-x,1-y)$, $\min=\frac{125}{1568}>0$): if $\pi\le\frac19$, $R(\mu,\nu)\ge 6\cdot\frac{80}{81}\cdot\frac89-4(\frac{10}{9})^2=\frac{80}{243}$; if $\pi\ge\frac19$ ($t:=\sqrt\pi\in[\frac13,1]$), $\partial_\sigma[(1+\pi+\sigma)(\sigma^2+2\pi^2-2\pi-2)]\ge 2(t^4+2t^3+5t^2+2t-1)\ge\frac{50}{81}>0$ on $\sigma\ge 2t$ reduces to $R(t,t)$, where $u:=3t-2\in[-1,1]$ satisfies
$$
 729\,R(t,t)=350+150(1+u)^2+736u^2+1724u^2(1+u)+474u^4+108u^4(1+u)+8u^6\ge 350, \tag{10}
$$
so $1-H(\mu,\nu)\ge\frac{10}{243}\frac{xy}{Q^2}$. As $a\le\frac{2x}{Q},b\le\frac{2y}{Q},w\le\frac{4xy}{Q}$ give $a^{3/8}b^{3/8}w^{3/4}\le 2^{9/4}\frac{(xy)^{9/8}}{Q^{3/2}}<5\frac{xy}{Q^2}$ ($2^9<5^4$) and $w^{9/8}\le 4\frac{xy}{Q^2}$, `(8)` adds $\le(15c_*+8c_*^{3/2})\frac{xy}{Q^2}=\frac{77}{2000}\frac{xy}{Q^2}<\frac{10}{243}\frac{xy}{Q^2}$ ($18711<20000$), closing `(7)`.

For $d\ge 1$, $\rho^d W_{>d}^{\mathbb P}(f)\le p_f(1-p_f)+D_f^{\mathbb P}(\rho)\le\frac14+\frac{1}{400\cdot 2^{3/2}}<\frac27$ and $1+x\ge\exp(\frac{400}{401}x)$ on $[0,\frac{1}{400}]$ prove `(2)`. At $D_S:=\lceil 120000p_*\ln N\cdot S^{1/3}\rceil$ under $\mathbb P=\mathbb P_{z,t}$, single-row leaves obey $\|\Pi_{>D_S}^{\mathbb P}(T\circ g)\|_{L^2}^2=W_{>D_S}(T)\le N^{-290p_*}$, while $\Delta=O(1)$ `AC^0` leaves telescope orthogonally ([72F, Thm 1.1][72F], [73F, Thm 1.1(1)][73F]) to error $\le N^{-120p_*}$ at degree $k^{O(1)}s^{1/3}$. Closure (a) holds by linearity of $\Pi_{\le D_S}^{\mathbb P}$, closure (b) by orthogonal telescoping across disjoint row supports at degree $\le r_0 D_S$, and [71F, Lem 1.1][71F] ($\delta=v_{\mathrm{RO}}/3$) proves `(3)`.

**(2)** For $g_u=\mathrm{PAR}_r(Y^{(u)})=\frac{1-Z_u}{2}$ ($a_j:=1-m_{u,j}^2,\Sigma:=\sum_{j=1}^r a_j\le r,4p_u(1-p_u)\ge 1-e^{-\Sigma}$) and $\varepsilon:=\frac{1}{800r}S^{-1/3}\le\frac{1}{2r}$, $D_{g_u}^{\mathbb P}(1+\varepsilon)=\frac14(\prod_j(1+\varepsilon a_j)-1)\le\frac38\varepsilon\Sigma$. Both $\Sigma\le 1$ ($p_u(1-p_u)\ge\frac18\Sigma,\Sigma\le\Sigma^{3/4}$) and $\Sigma>1$ ($p_u(1-p_u)>\frac18,\Sigma\le r$) obey $D_{g_u}^{\mathbb P}(1+\varepsilon)\le\varepsilon_{\mathrm{eff}}(p_u(1-p_u))^{3/4}$ with $\varepsilon_{\mathrm{eff}}:=2\varepsilon r=\frac{1}{400}S^{-1/3}$ ($\frac38\cdot 8^{3/4}<2$), so `(6)` + `(7)` on $T$ prove `(4)`. *(Scope: $\gamma^{\mathrm{unif}}\ge\gamma_0$ alone fails on $y=(1-g)/2$, where $\gamma^{\mathrm{unif}}=1$ yet $\gamma(\pm 1)=0$; the size cap $\le k^2 H$ bounds predicates on $k-1$ bits by $2^{O(k^2 H\log(k^2 H+k))}=2^{o(D)}$ so Hoeffding–Serfling preserves $\gamma_{u,j}(z)\ge\gamma_0/2$ simultaneously w.p. $1-e^{-\Omega(N^{3/5})}$ as in [70F, Thm 1.3][70F].)* Thus $r\ge\frac{4}{\gamma_0}(4S+34k)$ gives $3/4$ via [70F, Thm 1.3][70F] on $G=\mathbb Z_2^S$ ($\log_2|G|=S\le\sqrt{C_1 s}\ll\sqrt N$), while $r<\frac{4}{\gamma_0}(4S+34k)$ and $S r^2\le C_1 s$ force $r=O(k+s^{1/3})$ and $r S^{1/3}=O(k^{1/3}s^{1/3}+s^{4/9})$, proving `(5)`. $\square$

---

## Loop 2 · Unequal-block Venn JK $B_2$ & CRT–Paley universal evasion (`Target B`)

Retain [72F, Loop 2][72F] / [73F, Loop 2][73F]'s fan-out-1 $B_2$ selector $P_{c(X)}$ (`65F (17)`, $Q\le\max(1,\frac{12L_f}{w_{\mathrm{par}}S})$ 2-hole pieces $F_v(X,P;y_1,y_2)$). For **any** unequal partition $\Pi=(A_1,\dots,A_t)$ of $[N]$ ($b_q:=|A_q|\ge 1,\sum_{q=1}^t b_q=N$) and slice weights $0\le w_q\le b_q$, put $\mathcal S_{\vec w}(\Pi):=\prod_{q=1}^t\binom{A_q}{w_q}$ and define
$$
 \mathcal I_{\Pi,\vec w}(G):=\sum_{q:\,1\le w_q<b_q}\sqrt{w_q(b_q-w_q)}\,\Pr_{\substack{P\sim\mathrm{Unif}(\mathcal S_{\vec w}(\Pi))\\ i\in P\cap A_q,\,j\in A_q\setminus P}}\!\big[G(P)\ne G(P\oplus e_i\oplus e_j)\big]. \tag{11}
$$

### Theorem 2.1 (Unequal-Block Johnson–Khrapchenko & Multi-Block Venn-Refinement $B_2$ Bound)
1. *(Partition-free, size-free unequal-block JK):* *For **every** $(\Pi,\vec w)$ and every De Morgan formula $G:\mathcal S_{\vec w}(\Pi)\to\{0,1\}$ of payload-leaf size $L_P$ and density $\alpha:=|G^{-1}(1)\cap\mathcal S_{\vec w}(\Pi)|/|\mathcal S_{\vec w}(\Pi)|$,*
$$
 \mathcal I_{\Pi,\vec w}(G)\le 2\sqrt{\alpha(1-\alpha)\,L_P}\le\sqrt{L_P}, \tag{12}
$$
   *attained with exact equality $\mathcal I_{\Pi,\vec w}(P_r)=2\sqrt{\alpha(1-\alpha)}$ on every dictator $P_r$ across all $(b_q,w_q)$.*
2. *(Venn-refinement super-Nečiporuk bound crushing overlapping half-slice parities):* *For **any** subsets $B_1,\dots,B_r\subseteq[N]$ whose Venn refinement $\Pi=(A_1,\dots,A_t)$ ($t\le 2^r$) has $t_1:=\#\{q:b_q=1\}\le(1-c_1)N$ singletons ($c_1\in(0,1]$; automatic at $c_1=1/2$ for **every** $r\le\log_2(N/2)=k-1$ subsets regardless of unequal atom sizes!), set $w_q:=\lfloor b_q/2\rfloor$. Collapsing all $\Pi$-symmetric payload subtrees—including **all** [73F, Thm 2.2][73F] transverse half-slice parities $H_m^{(B_u)}(P)$ and functions of $(|P_{B_1}|,\dots,|P_{B_r}|)$ simultaneously, with unlimited `XOR`/`NOT` count & multiplicity—to constants on $\mathcal S_{\vec w}(\Pi)$, w.p. $1-o(1)$ over uniform balanced $g$, whenever $\kappa_{\mathrm{ns}(\Pi)}(2K_{\oplus,\mathrm{ns}(\Pi),\max}+1)\le c_1^2 N/k^{92}$,*
$$
 L_f=\Omega\!\left(\frac{c_1^{1/2}\,N^{9/4}}{\big(\kappa_{\mathrm{ns}(\Pi)}(K_{\oplus,\mathrm{ns}(\Pi),\max}+1)\big)^{1/4}\log^{23}N}\right). \tag{13}
$$

*Proof.* **(1)** Push negations to leaves and KW-partition $A\times B=\bigsqcup_{\ell=1}^{L_P}(A_\ell\times B_\ell)$. An intra-block swap $(x,y)\in A_\ell\times B_\ell$ separates at leaf $\ell$'s coordinate $r(\ell)\in A_q$ ($1\le w_q<b_q$); WLOG positive $P_{r(\ell)}$ forces $i=r(\ell)$ and $z:=x\setminus\{r(\ell)\}=y\setminus\{j\}$. With $a_\ell(z):=\mathbf 1[z\cup\{r(\ell)\}\in A_\ell]\in\{0,1\}$ ($\sum_z a_\ell=|A_\ell|$) and $b_\ell(z):=\#\{j\in A_q\setminus(z\cup\{r(\ell)\}):z\cup\{j\}\in B_\ell\}\in[0,b_q-w_q]$ ($\sum_z b_\ell=w_q|B_\ell|$), $|E_\ell|=\sum_z a_\ell b_\ell\le\min((b_q-w_q)|A_\ell|,w_q|B_\ell|)\le\sqrt{w_q(b_q-w_q)|A_\ell|\,|B_\ell|}$. Multiplying $\frac{2|E_\ell|}{|\mathcal S_{\vec w}(\Pi)|w_q(b_q-w_q)}$ by $\sqrt{w_q(b_q-w_q)}$ cancels $\sqrt{w_q(b_q-w_q)}$ in every block, and Cauchy–Schwarz over $\ell\in[L_P]$ proves `(12)`. **(2)** For $b_q\ge 2,w_q=\lfloor b_q/2\rfloor$, $\sqrt{w_q(b_q-w_q)}\ge\frac{\sqrt 2}{3}b_q$ and $i\sim\mathrm{Unif}(P\cap A_q)$ is uniform on $A_q$. Weighting [71F, Thm 4.2(2)][71F]'s uniform 8-skeleton bound over $q:b_q\ge 2$ ($\sum_{b_q\ge 2}b_q=N-t_1\ge c_1 N$) gives $\frac{\sqrt 2}{6}c_1 N(1-o(1))\le\sum_{v=1}^Q\sum_{y\in\{0,1\}^2}\mathbb E_X[\mathcal I_{\Pi,\vec w}(F_v(X,\cdot;y))]$. Since $|P\cap B_u|=\sum_{A_q\subseteq B_u}w_q$ is constant on $\mathcal S_{\vec w}(\Pi)$, freezing $\Pi$-symmetric subtrees and Steiner-cutting at remaining $\{\oplus,\leftrightarrow\}$ gates via `(12)` proves `(13)`. $\square$

### Theorem 2.2 (Random-Partition Collapse Identity & CRT–Paley Monotone Universal Evasion)
1. *(Random-partition & matching-refinement identities):* *For even $N$, $t\mid N$ with $b=N/t$ even ($\mathcal P_{t,b}$ uniform $t$-partitions, $\mathcal M_N=\mathcal P_{N/2,2}$ perfect matchings), fixed even-block $\Pi$, and $G:\{0,1\}^N\to\{0,1\}$,*
$$
 \mathbb E_{\Pi'\sim\mathrm{Unif}(\mathcal P_{t,b})}\!\Big[\mathcal I_{\mathrm{blk}}^{(\Pi')}(G)\Big]\equiv\mathcal I_{\mathrm{slice},N/2}(G),\qquad
 \mathbb E_{M\sim\mathrm{Unif}(\{M\in\mathcal M_N:\,M\preceq\Pi\})}\!\Big[\mathcal I_{\mathrm{blk}}^{(M)}(G)\Big]\equiv\mathcal I_{\Pi,\vec b/2}(G), \tag{14}
$$
   *so blind random $t$-block averaging leaves [73F, Thm 2.2][73F]'s $H_{N/2}^{(B)}(P)=|P_B|\bmod 2$ at $\frac{N^2}{4(N-1)}>\frac N4$.*
2. *(CRT–Paley 3-prime monotone universal evasion):* *For even $N\ge 8$, pick primes $p_1\in(N^{1/3},2N^{1/3}),p_2\in(2N^{1/3},4N^{1/3}),p_3\in(4N^{1/3},8N^{1/3})$ (Bertrand; $p_1 p_2 p_3>8N$), $h_p(x):=\mathbf 1[x\in\mathrm{QR}_p^\times]$, and define the **three pure monotone functions** ($K_\oplus=K_\neg=0$, $I_P(G_{\mathrm{mon},\ell})=\Theta(\sqrt N)$):*
$$
 G_{\mathrm{mon},\ell}(P):=\mathbf 1\big[|P|\ge\tfrac N2+1\big]\vee\Big(\mathbf 1\big[|P|\ge\tfrac N2\big]\wedge h_{p_\ell}\!\Big(\sum_{j=0}^{N-1}j\,P_j\bmod p_\ell\Big)\Big)\qquad(\ell\in\{1,2,3\}). \tag{15}
$$
   *Simultaneously across **every** even-block partition $\Pi$ of $[N]$ (including all $(N-1)!!$ matchings),*
$$
 \max_{\ell\in\{1,2,3\}}\mathcal I_{\Pi,\vec b/2}\big(G_{\mathrm{mon},\ell}\big)\ge\frac13\sum_{\ell=1}^3\mathcal I_{\Pi,\vec b/2}\big(G_{\mathrm{mon},\ell}\big)\ge\frac{N}{36}\Big(1-O\big(N^{1/3}e^{-N^{1/3}/200}\big)\Big)=\Omega(N), \tag{16}
$$
   *forcing $\max_\ell L_P(G_{\mathrm{mon},\ell})=\Omega(N^2)$ via `(12)` and ruling out any universal balanced-slice swap cap $o(N)$ on $O(\sqrt N)$-influence monotone functions.*

*Proof.* **(1)** $S_N$-invariance makes $P\sim\mathrm{Unif}(\mathcal S_{N/2})$ and $S_P\times S_{\bar P}$-transitivity equates all $(i,j)\in P\times\bar P$; applying this blockwise inside $\Pi$ gives the second identity. **(2)** Anti-chain incomparability on $\mathcal S_{N/2}$ makes $G_{\mathrm{mon},\ell}$ monotone ($I_P=\Theta(\sqrt N)$). For odd prime $p$ and $\delta\in\mathbb F_p^\times$, $x=\delta y$ gives Jacobsthal's $\sum_{x\in\mathbb F_p}\chi_p(x)\chi_p(x+\delta)=-1$, so $2h_p-1=\chi_p-\mathbf 1_{\{0\}}$ obeys $\sum_x(2h_p(x)-1)(2h_p(x+\delta)-1)=-1-\chi_p(\delta)(1+\chi_p(-1))\le 1$ and $|T_\delta|:=\#\{x:h_p(x+\delta)\ne h_p(x)\}\ge\frac{p-1}{2}\ge\frac p3$. Fix any $M=\{\{u_r,v_r\}\}_{r=1}^{N/2}\in\mathcal M_N$ ($0\le u_r<v_r<N<p_1 p_2 p_3$) and $m_\ell:=\#\{q\in[N/2]:(v_q-u_q)\bmod p_\ell\ne 0\}$. CRT gives $\sum_{\ell=1}^3 m_\ell\ge N/2$; keeping **all** primes in $\mathcal L_M:=\{\ell\in\{1,2,3\}:m_\ell\ge N/8\}$ drops $\le 2$ primes ($<N/4$ incidences), leaving $\sum_{\ell\in\mathcal L_M}m_\ell\ge N/4$. For $N\ge 24$ (smaller $N$ fit $O(\cdot)$), every $\ell\in\mathcal L_M$ has $m_\ell-1\ge N/12$ and $p_\ell<8N^{1/3}$, so on $\mathcal S_{\vec 1}(M)$, $S_{-q}=a_0+\sum_{r\ne q}\delta_r\xi_r\in\mathbb F_{p_\ell}$ satisfies $|\widehat{\mu_{-q}}(k)|\le|\cos(\pi/p_\ell)|^{m_\ell-1}\le e^{-\pi^2(m_\ell-1)/(2p_\ell^2)}\le e^{-\pi^2 N^{1/3}/1536}\le e^{-N^{1/3}/192}$ ($\forall k\in\mathbb F_{p_\ell}^\times$), whence $\mu_{-q}(T_{\delta_q})\ge\frac13-O(N^{1/3}e^{-N^{1/3}/200})$. Summing over $\ell\in\mathcal L_M$ on $M$ yields $\sum_{\ell=1}^3\mathcal I_{\mathrm{blk}}^{(M)}(G_{\mathrm{mon},\ell})\ge\frac{N}{12}(1-O(N^{1/3}e^{-N^{1/3}/200}))$; dividing by $3$ and averaging $M\preceq\Pi$ via `(14)` proves `(16)`. $\square$

---

## Loop 3 · `TRY 73W.shearer → 74F.mixedcomp`: **`STOP`** + Same-Row $\mathbb Z_2$ Collapse (`Target C`)

**Verdict: UNCONDITIONAL `STOP` (`STOP 73W.shearer → 74F.mixedcomp`).** Porting [73W, Lem 2.1 & Thm 2.2][73W] (`OAI127_GotsmanLinialHyp` context) to [73F, Thm 1.2(4)][73F]'s same-variable $F_{\mathrm{pm}}=\mathrm{PAR}_n\oplus\mathrm{MAJ}_3^{\circ t}$ ($n=3^t$) fails for four structural reasons (`Thm 3.1`); natively, $L^2(\mathbb P_{z,1})$ & $L^2(U^m)$ $\mathbb Z_2$-contraction via `Thm 1.1` breaks `73F Thm 1.2(4)` past $9/13$ without disjoint rows (`Thm 3.2`).

### Theorem 3.1 (`STOP 73W.shearer → 74F.mixedcomp`: Four Structural Obstructions)
1. *(Spectral degree inversion):* *Under $U^n$ ($n=3^t$), $F_{\mathrm{pm}}(Z)=(\prod_{i=1}^n Z_i)\mathrm{MAJ}_3^{\circ t}(Z)$ inverts $S\mapsto[n]\setminus S$, giving $W_k^U(F_{\mathrm{pm}})=W_{n-k}^U(\mathrm{MAJ}_3^{\circ t})$ and $W_{\le d}^U(F_{\mathrm{pm}})\le\frac43\exp(-\frac{n-d-1}{7(3/2)^t})$ by [73F, Thm 1.1(1)][73F] ($W_{>4}^U=\frac{219}{256}>\frac34$ at $n=9$).*
2. *(Low-degree entropy-vs-degree blindness):* *[73W, (6)][73W] bounds truncated Fourier **entropy** $H_{\mu,\le D}(F)$. For all $D\le n/2$, `Part 1` and $\sum_{j=0}^D\binom{n}{j}\le 2^n$ force $H_{U,\le D}(F_{\mathrm{pm}})\le W_{\le D}^U\log_2(2^n/W_{\le D}^U)=2^t e^{-\Omega(2^t)}\to 0$ even as $W_{>D}^U=1-W_{\le D}^U\to 1$ (on $\mathrm{PAR}_n$, $H(\mathrm{PAR}_n)=0$ at all $D$ while $W_{>D}^U=1$ for $D<n$; on $n=3$ $F_{\mathrm{pm}}$ at $D=1$, Shearer is tight $H_{\le 1}^U=\frac12=\frac12$ while $W_{>1}^U=\frac34$).*
3. *(Global-parity bag clique kills 2-hop coloring):* *$V_0=[n]$ intersects every local gate bag ($\Delta_{\mathrm{bag}}=N_{\mathrm{bags}}\ne O(1)$), peeling $V_0$ consumes all $n$ bits, and $F|_{\bar U}$ retains $\pm\chi_U$ (on $U=\{0,3,6\}$ at $n=9$, $\sum_{|A|\ge 2}P_U(A)=\frac78$).*
4. *(All-tilt marginal coupling):* *Under biased $\mathbb P\ne U^n$ ($m_i\ne 0$), $Z_i=m_i+\sigma_i\widetilde Z_i$ couples $\prod Z_i$ across subsets, breaking degree reversal $W_k^{\mathbb P}(F_{\mathrm{pm}})=W_{n-k}^{\mathbb P}(\mathrm{MAJ}_3^{\circ t})$ in general—and at all four levels $k\in\{0,1,2,3\}$ on $p=(\frac23,\frac14,\frac58)$ ($W_0^{\mathbb P}=\frac{841}{2304}\ne\frac{5}{32}=W_3^{\mathbb P}(\mathrm{MAJ}_3)$), even where single-level coincidences occur (e.g. $p=(\frac23,\frac23,\frac{49}{50})$ gives $W_0^{\mathbb P}(F_{\mathrm{pm}})=\frac{784}{50625}=W_3^{\mathbb P}(\mathrm{MAJ}_3)$ while $W_1^{\mathbb P}=\frac{38077}{50625}\ne\frac{9412}{50625}=W_2^{\mathbb P}(\mathrm{MAJ}_3)$).* $\square$

### Theorem 3.2 (Native $L^2(\mathbb P_{z,1})$ Same-Row $\mathbb Z_2$-Contraction Breaking `73F Thm 1.2(4)` Past $9/13$)
*Suppose after heavy-row fixing, $f_j(X)=L_{j,Z(X)}(X)$ ($j\in[M],M\le 4s+1$) where $Z(X)=\prod_{i=1}^n(1-2y_i(X_i))\in\{\pm 1\}$ acts on $n$ distinct single-row predicates $y_i:[D]\to\{0,1\}$ of $B_2$-size $\le k^2 H$ with $\gamma_i^{\mathrm{unif}}=4p_i^U(1-p_i^U)\ge\gamma_0>0$, and on the **same** $n$ rows (plus disjoint light rows), $L_{j,\sigma}\in[0,1]$ ($\sum_j L_{j,\sigma}\le B_0=O(1)$) satisfies $\sup_{\mathbb P}\|L_{j,\sigma}-\Pi_{\le d_T}^{\mathbb P}L_{j,\sigma}\|_{L^2(\mathbb P)}\le N^{-110p_*}$ across **all** product laws $\mathbb P$ (including $t_{\mathrm{tilt}}\in\{0,1\}$).*
1. *(Same-row $L^2$ $\mathbb Z_2$-decoupling):* *Whenever $\gamma_0 n\ge 4(d_T+17k)$, w.p. $1-\exp(-\Omega(N^{3/5}))$ over balanced $g$, every $(j,z)$ obeys*
$$
 \Big|\mathbb E_{\mathbb P_{z,1}}[f_j]-\frac12\sum_{\sigma=\pm 1}\mathbb E_{\mathbb P_{z,1}}[L_{j,\sigma}]\Big|\le N^{-15}\qquad\text{and}\qquad
 \Big|\mathbb E_{U^m}[f_j]-\frac12\sum_{\sigma=\pm 1}\mathbb E_{U^m}[L_{j,\sigma}]\Big|\le N^{-15}. \tag{17}
$$
2. *(Breaking $9/13$ on same-variable $\mathrm{PAR}_n\oplus T$ & $\mathrm{PAR}_{3^t}\oplus\mathrm{MAJ}_3^{\circ t}$):* *For same-variable $\mathrm{PAR}_n(y(X))\oplus T(y(X))$ of De Morgan size $L\le C_1 s$ with separate $\mathrm{PAR}_n$ branch (size $\ge n^2$ by Khrapchenko, so $n\le\sqrt{C_1 s}$), w.p. $1-o(1)$ over uniform balanced $g$ simultaneously for all $m\ge 1$:*
   - *Across **every** arbitrary-depth read-once De Morgan formula $T$ on the same $n$ variables:*
$$
 \log T_{\mathrm{prot}}\ge m+v_{\mathrm{pRO}}\,k-O(\sqrt k),\qquad
 v_{\mathrm{pRO}}:=\frac{3}{4+1/6}=\frac{18}{25}=0.72>\frac{9}{13}>\frac{2}{3}. \tag{18}
$$
   - *On [73F, Thm 1.2(4)][73F]'s same-variable family $\mathrm{PAR}_{3^t}(y(X))\oplus\mathrm{MAJ}_3^{\circ t}(y(X))$ ($n=3^t$, $L=\Theta(9^t)\le C_1 s$; explicitly $L\le 2(4\cdot 9^t+5^t)$ via power-of-$2$ padding, as odd $n>1$ cannot attain $n^2$ leaves since $4^{n-1}/n^2\notin\mathbb Z$, while the parity branch obeys $\ge 9^t$):*
$$
 \log T_{\mathrm{prot}}\ge m+v_{\mathrm{pM}}\,k-O(\sqrt k),\qquad
 v_{\mathrm{pM}}:=\frac{6}{8+\log_3(3/2)}=0.71692\dots>v_{\mathrm{MAJ}_3}>\frac{9}{13}\quad\Big(\frac{716}{1000}<v_{\mathrm{pM}}<\frac{717}{1000}\Big). \tag{19}
$$

*Proof.* **(1)** On [70F, Thm 1.3][70F]'s table event, $\min(\Gamma(z),\Gamma^U)\ge\frac{\gamma_0}{2}n\ge 2(d_T+17k)$. For $\mathbb Q\in\{\mathbb P_{z,1},U^m\}$ and $A_{j,\sigma}:=\Pi_{\le d_T}^{\mathbb Q}L_{j,\sigma}$, $L^2(\mathbb Q)$ Cauchy–Schwarz, $\mathbb Q$-orthogonality $\mathbb E_{\mathbb Q}[(A_{j,+1}-A_{j,-1})Z]=\mathbb E_{\mathbb Q}[(A_{j,+1}-A_{j,-1})\Pi_{\le d_T}^{\mathbb Q}Z]$, and [70F, Lem 1.1][70F] bound $\frac12|\mathbb E_{\mathbb Q}[(L_{j,+1}-L_{j,-1})Z]|\le N^{-110p_*}+2^{d_T-(d_T+17k)}\le N^{-15}$, proving `(17)`. **(2)** If $\gamma_0 n<4(d_T+17k)$, $d_T=k^{O(1)}n^\beta$ ($\beta<1$) forces $n=k^{O(1)}$ (exact degree $\le n=k^{O(1)}$, giving $3/4$). Else summing `(17)` over $M\le 4s+1$ cells hands $(L_{j,\sigma})_{j=1}^M$ to [71F, Lem 1.1][71F] at degree $d_T$ and restores $\sum_j\mathbb E_{U^m}[f_j]+o(1)$; `Thm 1.1(1)` ($d_T=\widetilde O(s^{1/6})$) gives `(18)` and [73F, Thm 1.1(1)][73F] ($d_T=\widetilde O(s^{\log_9(3/2)})$) gives `(19)` ($2^{179}>3^{111},2^{717}<3^{453},9>5$). $\square$

---

## Replay and verification boundary (CPU Core 6)

```sh
d=rhofloor/sketches/blueprints/seam_74f_all_readonce_comp_and_randblock_b2 && p="$d/probe_seam74f.py"
taskset -c 6 python3 -B "$p" && taskset -c 6 python3 -O -W error -B "$p"
taskset -c 6 ./tools/mutate "$p" --data-checks --check-opt
taskset -c 6 ./tools/mutate "$p" --seed 74 --limit 8 --check-opt
```

* **Hygiene & `-O` parity:** [probe_seam74f.py](probe_seam74f.py) (`19,670` B, `0.085 s`, SHA-256 `0f9892381a7b637ccd93e5672bb850a93f81430059c99f0f555d3f82a745166e`) uses `int` and `fractions.Fraction` only (`0` `assert`s, `0` floats). Normal and `-O -W error -B` runs exit `0` with empty stderr and byte-identical `540`-B stdout, SHA-256 `3728226a11ae223e248b5d7b4a76a663b0326f2378261be6be68a2732fca4855`.
* **Witnesses (`5` obligations, `25` coords):** **(1)** `ro_exp_tail`: 16-pt $(X+\Delta)^{3/2}$ (`min=0`), $8Q^2(1-H)=xy\,R$ with $9\times 9$ $(8,8)$ Bernstein `min=125/1568` + SOS `729 R(t,t)>=350` & `80/243`, `77/2000<10/243` (`1289/486000`), 128-state $T_7$ excess `57055343925120300246809/117964800000000000000000000 < Psi`, 64-state $T_3\circ\mathrm{PAR}_2$, $v_{\mathrm{RO}}=9/13$, $v_{\mathrm{RP}}=27/40$; **(2)** `unequal_jk_venn_b2`: $N=8$ `(5,2,1)` sharp `(4/5,1,0)`, `G8` KW `((2,3),(3,3),(5,1),(1,4),(0,0))` (`I=7/5`, slack `71/25`), Venn `(76/35,8/3,8/3)->0`; **(3)** `randpart_crt_paley`: random collapse (`16/7`,`9/5`), `9`-refinement `4/3`, Jacobsthal `{3,7,11}`, monotone CRT–Paley `(3,7)` ($I_{\mathrm{cube}}=35/16$, `min max=3/2`, `37/18`); **(4)** `stop_shearer_mixed`: $W_{>4}^U=219/256$, $D=1$ `1/2==1/2` vs. $W_{>1}^U=3/4$, `U={0,3,6}` `7/8`, biased `841/2304` + coincidence `784/50625` (`W_1-W_2=28665/50625`); **(5)** `samevar_z2_collapse`: $T_5\cdot\mathrm{PAR}_5$ `E_P=-7/180` (`low=7/576`), `3/800<=2527/57600`, `E_U=-1/32`, $v_{\mathrm{pRO}}=18/25$, $v_{\mathrm{pM}}\in(0.716,0.717)$.
* **Mutations & scope:** `--data-checks --check-opt`: **25/25 `TARGETED`**; `--seed 74 --limit 8 --check-opt` (`16`, `32`): **100% `KILLED_EXC`** (`8/8`, `16/16`, `32/32` / `2,047` candidates). Unrestricted repeated-variable non-group De Morgan composition remains $2/3$; unrestricted fan-out-1 $B_2$ with $\omega(\log N)$ non-symmetric blocks and $\kappa_{\mathrm{ns}(\Pi)}(K_{\oplus,\mathrm{ns}(\Pi),\max}+1)=\Omega(N/\log^{88}N)$ across all $\Pi$ remains open.

## Audit Revision Note (`v2`)

Summit audit (`Astra-6.3 (xhigh)`) returned **`SOUND WITH MINOR FIXES` (`P0=0 / P1=0 / P2=5 / P3=1`)**, certifying the $S^{1/3}$ induction, both tails, unequal JK, Venn freezing, and `(17)`. All six items are resolved: **(1) P2** balanced tables ($\bar g=0$), affine/disjoint-row closure (`Thm 1.1(1)`), and light-row cap $\le k^2 H$ (`Thm 1.1(2)`, noting $y=(1-g)/2$); **(2) P2** `N/36` in `(16)` by retaining all primes with $m_\ell\ge N/8$ ($\sum_{\mathcal L_M}m_\ell\ge N/4$, $m_\ell-1\ge N/12$ for $N\ge 24$), summing on $M$, dividing by $3$, then averaging $M\preceq\Pi$ via `(14)`; **(3) P2** restricting $H_{U,\le D}(F_{\mathrm{pm}})\to 0$ (`Thm 3.1(2)`) to $D\le n/2$ ($M_D\le 2^n$); **(4) P2** scoping `Thm 3.1(4)` in general and at all 4 levels on $(\frac23,\frac14,\frac58)$ plus replaying coincidence $(\frac23,\frac23,\frac{49}{50})$ ($W_0(F)=\frac{784}{50625}=W_3(\mathrm{MAJ}_3),W_1\ne W_2$); **(5) P2** replacing $2(9^t+5^t)$ on odd $n=3^t$ (`Thm 3.2(2)`) by $L=\Theta(9^t)\le 2(4\cdot 9^t+5^t)$ ($4^{n-1}/n^2\notin\mathbb Z$); **(6) P3** separating $p_*,p_f,p_F,c_*,\gamma_0,T_{\mathrm{prot}}$.
