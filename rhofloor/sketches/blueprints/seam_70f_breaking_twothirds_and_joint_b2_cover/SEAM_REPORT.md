# Seam 70F · Non-abelian group-product syndromes, adaptive multi-flip $B_2$ covers, and the alphabet-blindness of dominance rectangles

Stage 1, base `1306869`, CPU 6. [Standalone exact checks](probe_seam70f.py). Binary logarithms, $N=2^k$. Paper arguments for review; unconditional theorems, conditional consequences, and remaining open seams are separated explicitly throughout.

* **Universal composition (Target A, Loops 1–2).** We break [69F, Loop 3](../seam_69f_below_delta_third_and_capfree_b2_budget/SEAM_REPORT.md)'s product-of-ANDs enemy $F(X)=\prod_{i=1}^n(1-2x_{i,1}x_{i,2})$ unconditionally via a five-line **Quantum-Channel Efron–Stein Contraction Lemma** extending 69F's linear-syndrome theorem to **arbitrary finite group-product syndromes** $Z(X)=h_1(X_1)\cdots h_m(X_m)\in G$ (abelian or non-abelian, non-pure, nonlinear row maps $h_i$ of $B_2$-circuit size $\le k^2H$) and, by **Independent-Set Projection Monotonicity**, to interacting multi-row gadget products $Z(X)=\prod_{e\in E}h_e(X_e)$. Whenever $\min_{\rho\neq 1}\Gamma_\rho^{\mathrm{unif}}\ge 4d+2\log_2|G|+32k$, Peter–Weyl Plancherel recovers [68F](../seam_68f_cat0_tensor_comp_and_uncapped_b2/SEAM_REPORT.md)'s bound $\log T\ge m+\frac{3-\delta}{4}k-O(\sqrt k)$ ($9/13$ at $\delta=3/13$, $3/4$ at polynomial residual degree), killing product-of-ANDs, $\mathrm{MOD}_q$, $\mathrm{SYM}_2=(-1)^{\binom{|x|}{2}}$ ($G=\mathbb Z_4$), and non-abelian $D_4/S_5$ syndromes. A sharp $L^2$ **bi-modal dichotomy** isolates the two remaining formula enemies: read-once $\mathrm{Tribes}_n$ ($L^\infty$-vs-$L^2$ corner barrier) and odd-symmetric $\mathrm{MAJ}_n$/$\mathrm{MAJ}_3^{\circ t}$ (continuous $\mathbb Z_{2n+1}$ buffer band). The unrestricted coefficient remains $2/3$.
* **Cross-payload compatible $B_2$ covers (Target B, Loops 3–4).** We break 69F's single-flip cover wall $\mathcal C_i(Q,\eta)=(1+o(1))2^{-b}$ unconditionally by a self-contained **Adaptive 2-Coloring Decoupling + Weighted Jensen Sub-Gaussian Bound** valid for arbitrary adaptive $b$-bundle samplers. For any linear code $I=\ker H\subseteq\{0,1\}^k$ of codimension $s_0$ and dual distance $d^\perp(I)\ge b+1$ with $s_0+2b\le 0.4h$ (explicitly $s_0=2b$ disjoint parity blocks, $\mu(D_I)=2^{-2b}\ll 2^{-b}$), simultaneously w.h.p. over balanced $g$ for all $Q\le 2^{1.15h}$ ($1\le b\le h/10$), the joint cover cost satisfies $\mathcal C_I^{\mathrm{joint}}(Q,\eta)=1-\eta-o(1)$—**beating 69F (14)–(15) by $2^{+b}=2^{\Omega(\sqrt k)}$**. Across a shared $M$-valued summary $b:I\to[M]$ ($1\le M\le 2^b$), Cauchy–Schwarz gives the **exact staircase** $\bar{\mathcal C}_I^{(M)}(Q,\eta)\ge(1-\eta)^2/M-o(1)$, matched by $r$-row slabs at $M=2^r$. Consequently, any $B_2$ selector formula admitting coset-compatible ($M$-summary) wire envelopes of cost $\le(1-\eta)^2/(2M)$ (including 69F's $2^{-b}$ scale whenever $M\le 2^{b-2}$) forces $Q>2^{1.15h}$ and super-Nečiporuk size $L_f=\Omega(\frac{N^2}{\log^2 N}2^{0.15\sqrt{\log N}-O((\log N)^{1/4})})$. Sharpness checks confirm $d^\perp\le b$, $Q=B_0^2$, and mere nonemptiness $R_v\neq\emptyset$ fail to break 69F (8)–(14).
* **STOP: `69N.domrect → 70F.jointcover` (Target C, Loop 5).** [69N, Theorem 2.2](../seam_69n_nonlinear_deficit_sp_and_nonpart_rcp/SEAM_REPORT.md) is **alphabet-blind** ($N_{\mathrm{eq}}=\infty$), whereas the exact multi-flip $B_2$ threshold scales as $\Theta(\max(1/M,2^{-b}))$. 69F's single-flip slab cover $T_v^{\mathrm{slab}}=\{\operatorname{slab}(X_1)=v\wedge g^{[b]}(X)=i_{[b]}\}$ ($w=0,q_{\mathrm{eq}}=1,M=2^b$) covers $\Delta_c$ at cost $2^{-b}$ and yields a legal 69N rectangle $R^*=X^*_{v,u}\times I^*_u$ ($\mu(R^*)=\frac1Q 2^{-2b}\ge\varepsilon^2$) whose $Y$-fiber collapses dual distance $d^\perp$ to $1$. Separately, monochromatic Address$\times$Payload rectangles for $P_{c(X)}$ obey $\mu(R^*)\le\frac{1}{2N}$, forcing $S\ge\sqrt{2N}\gg Q=2^{\Theta(\sqrt k)}$ and confirming non-monochromaticity of piece failure covers.

---

## Loop 1 · Quantum-channel Efron–Stein contraction and non-abelian group-product syndromes

Let $G$ be a finite group with irreducible unitary representations $\widehat G$ ($\rho:G\to U(d_\rho)$, trivial irrep $1$, $\sum_{\rho\in\widehat G}d_\rho^2=|G|$). On $(\mathcal X,\mathbb P)=\prod_{i=1}^m(\mathcal X_i,\mu_i)$, any $F:\mathcal X\to\mathbb C^{d\times d}$ has a $\mathbb P$-orthogonal Efron–Stein decomposition $F=\sum_{S\subseteq[m]}F_S$ under $\langle A,B\rangle=\mathbb E_{\mathbb P}[\operatorname{tr}(A^*B)]$. Set $\Pi_{\le d}^{\mathbb P}F:=\sum_{|S|\le d}F_S$ and $\|F\|_{L^2(\mathbb P;F)}^2:=\mathbb E_{\mathbb P}[\|F\|_F^2]$.

**Lemma 1.1 (Unconditional Quantum-Channel Efron–Stein Contraction).** *For row maps $h_i:\mathcal X_i\to G$, ordered product $Z(X):=h_1(X_1)\cdots h_m(X_m)\in G$, and $\rho\in\widehat G$, set $M_i:=\mathbb E_{\mu_i}[\rho(h_i)]$, $\gamma_{\rho,i}:=1-\|M_i\|_{\mathrm{op}}^2\in[0,1]$, and $\Gamma_\rho:=\sum_{i=1}^m\gamma_{\rho,i}$. For every $d\ge0$,*
$$
 \big\|\Pi_{\le d}^{\mathbb P}\rho(Z)\big\|_{L^2(\mathbb P;F)}^2
 \;\le\; d_\rho\cdot 4^d\prod_{i=1}^m\Big(1-\frac{3}{4}\gamma_{\rho,i}\Big)
 \;\le\; d_\rho\cdot 2^{2d-\Gamma_\rho}.                                      \tag{1}
$$
*When $G$ is abelian ($d_\rho=1$), $\gamma_{\chi,i}=\mathrm{Var}_{\mu_i}(\chi\circ h_i)$ and $\|\Pi_{\le d}^{\mathbb P}\chi(Z)\|_{L^2(\mathbb P)}^2=\Pr[\sum_{i=1}^m\mathrm{Bern}(\gamma_{\chi,i})\le d]$ exactly.*

*Proof.* Write $\rho(h_i)=M_i+\Delta_i$ ($\mathbb E[\Delta_i]=0$) and expand $\rho(Z)=\sum_{S\subseteq[m]}\Phi_S$ ($\Delta_i$ on $S$, $M_i$ outside $S$). Row independence gives $\mathbb E[\operatorname{tr}(\Phi_S^*\Phi_{S'})]=0$ for $S\neq S'$. On PSD $A\succeq0$, define completely positive maps $\mathcal M_i(A):=M_i^*AM_i$ and $\mathcal E_i(A):=\mathbb E_{\mu_i}[\Delta_i^*A\Delta_i]$. Unitarity of $\rho(h_i)$ and $\mathbb E[\Delta_i]=0$ yield $\mathcal M_i(A)+\mathcal E_i(A)=\mathbb E[\rho(h_i)^*A\rho(h_i)]$, hence $\operatorname{tr}((\mathcal M_i+\mathcal E_i)(A))=\operatorname{tr}(A)$, while $\operatorname{tr}(\mathcal M_i(A))=\operatorname{tr}(A^{1/2}M_iM_i^*A^{1/2})\le(1-\gamma_{\rho,i})\operatorname{tr}(A)$. By induction in $i=1,\dots,m$,
$$
 \sum_{S\subseteq[m]}4^{-|S|}\mathbb E_{\mathbb P}\big[\|\Phi_S\|_F^2\big]
 \;=\;\operatorname{tr}\!\Big(\big(\mathcal M_m+\tfrac14\mathcal E_m\big)\circ\cdots\circ\big(\mathcal M_1+\tfrac14\mathcal E_1\big)(I_{d_\rho})\Big)
 \;\le\; d_\rho\prod_{i=1}^m\Big(1-\frac{3}{4}\gamma_{\rho,i}\Big),
$$
since every intermediate state stays PSD and step $i$ multiplies trace by $\le\frac14+\frac34(1-\gamma_{\rho,i})=1-\frac34\gamma_{\rho,i}$. Multiplying by $4^d$ and using $1-\frac34 x\le 1-(\ln 2)x\le 2^{-x}$ on $[0,1]$ proves (1). For $d_\rho=1$, $\|\Phi_S\|_2^2=\prod_{i\notin S}(1-\gamma_{\chi,i})\prod_{i\in S}\gamma_{\chi,i}$. $\square$

**Lemma 1.2 (Unconditional Independent-Set Projection Monotonicity).** *For any $I\subseteq[m]$, $\mathbb P=\mathbb P_I\otimes\mathbb P_{\bar I}$, and $F\in L^2(\mathbb P)$,*
$$
 \big\|\Pi_{\le d}^{[m]}F\big\|_{L^2(\mathbb P)}^2
 \;\le\;
 \mathbb E_{X_{\bar I}\sim\mathbb P_{\bar I}}\!\Big[\big\|\Pi_{\le d}^I F(\cdot,X_{\bar I})\big\|_{L^2(\mathbb P_I)}^2\Big]. \tag{2}
$$
*Proof.* Expanding $F=\sum_S F_S$, the $I$-support-$T$ component of $F(\cdot,x_{\bar I})$ is $\sum_{A\subseteq\bar I}F_{T\cup A}(\cdot,x_{\bar I})$; orthogonality over $A$ in $L^2(\mathbb P_{\bar I})$ gives $\sum_{|S\cap I|\le d}\|F_S\|_2^2\ge\sum_{|S|\le d}\|F_S\|_2^2$. $\square$

**Theorem 1.3 (Composition Bound Past 69F's Product-of-ANDs Enemy).** *Use 68F/69F Loop 2 parameters ($0\le\delta\le1/3$, $p=\lfloor\sqrt k\rfloor$, $v=(3-\delta)/4$, $\gamma=(1-\delta)/2\le1/2$, $s=2^{\lfloor vk\rfloor-C_0p}$, $H=2^{\lfloor\gamma k\rfloor}$, $d=k^CN^\delta$, balanced fibers $\mu_{\pm1}$ of size $N/4$). Suppose after every heavy-row fixing, $f_j(X)=L_{j,Z(X)}(X)$ for a common group-product syndrome $Z(X)=h_1(X_1)\cdots h_m(X_m)\in G$ such that:*
1. *For each $\sigma\in G$, disjoint cell indicators $L_{j,\sigma}$ meet 68F's light-section active-column/weight bounds and have uniform row-degree-$d$ approximants $A_{j,\sigma}$ within $N^{-100p}$.*
2. *Each $\rho\circ h_i$ ($\rho\in\widehat G\setminus\{1\}$) is computable from a single-row $B_2$-circuit of size $\le k^2H$ ($d_\rho\le N$, $\log_2|G|\le N^{1/2}$; or arbitrary $|G|$ when $\rho\circ h_i$ is a single-row Boolean sign of size $\le k^2H$, subsuming 69F Loop 3).*
3. *Writing $\gamma_{\rho,i}^{\mathrm{unif}}:=1-\|\mathbb E_U[\rho(h_i)]\|_{\mathrm{op}}^2$,*
$$
 \min_{\rho\in\widehat G\setminus\{1\}}\;\sum_{i:\;\gamma_{\rho,i}^{\mathrm{unif}}\ge 4N^{-1/5}}\frac12\,\gamma_{\rho,i}^{\mathrm{unif}}
 \;\ge\; 2d+\log_2|G|+16k.                                                    \tag{3}
$$
*Then w.p. $1-o(1)$ over uniform $g$, simultaneously for all $m\ge1$ and protocols with these tests, $\log T\ge m+\frac{3-\delta}{4}k-O_C(\sqrt k)$.*

*Proof.* Each $\mu_z$ is marginally a uniform $N/4$-subset of $\{0,1\}^k$. Matrix (scalar at $d_\rho=1$) Hoeffding–Serfling without replacement gives $\Pr[\|\mathbb E_{\mu_z}[\phi]-\mathbb E_U[\phi]\|_{\mathrm{op}}>N^{-1/5}]\le 2d_\rho\exp(-cN^{3/5})$. Since $B_2$-circuits of size $\le k^2H\le k^2N^{1/2}$ number $\le 2^{O(k^3N^{1/2})}$ and $k^3N^{1/2}+\log|G|\ll N^{3/5}$, a single $m$-independent table event fails w.p. $\le\exp(-\Omega(N^{3/5}))$. On it, active rows satisfy $\gamma_{\rho,i}(z_i)\ge\gamma_{\rho,i}^{\mathrm{unif}}-2N^{-1/5}\ge\frac12\gamma_{\rho,i}^{\mathrm{unif}}$, so $\Gamma_\rho(z)\ge 2d+\log_2|G|+16k$.

Fix cell $j$ and maximizing product law $\mathbb P_z=\prod_i\mu_{z_i}$. Replace $L_{j,\sigma}$ by $A_{j,\sigma}$ (cost $\le 2N^{-100p}$) and expand via Peter–Weyl:
$$
 A_{j,Z}(X)-\frac{1}{|G|}\sum_{\sigma\in G}A_{j,\sigma}(X)
 =\sum_{\rho\neq 1}d_\rho\operatorname{tr}\!\big(\widehat A_j(\rho;X)^*\rho(Z(X))\big),
 \qquad \widehat A_j(\rho;X):=\frac{1}{|G|}\sum_\sigma A_{j,\sigma}(X)\rho(\sigma).
$$
Since $\widehat A_j(\rho;X)$ has row degree $\le d$, projecting $\rho(Z)$ onto $\Pi_{\le d}^{\mathbb P_z}$ and applying Cauchy–Schwarz twice (splitting $d_\rho=\sqrt{d_\rho}\sqrt{d_\rho}$) gives
$$
 \Big|\mathbb E_{\mathbb P_z}[A_{j,Z}]-\frac{1}{|G|}\sum_\sigma\mathbb E_{\mathbb P_z}[A_{j,\sigma}]\Big|
 \;\le\;\Big(\sum_{\rho\neq1}d_\rho\mathbb E_{\mathbb P_z}\|\widehat A_j(\rho)\|_F^2\Big)^{1/2}
        \Big(\sum_{\rho\neq1}d_\rho\mathbb E_{\mathbb P_z}\|\Pi_{\le d}^{\mathbb P_z}\rho(Z)\|_F^2\Big)^{1/2}.
$$
By Plancherel the first factor is $\le 1+N^{-100p}$. By (1), (3), and $\sum_{\rho\neq1}d_\rho^2=|G|-1$, the second factor squared is $\le(|G|-1)2^{2d-\min_{\rho\neq1}\Gamma_\rho(z)}\le N^{-16}$. Summing over cells and averaging over $\sigma\in G$ invokes 68F's light estimate once per $\sigma$. $\square$

**Resolved families.** (i) *69F's product-of-ANDs* $F(X)=\prod_{i=1}^n(1-2x_{i,1}x_{i,2})$: $G=\mathbb Z_2$, $h_i=x_{i,1}x_{i,2}$, $\gamma_i^{\mathrm{unif}}=3/4$, $\sum\frac12\gamma_i^{\mathrm{unif}}=\frac38n\gg 2d+16k$. (ii) *Modular & quadratic syndromes:* $\mathrm{MOD}_q$ ($G=\mathbb Z_q$) and $\mathrm{SYM}_2=(-1)^{\binom{\sum x_{i,1}}{2}}$ ($G=\mathbb Z_4$). (iii) *Non-abelian Barrington word products:* $G=D_4,S_5$. (iv) *Interacting adjacent-row AND chains:* $G_{\mathrm{chain}}=\prod_{i=1}^n(1-2x_{i,1}x_{i+1,2})$ reduces via (2) on independent set $I=\{1,3,\dots,n-1\}$ to $4^d\cdot 2^{-\Omega(n)}$.

**Finite checks (`group_contraction`).** Exact Efron–Stein weights match $\mathrm{Bern}(\sigma_i^2)$ on all 16 subsets for biased $n=4$ product-of-ANDs ($p_i\in\{\frac13,\frac14,\frac15,\frac25\}$), and uniform $n=4$ gives $\|\Pi_{\le1}F\|_2^2=13/256\le 4(7/16)^4$. On $D_4$'s faithful 2D irrep $\rho:D_4\to O(2,\mathbb Z)$ with non-commuting step laws ($\lambda=(\frac14,\frac58,\frac18)$), exact orthogonality holds on all 64 pairs, Plancherel holds across all 5 irreps, and the quantum-channel trace equals $2783/16384\le 1771/8192$ with $\|\Pi_{\le1}\rho(Z)\|_F^2=39/128$. On $C_4$ chain $G_{\mathrm{chain}}$, $\|\Pi_{\le1}^{[4]}G_{\mathrm{chain}}\|_2^2=13/256<7/16=\mathbb E_{X_{\{1,3\}}}[\|\Pi_{\le1}^{\{0,2\}}G_{\mathrm{chain}}\|_2^2]$.

---

## Loop 2 · Bi-modal product dichotomy, `69F (2)` purity audit, and the exact remaining formula enemies

**Theorem 2.1 (Sharp $L^2$ Bi-Modal Dichotomy & Remaining Formula Enemies).**
1. *(Bi-modal dichotomy):* *For any unit-modulus row product $\phi(X)=\prod_{i=1}^m\phi_i(X_i)$ ($|\phi_i|=1$) under $\mathbb P=\prod_i\mu_i$ with $V:=\sum_{i=1}^m(1-|\mathbb E_{\mu_i}[\phi_i]|^2)$, every threshold $D>0$ satisfies*
$$
 V\le D \;\Longrightarrow\; \big\|\Pi_{>4D}^{\mathbb P}\phi\big\|_{L^2(\mathbb P)}^2\le 2^{-2D},
 \qquad
 V>D \;\Longrightarrow\; \big\|\Pi_{\le D/4}^{\mathbb P}\phi\big\|_{L^2(\mathbb P)}^2< 2^{-D/2}.      \tag{4}
$$
2. *(69F (2) purity audit):* *Non-purity ($\mathbb E_{X_i}h_i\neq0$) never blocks Theorem 1.3 (on $n=4$ product-of-ANDs, 69F (2)'s remnant $\sum_i\|(F+F\circ\tau_i)/2\|_2^2=2$), whereas odd symmetry ($\mathrm{MAJ}_5,\mathrm{MAJ}_7$) yields zero global complement remnant yet evades all group-product syndromes.*
3. *(Exact remaining formula enemies past 69F + 70F Loop 1):*
   - *Pure $L^\infty$-vs-$L^2$ enemy:* Read-once balanced $\mathrm{Tribes}_n=\mathrm{AND}_{m_1}\circ\mathrm{OR}_{m_2}$ ($L=n\le s$ leaves, $h_i=1$) has $L^\infty$ $1/3$-approximate degree $\Omega(\sqrt{n/\log n})=N^{v/2-o(1)}>N^{1/3}$ at $v>2/3$, yet exponentially tiny $L^2(U)$ tail above $d=O(k^2)$, pinpointing 68F (6)–(7)'s $L^\infty$ corner-approximation requirement.
   - *Continuous-band $L^2$ enemy:* $\mathrm{MAJ}_n$ ($L=O(n^{3.03})$, $W_{>d}=\Theta(d^{-1/2})\gg N^{-100p}$) and iterated 3-majority $\mathrm{MAJ}_3^{\circ t}$ ($n=3^t$, $L=5^t=n^{\log_3 5}\approx n^{1.465}$, $\widetilde{\deg}_{1/3}=2^t$) maintain high $L^2$ tails and fill the continuous buffer band $V_a\in[D,16D]$ of $\mathbb Z_{2n+1}$ characters ($\Gamma_a=n\sin^2(\frac{2\pi a}{2n+1})\asymp a^2/n$).

*Proof.* (1) With $B_i\sim\mathrm{Bern}(\sigma_i^2)$ ($\sum\sigma_i^2=V$): if $V\le D$, $\Pr[\sum B_i>4D]\le 2^{-4D}\prod(1+\sigma_i^2)\le(e/16)^D<2^{-2D}$; if $V>D$, (1) at $d=D/4$ gives $\Pr[\sum B_i\le D/4]\le 2^{D/2-V}<2^{-D/2}$. (2)–(3) `formula_enemies` verifies `Tribes(2,2)` has full 16-character support and degree weights $(1/64,9/16,11/32,1/16,1/64)$; $\mathrm{MAJ}_5$ and $\mathrm{MAJ}_7$ have zero even weights and odd profiles $(45/64,5/32,9/64)$ and $(175/256,35/256,21/256,25/256)$; $\mathrm{MAJ}_3^{\circ 2}$ ($25$ leaves on $9$ rows) has exact influence $9/4$, zero even weights, and $W_9=1/256$; $n=4$ product-of-ANDs has 69F (2) remnant $2$. $\square$

---

## Loop 3 · Elementary adaptive 2-coloring decoupling and weighted Jensen chaos bound

Retain the 68F/69F Loop 4–5 $B_2$ selector parameters: $X\in[N]^k$, $c(X)=g^k(X)\in\{0,1\}^k$, $\ell=\lceil k^{1/4}\rceil$, $\sqrt k/2\le h\le 2\sqrt k$, $S=N2^{-h-3\ell}$, $W=Sk^{14}$, $M_0=N2^{-\ell}$, $R=2W$, and adaptive $b$-bundle samplers drawing nonempty bundles ($1\le a\le b$) via injective row maps on fresh domains $M\ge M_0$ with distinct words per symbol.

**Theorem 3.1 (Unconditional Adaptive Multi-Bundle Character Contraction).** *For $1\le b\le h/10$, any $u\in\{0,1\}^k$ with $|U|=|u|\ge b+1$, any cell $\Omega$ with an adaptive $b$-bundle sampler and local test $B\subseteq\Omega$, and any family $\mathcal G$ of $\ge 2^{N-R}$ balanced tables, $\chi_u(c(X)):=\prod_{j\in U}g(X_j)$ satisfies for large $k$:*
$$
 \Big|\mathbb E_{g\sim\mathcal G}\,\mathbb E_{X\sim\mu\mid\Omega}\!\big[\mathbf 1_B(X)\,\chi_u(c(X))\big]\Big|
 \;\le\; \varepsilon_{\mathrm{ch}}\sqrt{\mu(B\mid\Omega)}+\frac{3bk}{M_0},
 \qquad \varepsilon_{\mathrm{ch}}:=12k^2(b^2+1)^2 2^{2b}\,\frac{R+3k}{M_0}.          \tag{5}
$$
*Critically, $2^{2b}$ depends ONLY on $b$ (never on $|U|$), with no non-adaptivity assumption.*

*Proof.* Since $|U|\ge b+1$ and bundle sizes are $\le b$, every sampler path visits at least two bundles meeting $U$. Partition $B=\sum_{1\le a<b'\le k}B_{a,b'}$ ($<k^2$ pairs) by the step indices $a<b'$ of the **last two** bundles meeting $U$, setting $\alpha_{a,b'}:=\mu(B_{a,b'}\mid\Omega)$.

Fix $(a,b')$ and condition on prefix $x_{<a}$ and observed bits $g(x_{<a})$ ($\le k$ words). Stopping paths where $|\mathcal G'|=|\{g\in\mathcal G:g(x_{<a})=\text{obs}\}|<2^{N-R-3k}$ costs $\le 2^{-2k}\ll M_0^{-1}$. On every live prefix ($|\mathcal G'|\ge 2^{N-R'}$, $R'=R+3k$), $U_1:=U\cap A_a$ ($1\le a_1\le b$) and $U_2:=(U\setminus S_{a-1})\setminus U_1$ ($1\le a_2\le b$) are fixed. By injectivity, collisions among step $a$, step $b'$, and $\operatorname{words}(x_{<a})$ have conditional mass $\le\frac{2.5bk}{M_0}$.

On the remaining $N'\ge N-k$ unexposed words, let $Y_a\in[M_a]$, intermediate inactive draws $Z=(Y_{a+1},\dots,Y_{b'-1})$ with law $p(z\mid y_a)$, and $Y_{b'}\in[M_{b'}(y_a,z)]$ define $A_{y_a,z,y_{b'}}:=\Pr[Y_a=y_a,Z=z,Y_{b'}=y_{b'},B_{a,b'}=1\mid x_{<a}]\in[0,p(z\mid y_a)/M_0^2]$, with marginals $\alpha_{y_a,z}=\sum_{y_{b'}}A_{y_a,z,y_{b'}}$, $\alpha_{y_a}=\sum_z\alpha_{y_a,z}$, and $\tilde\alpha=\sum_{y_a}\alpha_{y_a}$. A uniform 2-coloring $V_1\sqcup V_2$ of the unexposed words hits disjoint $(W_1,W_2)$ w.p. $2^{-(a_1+a_2)}$, giving the exact decoupling
$$
 F(g):=\sum_{y_a,z,y_{b'}}A_{y_a,z,y_{b'}}g(W_1(y_a))g(W_2(y_a,z,y_{b'}))
 \;=\; 2^{a_1+a_2}\,\mathbb E_{V_1,V_2}\!\big[F_{V_1,V_2}(g_{V_1},g_{V_2})\big].
$$
Fix $(V_1,V_2)$, making $g_{V_1},g_{V_2}$ independent under uniform $g$. Greedily color $\{y_a:W_1(y_a)\subseteq V_1\}$ into $K_1\le b^2+1$ disjoint-word classes $C_{c_1}$, and for each fixed $(y_a,z)$ color $\{y_{b'}:W_2(y_a,z,y_{b'})\subseteq V_2\}$ into $K_2\le b^2+1$ disjoint-word classes $C_{c_2}(y_a,z)$. Within each color, $\eta_{c_1}(y_a):=g_{V_1}(W_1)$ and $\zeta_{c_2}(y_{b'}):=g_{V_2}(W_2)$ are i.i.d. Rademachers. Put $\gamma_{c_2}(y_a,z):=\sum_{y_{b'}\in C_{c_2}}A_{y_a,z,y_{b'}}\zeta_{c_2}(y_{b'})$ and $\tilde\gamma_{c_2}(y_a):=\sum_z\gamma_{c_2}(y_a,z)$. Cauchy–Schwarz over $z$ gives
$$
 \sum_{y_a}\tilde\gamma_{c_2}(y_a)^2
 \;\le\;\sum_{y_a,z}w_{y_a,z}\!\left(\frac{\tilde\alpha}{p(z\mid y_a)\alpha_{y_a,z}}\,\gamma_{c_2}(y_a,z)^2\right),
 \qquad w_{y_a,z}:=\frac{\alpha_{y_a}p(z\mid y_a)}{\tilde\alpha},\quad \sum_{y_a,z}w_{y_a,z}=1.
$$
Because $\gamma_{c_2}(y_a,z)$ has Rademacher variance proxy $\sigma_{y_a,z}^2=\sum_{y_{b'}}A_{y_a,z,y_{b'}}^2\le p(z\mid y_a)\alpha_{y_a,z}/M_0^2$, setting $\lambda:=M_0^2/(4\tilde\alpha)$ cancels $p(z\mid y_a)\alpha_{y_a,z}$ identically to $\le 1/4$. Jensen's inequality on $\exp(\cdot)$ and $\mathbb E[\exp(Z^2/(4\sigma^2))]\le\sqrt2$ yield
$$
 \mathbb E_{g_{V_2}}\!\left[\exp\!\Big(\frac{M_0^2}{4\tilde\alpha}\sum_{y_a}\tilde\gamma_{c_2}(y_a)^2\Big)\right]\;\le\;\sqrt2.
$$
Markov + union over $K_2\le b^2+1$ colors bounds $\sum_{y_a}(\sum_{c_2}\tilde\gamma_{c_2})^2\le(b^2+1)^2\frac{16R'\tilde\alpha}{M_0^2}$ off prob $\le(b^2+1)\sqrt2 e^{-4R'}$. Conditioned on $g_{V_2}$, Hoeffding over $g_{V_1}$ per color $c_1$ yields $|F_{V_1,V_2}|\le 12(b^2+1)^2\frac{R'\sqrt{\tilde\alpha}}{M_0}$ off prob $O(k^4e^{-4R'})$. Conditioning on $\mathcal G'$ (density $\ge 2^{-R'}$) adds $O(k^4 2^{R'}e^{-4R'})\ll M_0^{-1}$. Averaging over $(V_1,V_2)$ (factor $\le 2^{2b}$), over $x_{<a}$ (concavity of $\sqrt{\tilde\alpha}$), and summing $<k^2$ pairs $(a,b')$ via Cauchy–Schwarz proves (5). $\square$

**Finite checks (`adaptive_chaos`).** On $N=6$ ($b=2$, adaptive), $F(g)=8\mathbb E_{V_1,V_2}[F_{V_1,V_2}]$ holds identically across all 64 tables ($\alpha_{\mathrm{tot}}=7/12$). On an adaptive $(y_a,z,y_{b'})$ kernel with tight entry cap $M_0^{-2}=1/16$, $\sum w_{y_a,z}=1$, max cancellation ratio is $5/24\le 1/4$, and exact Rademacher $2r$-th moments ($r=1,2,3$) obey $(2r-1)!!\sigma^{2r}$. At $k=2^{40},\ell=2^{10},h=2^{20},b=\lfloor h/10\rfloor=104{,}857,s_0=2b=209{,}714,q_{\log}=\lfloor 1.15h\rfloor=1{,}205{,}862$, the character error exponent is $-27{,}465$ and the super-Nečiporuk size gain is $154{,}174$ bits.

---

## Loop 4 · Multi-flip joint cover separation, alphabet-$M$ staircase, and super-Nečiporuk $B_2$ consequence

For $I\subseteq\{0,1\}^k$ ($|I|=K$, $D_I:=\bigcup_{i\in I}D_i$, $\mu_I(A):=\frac{N}{K}\mu(A\cap D_I)$), let $\mathcal C_I^{\mathrm{joint}}(Q,\eta)$ be the infimum of $\sum_{v=1}^Q\mu(B_v)$ over $Q$ admissible $b$-bundle tests covering $D_I\setminus Z_0$ ($\mu_I(Z_0)\le\eta$). Let $\bar{\mathcal C}_I^{(M)}(Q,\eta)$ be the infimum over common $M$-way partitions $I=\bigsqcup_{\sigma=1}^M I_\sigma$ ($p_\sigma:=|I_\sigma|/K$) and $Q$-test covers $\{B_{v,\sigma}\}_{v=1}^Q$ of $D_{I_\sigma}\setminus Z_0$ ($\sum_\sigma p_\sigma\mu_{I_\sigma}(Z_0)\le\eta$) of $\sum_{\sigma=1}^M p_\sigma\sum_{v=1}^Q\mu(B_{v,\sigma})$.

**Theorem 4.1 (Unconditional Multi-Flip Joint Cover Separation & Alphabet-$M$ Staircase).** *Fix $1\le b\le h/10$ and let $I=\ker H\subseteq\{0,1\}^k$ be a linear code of codimension $s_0$ ($K=N2^{-s_0}$) and dual distance $d^\perp(I)\ge b+1$ with $s_0+2b\le 0.4h$ (explicitly $s_0=2b$ disjoint parity blocks of size $\lfloor k/(2b)\rfloor\ge b+1$, $\mu(D_I)=2^{-2b}\ll 2^{-b}$). W.p. $1-o(1)$ over uniform balanced $g$, simultaneously for all $Q\le 2^{1.15h}$, all cosets $I_\alpha=I\oplus t_\alpha$, and all $\eta\in[0,1)$:*
$$
 \boxed{\mathcal C_{I_\alpha}^{\mathrm{joint}}(Q,\eta)\;=\;1-\eta-o(1)} \quad\text{vs. } (1+o(1))2^{-b},
 \qquad
 \boxed{\bar{\mathcal C}_{I_\alpha}^{(M)}(Q,\eta)\;\ge\;\frac{(1-\eta)^2}{M}-o(1)} \quad(1\le M\le 2^b), \tag{6}
$$
*with the $M$-summary floor matched at $M=2^r$ by $r$-row slabs of cost $(1+o(1))2^{-r}$.*

*Proof.* A union bound over $<2^{W+1}$ cell codes, $2^{s_0}$ dual words $u\in I^\perp\setminus\{0\}$ ($|u|\ge b+1$), both signs, and polynomial parameters succeeds via Theorem 3.1 since $R-W=W\gg W+s_0+\log(N+1)$. Summing disjoint cells of $B_v$ by Cauchy–Schwarz gives $|\mathbb E_\mu[\mathbf 1_{B_v\setminus Z_0}\chi_u]|\le\varepsilon_{\mathrm{ch}}\sqrt{\mu(B_v)}+3bk/M_0$ with zero cell-count loss. Expanding $\frac{N}{K}\mathbf 1_{D_{I_\alpha}}=1+\sum_{u\in I^\perp\setminus\{0\}}\chi_u(t_\alpha)\chi_u(c(X))$ and applying Cauchy–Schwarz over $v\in[Q]$ ($C:=\sum_v\mu(B_v)$) yields
$$
 \frac{N}{K}\sum_{v=1}^Q\mu(B_v\cap D_{I_\alpha}\setminus Z_0)
 \;\le\; C+(2^{s_0}-1)\Big(\varepsilon_{\mathrm{ch}}\sqrt{QC}+Q\frac{3bk}{M_0}\Big)
 \;=\; C+o(1),                                                                 \tag{7}
$$
since $2^{s_0}\varepsilon_{\mathrm{ch}}\sqrt Q\le O(k^{20}2^{(0.4+0.575-1)h-2\ell})=O(k^{20}2^{-0.025h-2\ell})=o(1)$. Putting $B_v$ to cover $D_{I_\alpha}\setminus Z_0$ proves $\mathcal C_{I_\alpha}^{\mathrm{joint}}=1-\eta-o(1)$. For an $M$-summary ($C_\sigma:=\sum_v\mu(B_{v,\sigma})$, $\eta_\sigma:=\mu_{I_{\alpha,\sigma}}(Z_0)$), $D_{I_{\alpha,\sigma}}\subseteq D_{I_\alpha}$ and (7) give $p_\sigma(1-\eta_\sigma)\le C_\sigma+o(1)$, so Cauchy–Schwarz gives $\sum_\sigma p_\sigma C_\sigma\ge\sum_\sigma(p_\sigma(1-\eta_\sigma))^2-o(1)\ge(1-\eta)^2/M-o(1)$. $\square$

**Corollary 4.2 (Conditional Super-Nečiporuk $B_2$ Formula Lower Bound).** *Under the $2^{2b}$ cosets of the explicit $s_0=2b$ block-parity code ($b=\lfloor h/10\rfloor$, $h=\lceil\sqrt k\rceil$), any $B_2$ selector formula whose $Q$-piece cut admits coset-compatible $M$-summary wire envelopes ($1\le M\le 2^b$) of average per-coset cost $\le\frac{(1-\eta)^2}{2M}$ (including 69F's $2^{-b}$ scale whenever $M\le 2^{b-2}$) must have $Q>2^{1.15h}$, forcing*
$$
 L_f\;\ge\;\frac{wSQ}{12}\;=\;\Omega\!\left(\frac{N^2}{\log^2 N}\,2^{0.15\sqrt{\log N}-O((\log N)^{1/4})}\right). \tag{8}
$$
*Scope note.* Unconditional under $M$-summary compatibility; removing this assumption for arbitrary $B_2$ formulas remains open.

**Sharpness controls (`joint_cover_staircase`).** On $k=4,N=16$ ($g(x)=x_0\oplus x_1x_2$), $I=\{0,3,12,15\}$ ($d^\perp=2$, 4 cosets) gives single-row joint cost $1$ vs $M=2$ cost $1/2$ vs clustered $I_{\mathrm{cl}}=\{0,1,2,3\}$ ($d^\perp=1$) cost $1/2$; unequal-weight Cauchy–Schwarz verifies $241/720\ge 10201/43200$. At $Q=B_0^2$, two-group slabs break weight-$(b+1)$ checks at cost $(1+o(1))/2$. Finally, nonempty **clamped singleton relations** $R_L=\{(l_0,l_0)\},R_R=\{(r_0,r_0)\},R_{\mathrm{root}}=\{(G(l_0,r_0),G(l_0,r_0))\}$ preserve 69F (8) across all $16\times 8=128$ binary-gate cases when $P_i$ occurs in one leaf, proving $R_v\neq\emptyset$ alone does not break 69F's wall.

---

## Loop 5 · Cross-lane transfer resolution: `STOP 69N.domrect → 70F.jointcover`

**Verdict: `STOP` (`STOP 69N.domrect → 70F.jointcover`).** [69N, Theorem 2.2](../seam_69n_nonlinear_deficit_sp_and_nonpart_rcp/SEAM_REPORT.md) extracts from any $T=E_{\mathrm{ineq}}\cap E_{\mathrm{eq}}\subseteq X\times Y$ ($\mu(T)\ge\varepsilon$, $w$ inequalities, $q_{\mathrm{eq}}$ unbounded-alphabet equalities) a rectangle $R^*\subseteq T$ of measure $\ge\varepsilon^2$ ($w=0$) or $\frac{\varepsilon^{w+1}}{2(5w)^w}$ ($w\ge1$). Porting it to multi-flip $B_2$ covers fails for three exact reasons:

1. **Alphabet-blindness vs. the $1/M$ staircase:** 69F's single-flip slab cover on $[N]^k\times I$,
$$
 T_v^{\mathrm{slab}}:=\big\{(X,i):\operatorname{slab}(X_1)=v\;\wedge\;g^{[b]}(X)=i_{[b]}\big\} \qquad(v\in[B_0]), \tag{9}
$$
   has **$w=0$ inequalities and $q_{\mathrm{eq}}=1$ equality** of alphabet $M=2^b$, covers $\Delta_c$ at cost $2^{-b}$, and yields a legal 69N rectangle $R^*=X^*_{v,u}\times I^*_u$ ($\mu(R^*)=\frac1Q 2^{-2b}\ge\varepsilon^2$) whose extracted $Y$-fiber $I^*_u=\{i\in I:i_{[b]}=u\}$ **collapses dual distance from $d^\perp\ge b+1$ to $1$**. Because 69N Theorem 2.2 pays zero penalty for $N_{\mathrm{eq}}$, it cannot separate $M=1$ (joint cover, cost $1$) from $M=2^b$ (single-flip wall, cost $2^{-b}$).
2. **Diagonal-vs-product measure collapse:** Under $\mu_X\otimes\mathrm{Unif}([N])$, $\mu(\Delta_c)=1/N$; even a single equality $T_1=\{c(X)=i\}$ ($Q=1,w=0,q_{\mathrm{eq}}=1$) satisfies 69N sharply ($\mu(R^*)=1/N^2=\varepsilon^2$) with no lower bound on $Q$.
3. **Non-monochromaticity on Address$\times$Payload ($[N]^k\times\{0,1\}^N$):** Any monochromatic rectangle $R^*=X^*\times\mathcal P^*$ for $P_{c(X)}$ hitting $m\ge1$ names obeys
$$
 \mu(R^*)\;\le\;\frac{m}{N}\cdot 2^{-m}\;\le\;\frac{1}{2N} \qquad(\text{attained at }m\in\{1,2\}), \tag{10}
$$
   so a $w=0$ monochromatic cover forces $S\ge\sqrt{2N}=2^{k/2}\gg Q=2^{\Theta(\sqrt k)}$, confirming $Q$-piece $B_2$ cuts do not induce monochromatic leaves on $[N]^k\times\{0,1\}^N$.

**Finite countermodel (`domrect_transfer`).** On $k=4,N=16$ ($g(x)=x_0\oplus x_1x_2$) and $I=\{0,3,12,15\}$ ($d^\perp=2$), $Q=4$ balanced slabs on $X_0$ give $T_v^{\mathrm{slab}}$ ($w=0,q_{\mathrm{eq}}=1,M=2$) uniquely covering all $32$ $X_0$-consistent diagonal pairs, with $\varepsilon=1/8$, total cost $4\varepsilon=1/2$, extracted rectangle $\mu(R^*)=1/16>\varepsilon^2=1/64$, and dual-distance collapse $d^\perp:2\to 1$. Ceiling (10) is verified for $N\in\{2,4,8,16\}$ and exhaustively on $N=4$ ($\max\mu=1/8$).

---

## Replay and verification boundary

Run from the repository root on CPU 6:

```sh
d=rhofloor/sketches/blueprints/seam_70f_breaking_twothirds_and_joint_b2_cover
p="$d/probe_seam70f.py"
taskset -c 6 python3 -B "$p"
taskset -c 6 python3 -O -W error -B "$p"
taskset -c 6 ./tools/mutate "$p" --data-checks --check-opt
taskset -c 6 ./tools/mutate "$p" --seed 70 --limit 8 --check-opt
```

* Source `probe_seam70f.py`: 19,599 bytes, SHA-256 `182bfc3df02c3dabb56038608e9900cdbfe97ecf332f8cbf981fed2b304b7d6d`, runtime `0.053 s`, zero `assert`s, zero floats (`int` and `fractions.Fraction` only).
* Both `python3 -B` and `python3 -O -W error -B` exited zero with empty stderr and byte-identical 372-byte stdout, SHA-256 `d0b21c90f124c2b83e94263cc32ddf63efdd13eda892c0b5a976c1f56955546d`.
* Mutation checks: **26/26** targeted damages killed in both normal and `-O` modes; `--seed 70 --limit 8 --check-opt` killed **8/8** candidates by exception in both modes out of 1,638 candidate edits.
* The replay tests finite exact identities, non-abelian $D_4$ channel contractions, adaptive decoupling/Jensen cancellation, exponent ledgers, and countermodels; it does not formalize the asymptotic concentration bounds or claim an unrestricted $B_2$ or universal composition exponent improvement.
