# Seam 73S · All-\(d\) three-base \(\mathbb F_3\) permanent theorems, \(d=7\) structural pinch, two-zone weighted hybrid peeling vs. empty-annulus bypass in \(\mathrm{Res}(\mathrm{MOD}_6)\), and `STOP: 72X.rm2 → 73S.frege`

Stage 1 manuscript on base `a6dd9bd`, Core 5. [Exact finite diagnostics](probe_seam73s.py). All theorems in Loops 1–3 are **100% unconditional and self-contained** (no external preprint or named hypothesis is used in any proof). No Lean verification or priority claim.

| Loop | Result & Scope |
|---|---|
| **1 (SUMMIT ALGEBRA — Unconditional)** | **All-\(d\) 3-base \(\mathbb F_3\) permanent & \(d=7\) pinch:** All-\(2k\) enumeration-free \(P_{k+1}=\cdots=P_{2k}=0\iff S\simeq H_2^{\oplus k}\) (`Thm 1.1`); All-\(d\) Weight-1 Column Completion Lift (closing all \(d=7\) weight-1-column matrices, incl. \(H_2^{\oplus3}\oplus I_1\), plus \(H_2^{\oplus2}\oplus M_3\) for all `42/42` \(H_2\)-free \(\operatorname{perm}(M_3)=0\) blocks) & Bidegree Filtration (`Thm 1.2`); Exact \(P_3(R)^\perp\) \(\Gamma\)-iso, Nowhere-Zero Cubic Fullness \(P_3(R)=A_3\) (\(\forall d\ge3\)), and Support-Block Cubic Inclusion (`Thm 1.3`); \(d=7\) pinch eliminating weight-1 cols, \(6\times6\) dual-blocks, \(\operatorname{rank}(B^{\circ2})=1\) (\(\forall d\le7\); \(H_8\) sharp at \(d=8\)), \((1,6)\), \((3,4)\) \(k_1=3/k_2=4\), and \((2,5)\) \(k_1=2/k_2=5\) (`935` \(5\times5\) audit: `0` with \(\dim P_4\le3\)) (`Thm 1.4`). |
| **2 (Unconditional)** | **Two-Zone Hybrid Peeling \(C_{\mathrm{hyb}}\) vs. Empty-Annulus Bypass \(W_{\mathrm{bypass}}\):** \(C_{\mathrm{hyb}}=C_0\cup C_1\) gives \(|C_{\mathrm{hyb}}|=O_K(bf(\log\log b)^2)\) and \(|E(T'\Rightarrow C_{\mathrm{hyb}})|=O_K(bf^2g_*(\log\log b)^2)\) (\(\kappa=2\)) on every DAG obeying `71S (1)`, **simultaneously collapsing both `72S`'s \(W_{\mathrm{antichain}}\) and \(W_{\mathrm{ladder}}\) to \(\kappa=2\)** (`Thm 2.1`). Filling `72S`'s global-upgrade gap, a **fully labeled, globally valid, order-independent** DAG \(W_{\mathrm{bypass}}\) (\(|W_0|\le b^2f\), all four `71S (1)` caps globally, zero poor, \(D_2=\varnothing\)) forces \(L_j(c_m)=\varnothing\) before \(u_i^*\), stripping \(q=\lfloor\sqrt{fg_*}\rfloor\) branches uncut to leave \(\Theta(bf^{5/2}g_*^{5/2})\) (\(\kappa=5/2>2\)) direct \(T'\Rightarrow T'\) edges with \(|\partial_{\mathrm{in}}D_y^+|=\Theta(bf)\) per heavy \(y\) (`Thm 2.2`). |
| **3 (Unconditional `STOP`)** | **`STOP: 72X.rm2 → 73S.frege`:** Direction inversion; insensitivity of `71S Thm 3.2(3)`'s \(t=1\) width-2 barrier \(\Omega_s(n^{3/2}/\sqrt L)\); **Pair-Variable Chu–Vandermonde Collapse** of sparse \(O(n)\)-line \(E_{\mathrm{rm2}}\) to \(2^{O(\sqrt{n\ln(1/\delta_0)}\log n)}\) rank while matching `69S`/`70S`'s \(\Omega(n)\) Loop-4 height; Veronese-vs.-line-count wall forcing dense \(\mathrm{RM}(2,h)\) into \(h=O(\sqrt n)\) or \(\Omega(n^2)\) lines (`Thm 3.1`). |

---

## Loop 1 · All-\(d\) three-base \(\mathbb F_3\) permanent theorems and \(d=7\) structural pinch

Continue [70S Loop 2](../seam_70s_past_kappa3_resmod6_and_d6_perm/SEAM_REPORT.md), [71S Loop 2](../seam_71s_kappa2_spinerelay_resmod6_and_d6_perm/SEAM_REPORT.md), and [72S Loop 1](../seam_72s_d6_perm_closure_and_peeling_pebbling/SEAM_REPORT.md) for general \(d\ge1\): \(A=\mathbb F_3[x_1,\dots,x_d]/(x_i^2)\), \(C=\mathbb F_3[x_1,\dots,x_d]/(x_i^3)\), \(\pi:C\to A\), \(P_j(R)\le A_j\) spanned by \(j\)-fold products of columns \(y_m=(R^\top x)_m\) of \(R\in\mathrm{GL}_d(\mathbb F_3)\), \(B=R^{-1}\) (rows \(b^{(m)}\)), \(D=S^{-1}\) (rows \(d^{(m)}\)), and \(F_S=\prod_{m=1}^d(S^\top x)_m\in C_d\). Call \(S\in\mathrm{GL}_d(\mathbb F_3)\) **universally completing** if \(\bigoplus_{j=0}^d P_j(R)\cdot P_{d-j}(S)\ne0\) in \(A_d\) for every \(R\in\mathrm{GL}_d(\mathbb F_3)\) (nonzero \(d\times d\) permanent minor of \([R\ S]\) and \(2d\times2d\) doubled-row permanent in \(\mathbb F_3\)). For all \(d\ge2\), \(P_2(R)^\perp\cong\ker((B^{\circ2})^\top)\) via \(M(H)=B^\top\operatorname{diag}(\delta(H))B\), giving \(\dim P_2(R)=\binom{d}{2}-d+\operatorname{rank}(B^{\circ2})\) and \(\dim P_2(R)^\perp=d-\operatorname{rank}(B^{\circ2})\). When \(P_d(S)=P_{d-1}(S)=0\), \(P_{d-2}(S)=\operatorname{span}\{H_{ij}(S):=\pi(\partial_i\partial_j F_S)=x_i x_j Q_{ij}\}\).

### Theorem 1.1 (All-\(2k\) Classification of \(P_{k+1}=\cdots=P_{2k}=0\) — Enumeration-Free, Unconditional)
*For every \(k\ge1\) (\(d=2k\)), \(S\in\mathrm{GL}_{2k}(\mathbb F_3)\) satisfies \(P_{k+1}(S)=\cdots=P_{2k}(S)=0\) **iff** \(S\) is monomially equivalent to \(H_2^{\oplus k}\).*

*Proof.* Sufficiency holds by pigeonhole on \(k\) disjoint \(H_2\)-blocks (\(y_{2r-1}y_{2r}=0\) in \(A\)). Conversely, \(P_j(S)=0\) (\(\forall j>k\)) forces every monomial of \(F_S\in C_{2k}\) to have \(\ge k\) doubled variables, hence every variable has exponent \(2\):
\[
 F_S \;=\; \sum_{I\in\binom{[2k]}{k}} c_I \prod_{i\in I} x_i^2 \;\in\; C_{2k}. \tag{1}
\]
Because \(t^3=t\) in \(\mathbb F_3\), \(y=S^\top x\) is a ring automorphism of \(C=\mathbb F_3[x_1,\dots,x_{2k}]/(x_i^3)\). Expanding \(w=\sum_{m=1}^{2k}\alpha_m d^{(m)}\) in the dual basis \(D=S^{-1}\) and using \(\partial_{y_m}^2(y_1\cdots y_{2k})=0\) gives
\[
 D_w^2 F_S \;=\; 2\sum_{1\le m<n\le 2k}\alpha_m\alpha_n\prod_{r\notin\{m,n\}} y_r. \tag{2}
\]
Linear independence of \(\prod_{r\notin\{m,n\}} y_r\) in \(C\) implies the projective zero locus \(\mathbb P(\mathcal L):=\{[w]:D_w^2 F_S=0\}\) has **exact cardinality \(2k\)**, equal to \(\{[d^{(1)}],\dots,[d^{(2k)}]\}\). In \(x\)-coordinates, \(D_w^2 F_S=0\) separates into
\[
 c_I w_i w_j \;=\; 0 \quad (\forall I,\ i\ne j\in I),\qquad \sum_{i\notin J} c_{J\cup\{i\}} w_i^2 \;=\; 0 \quad (\forall |J|=k-1). \tag{3}
\]
Since `(3)` depends **solely on \(\operatorname{supp}(w)\)**, \(\mathcal L\) is sign-flip closed. Thus every dual row \(d^{(m)}\) with \(s_m=|\operatorname{supp}(d^{(m)})|\) forces all \(2^{s_m-1}\) projective sign-flips into the linearly independent rows of \(D\) inside \(s_m\)-dimensional \(\mathbb F_3^{\operatorname{supp}(d^{(m)})}\); \(2^{s-1}>s\) for \(s\ge3\) (`perm_alld[0]`) forces \(s_m\le2\). Also \(s_m\ne1\), else \(\partial_i^2 F_S=0\implies\partial_i F_S=0\) on `(1)`, contradicting \(\dim D^1(F_S)=2k\). Hence \(s_m=2\) for all \(m\), pairing the \(2k\) rows into \(k\) sign-flip pairs on pairwise disjoint supports \(\{a_r,b_r\}\), giving \(D\simeq H_2^{\oplus k}\) and \(S\simeq H_2^{\oplus k}\). \(\square\)

### Theorem 1.2 (Weight-1 Column Lift, \(H_2^{\oplus2}\oplus M_3\) Completion, and Bidegree Filtration — Unconditional)
1. *(All-\(d\) Weight-1 Column Universal Completion Lift — enumeration-free):* For \(d\ge2\), if \(S\in\mathrm{GL}_d(\mathbb F_3)\) has a weight-1 column \(c e_i\) (arbitrary entries in row \(i\) of the other \(d-1\) columns) whose complementary \((d-1)\times(d-1)\) minor \(S'\) completes universally, then \(S\) completes universally against every \(R\in\mathrm{GL}_d(\mathbb F_3)\). Combining with `72S v2 Thm 1.3` (\(d=6\)): **every** \(S\in\mathrm{GL}_7(\mathbb F_3)\) with a weight-1 column (incl. \(H_2^{\oplus3}\oplus I_1\), every \(\begin{pmatrix}S'&0\\r^\top&1\end{pmatrix}\), and every matrix whose inverse has a \(6\times6\) dual-block) completes universally, as does every \(S\in\mathrm{GL}_{6+t}(\mathbb F_3)\) (\(t\ge0\)) reducible to \(\mathrm{GL}_6(\mathbb F_3)\) by peeling weight-1 columns.
2. *(Pure-monomial \(H_2^{\oplus2}\oplus M_3\) completion at \(d=7\) — enumeration-free):* Every \(M_3\in\mathrm{GL}_3(\mathbb F_3)\) with \(\operatorname{perm}(M_3)=0\) and **no \(H_2\)-column-pair** (`42/42`, and `57/69` total incl. all `18/18` clean blocks; `perm_alld[1]`) has a pure monomial \(x_a x_b\in P_2(M_3)\), whence \(S=H_2^{\oplus2}\oplus M_3\) completes universally via \(P_3(R)\cdot P_4(S)\ne0\). (The exact `12` remaining \(\operatorname{perm}(M_3)=0\) blocks are the upper-triangular \(H_2\)-twists \(((0,1,1),(0,1,2),(1,\pm1,\pm1))\).)
3. *(All-\(d\) Bidegree Filtration Inequality — enumeration-free):* For every \(d\ge2\), \(1\le k\le d-1\), \(R=\begin{pmatrix}R_1&0\\ *&R_2\end{pmatrix}\in\mathrm{GL}_d(\mathbb F_3)\) (\(R_1\in\mathrm{GL}_k, R_2\in\mathrm{GL}_{d-k}\)), and \(0\le s\le d\),
   \[
    \dim P_s(R) \;\ge\; \sum_{a+b=s} \dim P_a(R_1)\cdot\dim P_b(R_2). \tag{4}
   \]

*Proof.* **(1)** Relabel column \(d\) of \(S\) to \(x_d\) (\(z_r=\tilde z_r+c_r x_d\)). In \(A\), \(x_d^2=0\) gives \(x_d P_{d-1-j}(S')\subseteq P_{d-j}(S)\). Given \(R\in\mathrm{GL}_d(\mathbb F_3)\), pick \(d-1\) independent columns \(C\) of \(R_{[d-1],:}\) so \(R':=R_{[d-1],C}\in\mathrm{GL}_{d-1}(\mathbb F_3)\). Universal completion gives \(f'\in P_j(R'), g'\in P_{d-1-j}(S')\) with \(f'g'\ne0\); lifting \(f'\) on \(C\) to \(f\in P_j(R)\) (\(f|_{x_d=0}=f'\)) yields \(f\cdot(x_d g')=(f'g')x_d\ne0\). And \(B e_i=c e_m\iff R e_m=c^{-1}e_i\).

**(2)** Since every nowhere-zero \(B_3\in\mathrm{GL}_3(\mathbb F_3)\) has \(\operatorname{perm}(B_3^{-1})=\pm1\ne0\), \(\operatorname{perm}(M_3)=0\) forces \(\operatorname{rank}(B_3^{\circ2})\in\{2,3\}\), so \(\dim P_2(M_3)\in\{2,3\}\). At \(\dim P_2=3\), \(P_2(M_3)=A_2\). At \(\dim P_2=2\), \(P_2(M_3)^\perp=\operatorname{span}(v)\) has zero-diagonal symmetric \(M(v)=B_3^\top\operatorname{diag}(\delta)B_3\) with \(\det M(v)=2v_5 v_6 v_7\) and \(\operatorname{rank}(M(v))=|\operatorname{supp}(\delta)|\). If \(|\operatorname{supp}(\delta)|=2\), \(\det M(v)=0\implies v_c=0\implies x_a x_b\in v^\perp=P_2(M_3)\). If \(|\operatorname{supp}(\delta)|=3\), \(\operatorname{rank}(B_3^{\circ2})=2\) forces a \((1,2\to3)\) triple in \(B_3\), supplying an \(H_2\)-column-pair to \(M_3=B_3^{-1}\). With \(x_a x_b\in P_2(M_3)\), picking \(5\) independent columns of \(R_{[7]\setminus\{a,b\},:}\) yields \(\widetilde R\in\mathrm{GL}_5(\mathbb F_3)\); `70S Thm 2.2`'s 5-coordinate proof gives \(P_3(\widetilde R)\cdot(A_1(\{1,2\})\otimes A_1(\{3,4\}))\ne0\), and multiplying by \(x_a x_b\) proves \(P_3(R)\cdot P_4(H_2^{\oplus2}\oplus M_3)\ne0\).

**(3)** Filter \(A_s([d])=\bigoplus_{a+b=s} V_{a,b}\) (\(V_{a,b}=A_a([k])\otimes A_b(\{k+1..d\})\)) by \(F_a=\bigoplus_{a'\le a} V_{a',s-a'}\). Since \(y_{k+1},\dots,y_d\in A_1(\{k+1..d\})\), the image of \(P_s(R)\cap F_a\) in \(F_a/F_{a-1}\cong V_{a,s-a}\) contains \(P_a(R_1)\otimes P_{s-a}(R_2)\); summing over \(a\) gives `(4)` (`perm_alld[1]`). \(\square\)

### Theorem 1.3 (All-\(d\) Exact \(P_3(R)^\perp\) \(\Gamma\)-Isomorphism, Nowhere-Zero Cubic Fullness, and Block-Cubic Inclusion — Enumeration-Free, Unconditional)
Let \(d\ge3\) and \(R=B^{-1}\in\mathrm{GL}_d(\mathbb F_3)\).
1. *(Exact \(P_3(R)^\perp\) annihilator isomorphism):* Mapping \(H\in P_3(R)^\perp\subseteq A_{d-3}\) to \(T(H)_{a,b,c}=\mathrm{top}(x_a x_b x_c H)\) and transforming via \(y=R^\top x\) gives an exact isomorphism
   \[
    P_3(R)^\perp \;\cong\; \Big\{\Gamma=(\gamma_{m,n})_{1\le m,n\le d},\ \gamma_{m,m}=0 \;:\; \sum_{m\ne k}\gamma_{m,k} B_{m,a}^2 \;=\; B_{k,a}\sum_{n\ne k}\gamma_{k,n} B_{n,a}\ \ \forall a,k\in[d]\Big\}. \tag{5}
   \]
2. *(All-\(d\) Nowhere-Zero Cubic Fullness):* If \(\operatorname{rank}(B^{\circ2})=1\) (\(B\) nowhere-zero), then \(P_3(R)=A_3\) (\(\dim P_3(R)=\binom{d}{3}\)) for **every** \(d\ge3\).
3. *(All-\(d\) Support-Block Cubic Inclusion via \(-3\equiv0\pmod3\)):* If \(J\subseteq[d]\) (\(|J|\ge3\)) satisfies that every row of \(B\) nonzero on \(J\) is **nowhere-zero** on \(J\) and at most \(|J|+1\) rows of \(B\) are nonzero on \(J\), then \(A_3(J)\subseteq P_3(R)\).

*Proof.* **(1)** In \(y\)-coordinates, \(\widetilde T_{m,n,p}=0\) for distinct \(m,n,p\). Putting \(\delta_m=\widetilde T_{m,m,m}\), \(\gamma_{m,n}=\widetilde T_{m,m,n}\) (\(m\ne n\)), changing back via \(x=B^\top y\) gives
\[
 T(H)_{a,b,c} \;=\; \sum_m \delta_m B_{m,a} B_{m,b} B_{m,c} \;+\; \sum_{m\ne n}\gamma_{m,n}\big(B_{m,a}B_{m,b}B_{n,c}+B_{m,a}B_{n,b}B_{m,c}+B_{n,a}B_{m,b}B_{m,c}\big). \tag{6}
\]
Setting \(a=b=c\) in \(T_{a,a,a}=0\) kills the \(\gamma\)-sum (\(3\equiv0\)) and uses \(t^3=t\) in \(\mathbb F_3\) to give \((B^\top\delta)_a=0\ \forall a\implies\delta=0\). Then \(T_{a,a,c}=0\) reads \(\sum_k\big(\sum_{m\ne k}\gamma_{m,k}B_{m,a}^2-B_{k,a}\sum_{n\ne k}\gamma_{k,n}B_{n,a}\big)B_{k,c}=0\ \forall a,c\); row independence of \(B\) proves `(5)` (`perm_alld[2]`).

**(2)** At \(B_{m,a}^2=1\), multiplying `(5)` by \(B_{k,a}\) gives \((\sum_{m\ne k}\gamma_{m,k})b^{(k)}=\sum_{n\ne k}\gamma_{k,n}b^{(n)}\implies\Gamma=0\).

**(3)** Let \(K_J\) be the rows of \(B\) nonzero on \(J\) (\(|K_J|\le|J|+1\)). Only \(K_J^2\) enters \(T(H)|_{J^3}\), and multiplying `(5)` on \(a\in J\) by \(B_{k,a}\) gives \(s_k^{(J)} b^{(k)}|_J=\sum_{n\in K_J\setminus\{k\}}\gamma_{k,n} b^{(n)}|_J\). Since \(\{b^{(n)}|_J:n\in K_J\}\) spans \(\mathbb F_3^J\), its relation space has dimension \(|K_J|-|J|\le1\). At \(|K_J|=|J|\), \(\gamma|_{K_J^2}=0\). At \(|K_J|=|J|+1\), let \(\sum_{n\in K_J}\lambda_n b^{(n)}|_J=0\) span the unique relation; then \(\gamma_{k,n}=c_k\lambda_n\) (\(n\ne k\)), so \(\sum_{m\ne n} c_m\lambda_n B_{m,a}B_{m,b}B_{n,c}=-\sum_m c_m\lambda_m B_{m,a}B_{m,b}B_{m,c}\), and the three cyclic terms in `(6)` sum to \(-3\sum_m c_m\lambda_m B_{m,a}B_{m,b}B_{m,c}\equiv0\pmod3\). Thus \(T(H)|_{J^3}=0\), i.e. \(A_3(J)\subseteq P_3(R)\). \(\square\)

### Theorem 1.4 (Structural Pinch of Putative \(d=7\) Counterexamples & Sharp \(d=8\) Boundary — Unconditional)
In **every** putative \(d=7\) counterexample \((I_7,R,S)\) (\(B=R^{-1}, D=S^{-1}\)):
1. None of \(R,S,B,D\) has a weight-1 column (no \(6\times6\) dual-block), and neither \(R\) nor \(S\) is equivalent to \(H_2^{\oplus3}\oplus I_1\) or \(H_2^{\oplus2}\oplus M_3\) (\(H_2\)-free \(\operatorname{perm}(M_3)=0\)).
2. For all \(d\le7\), \(\operatorname{rank}(B^{\circ2})\ne1\). At \(d=7\), \(\operatorname{rank}(B^{\circ2}),\operatorname{rank}(D^{\circ2})\ge2\), \(\dim P_2(R),\dim P_2(S)\ge16\), and \(\dim P_5(R),\dim P_5(S)\le5\). *(Sharpness at \(d=8\):* \(H_8=H_2^{\otimes3}\) obeys \(\operatorname{rank}(B^{\circ2})=1\) and \(P_7=P_8=0\) with profile `(8,21,56,49,48,21,0,0)`, `perm_alld[2]`, where Theorems 1.1 & 1.3 still force any partner \(S\simeq H_2^{\oplus4}\), killed by \(\dim P_6(H_8)=21>4=\dim P_2(H_2^{\oplus4})^\perp\).)
3. At \(\operatorname{rank}(B^{\circ2})=2\) with `70S Thm 2.3(1)` partition \([7]=J_1\sqcup J_2\) and row classes \(K_1\sqcup K_2\sqcup K_{12}\):
   - **\((1,6)\)** and **\((3,4)\) with \(k_1=3\) or \(k_2=4\)** are unconditionally eliminated (enumeration-free);
   - **\((2,5)\) with \(k_1=2\) or \(k_2=5\)** is unconditionally eliminated (exhaustive audit of all `1,365` normalized \(5\times5\) nowhere-zero \(B_2\): `935` invertible, `425` with \(P_5=0\), **`0`** with \(\dim P_4\le3\), `300` with `4`, `125` with `5`; `perm_alld[3]`).
   Surviving \(\operatorname{rank}(B^{\circ2})=2\) cases at \(d=7\) are strictly confined to mixed non-block-triangular \((2,5)\) (\(k_1\le1, k_2\le4, k_{12}\ge2\), forcing \(\dim P_5(S)\le1\) on single pair \(J_1\)) and mixed \((3,4)\) (\(k_1\le2, k_2\le3, k_{12}\ge2\), \(\dim P_5(S)\le3\); \(A_3(J_2)\subseteq P_3(R)\) at \(k_1=2\)).

*Proof.* **(1)** Theorem 1.2(1)–(2). **(2)** Nowhere-zero \(B\) forces \(P_d(S)=P_{d-1}(S)=0\), \(\operatorname{diag}(\delta)Be_i=0\implies P_{d-2}(S)=0\), and Theorem 1.3(2) gives \(P_3(R)=A_3\implies P_{d-3}(S)=0\), requiring \(\ge4\) doubled variables in \(F_S\in C_d\) (impossible for \(d\le7\); forces \(S\simeq H_2^{\oplus4}\) at \(d=8\) by Theorem 1.1). **(3)** On \((1,6)\): \(P_2(R)^\perp\) kills \(P_5(S)\), so \(P_4(S)=\operatorname{span}\{x_i x_j x_k L_{ijk}\}\), while Theorem 1.3(3) gives \(A_3(J_2)\subseteq P_3(R)\), forcing \(P_4(S)\) free of \(x_1\) and \(\partial_1 F_S=0\). On \((3,4)\) \(k_1=3/k_2=4\): `(4)` with \(\operatorname{perm}(R_3)=\pm1\) and \(P_3(R_4)=A_3\) gives \(\dim P_6(R)\ge4>0\) (`5` in `perm_alld[3]`). On \((2,5)\) \(k_1=2/k_2=5\): `(4)` gives \(P_5(R_5)\ne0\implies\dim P_6(R)\ge2\), else \(\dim P_5(R)\ge 2\dim P_4(R_5)\ge8>5\ge\dim P_2(S)^\perp\). \(\square\)

---

## Loop 2 · Two-zone weighted hybrid peeling vs. globally valid empty-annulus bypass in \(\mathrm{Res}(\mathrm{MOD}_6)\)

Import `69S Loop 2`, `71S Thm 1.1`, and `72S Loop 2`: \(b=\lfloor cn\rfloor\), \(f\in[1,\log_2 b]\), \(g_*=\ln(2\log_2 b)\), \(V=32bf\), \(r=\lfloor b/4096\rfloor\), \(T'=(T\cap W')\setminus\mathrm{poor}\), \(D=W'\setminus(T\cup\mathrm{poor})\), with `71S (1)`'s four global radius-\(r\) caps \(|B_r^+(z)|\le128bf\), \(|B_r^+(z)\cap\mathrm{poor}|\le128\epsilon b\), \(|B_r^+(z)\cap T|=O(fg_*)\), \(\sum_{B_r^+(z)} c_v=O(bf^2 g_*)\). Define the **global monotone ancestry weight**:
\[
 w_{\mathrm{anc}}(z) \;:=\; \big|D^-(z)\cap T'\big| \quad (z\in D), \qquad W_{\mathrm{tot}}:=\sum_{z\in D} w_{\mathrm{anc}}(z)=\sum_{t\in T'}|D^+(t)|\le 32bf|T'|=O(b^2 f^2 g_*). \tag{7}
\]
Fix \(K\ge2\) and split \(D=D_0\sqcup D_1\sqcup D_2\) monotonically into \(D_0=\{w_{\mathrm{anc}}\le fg_*\}\), \(D_1=\{fg_*<w_{\mathrm{anc}}\le f^K g_*\}\), and \(D_2=\{w_{\mathrm{anc}}>f^K g_*\}\).

### Theorem 2.1 (Two-Zone Weighted Hybrid Peeling \(C_{\mathrm{hyb}}\) — Simultaneous \(\kappa=2\) Collapse of Both `72S` Barriers, Unconditional)
Form \(C_{\mathrm{hyb}}:=C_0\cup C_1\subseteq D\) from `71S Thm 1.1(3)`'s unweighted peeling \(C_0\subseteq D_0\) (\(J_*=\lceil\log_2(128f)\rceil=O(\log\log b)\), \(a_0=\lfloor r/(8(J_*+2))\rfloor\)) and **$w_{\mathrm{anc}}$-weighted dyadic peeling** \(C_1\subseteq D_1\) (\(W_0=128 b f^{K+1} g_*\), \(a_1=\lfloor r/(8(J_1+2))\rfloor=\Theta_K(b/g_*)\), \(J_1=\lceil\log_2(128 f^K g_*)\rceil=O_K(\log\log b)\), \(W_j=W_0/2^j\), base \(W_{J_1}\in[a_1 f g_*, 2a_1 f g_*]\), cutting minimum-\(w_{\mathrm{anc}}\)-weight layers in \([R_j-a_1+1,R_j]\) and stripping forward closures \(H_j(c)\)). On **every** pruned DAG \(W'\) obeying `71S (1)`:
1. *(Unconditional \(\kappa=2\) relay & incoming-edge budget):*
   \[
    |C_{\mathrm{hyb}}| \;=\; O_K\big(bf(\log\log b)^2\big), \qquad \big|E(T'\Rightarrow C_{\mathrm{hyb}})\big| \;=\; \sum_{z\in C_{\mathrm{hyb}}} w_{\mathrm{anc}}(z) \;=\; O_K\big(bf^2 g_*(\log\log b)^2\big) \qquad (\kappa=2), \tag{8}
   \]
   and every \(C_{\mathrm{hyb}}\)-free path \(t\leadsto w\) (\(t,w\in T'\)) avoiding \(D_2\) and stripped shortcut cores \(H_j(c)\) has length \(<2a_0+2a_1<r\), contributing \(O(bf^2 g_*^2)\) edges by `71S (1)` Cap 3.
2. *(Simultaneous collapse of BOTH `72S Thm 2.1` barriers):* On \(W_{\mathrm{antichain}}\), \(C_0\) cuts foreign paths \(Q_\alpha\subset D_0\) (\(w_{\mathrm{anc}}=0\)) while \(C_1\) cuts \(\{u_i^*\}\)/\(Q^*\subset D_1\), collapsing \(|E(T'\Rightarrow C)|\) from \(\Theta(bf^3g_*)\) to \(\Theta(bfg_*)\) and total edges to \(\Theta(bf^2g_*)\) (`in: 16 -> 4`, `tot: 20 -> 9`; `hybrid[0]`). On \(W_{\mathrm{ladder}}\), \(C_1=\varnothing\) (depth \(\lceil\log_2 f\rceil<a_1\)) and \(C_0\) cuts the \(f\) rails in \(D_0\), collapsing edges to \(O(bf^2g_*^2)\) (`36 -> 30`, max cut ancestry `2`; `hybrid[1]`).

*Proof.* **(1)** `71S Thm 1.1(3)` bounds \(|C_0|=O(bf(\log\log b)^2)\), and \(w_{\mathrm{anc}}\le fg_*\) on \(D_0\) gives \(\sum_{C_0} w_{\mathrm{anc}}=O(bf^2 g_*(\log\log b)^2)\). On \(D_1\), each scale \(j<J_1\) has \(\le W_{\mathrm{tot}}/W_{j+1}\) disjoint cores of layer weight \(\le W_j/a_1\) (total \(\le 2W_{\mathrm{tot}}/a_1\)); at \(j=J_1\), every length-\(a_1\) path core in \(D_1\) has weight \(>a_1 fg_*\), giving \(\le W_{\mathrm{tot}}/(a_1 fg_*)\) cores of layer weight \(\le W_{J_1}/a_1\le 2fg_*\) (again \(\le 2W_{\mathrm{tot}}/a_1\)). Summing over \(J_1+1\) scales yields \(\sum_{C_1} w_{\mathrm{anc}}\le(J_1+1)\frac{2W_{\mathrm{tot}}}{a_1}=O_K(bf^2g_*(\log\log b)^2)\) and \(|C_1|\le\frac{1}{fg_*}\sum_{C_1} w_{\mathrm{anc}}=O_K(bf(\log\log b)^2)\), proving `(8)`. Monotonicity splits non-bypass paths in \(D_0\cup D_1\) into length \(<2a_0\) plus \(<2a_1\). **(2)** Immediate from the \(D_0/D_1\) split. \(\square\)

### Theorem 2.2 (Globally Valid, Order-Independent Empty-Annulus Bypass \(W_{\mathrm{bypass}}\) — Filling `72S`'s Global-Upgrade Gap, Unconditional)
For growing \(b\) and \(2C\le f\le\log_2 b\), an explicit **fully labeled, globally valid** indegree-\(\le2\) DAG \(W_{\mathrm{bypass}}\) (\(|W_0|\le b^2 f\) *before* sampling \(P\), live pools \(|A_v|>\lfloor b/8\rfloor\), unit losses \(|M_v|\le1\), zero poor vertices, \(|D^+(u)|\le32bf\), **all four `71S (1)` radius-\(r\) caps globally at every vertex**, \(D_2=\varnothing\)) **simultaneously defeats** `71S`'s \(C\), Theorem 2.1's \(C_{\mathrm{hyb}}\), internal \(D_y^+\) peeling, and direct \(\partial_{\mathrm{in}} D_y^+\) cutting:
1. *(Massive essential boundary):* Each of the \(M_0=\Theta(b/f)\) kept components \(G_i\) has \(|\partial_{\mathrm{in}} D_{y_i}^+|=\Theta(bf)\) merge gates on top-to-bottom paths (both parents \(\le fg_*\)), giving \(\sum_y|\partial_{\mathrm{in}} D_y^+|=\Theta(b^2)\gg O(bf(\log\log b)^2)\).
2. *(Order-independent empty-annulus strip & \(\kappa=5/2\) bypass):* In **every** center-processing order of both \(C\) and \(C_{\mathrm{hyb}}\), the \(q=\lfloor\sqrt{fg_*}\rfloor\) sibling shortcut centers \(c_1,\dots,c_q\) trigger at a **strictly earlier dyadic scale** than \(u_i^*\) with **empty cut annuli \(L_j(c_m)=\varnothing\)**, stripping all \(q\) length-\(2r\) branches uncut and leaving
   \[
    \big|E_{\text{direct}}(T'\Rightarrow T')\text{ bypassing }C_{\mathrm{hyb}}\big| \;=\; \Theta\big(b f^{5/2} g_*^{5/2}\big) \qquad (\kappa=5/2 > 2). \tag{9}
   \]
   Unconditional unrestricted \(\mathrm{Res}(\mathrm{MOD}_6)\) size remains \(\Omega(n^2(\log n/(\log\log n)^2)^{1/3})\); overcoming \(W_{\mathrm{bypass}}\) requires non-stripping / recursive longest-path peeling inside stripped cores \(H_j(c)\), plus control of \(E(C_{\mathrm{hyb}}\Rightarrow C_{\mathrm{hyb}})\) and \(D_2\).

*Proof.* Build \(M_{\mathrm{tot}}=\lfloor b/64\rfloor\) disjoint components \(G_i\) under `70S Prop 1.2`'s labeling (\(k=\lfloor b/(fg_*)\rfloor\), \(s_0=\lfloor fg_*\rfloor\), core pool \(A^{(i,0)}\) of size \(\lfloor b/4\rfloor+1\)), yielding \(M_0=\Theta(b/f)\) kept components with unique sampled \(y\in P\) and zero poor vertices. In each \(G_i\):
- **Top fans:** Split each of \(f\) top blocks into two half-blocks of size \(s_0'=\lfloor fg_*/2\rfloor+1\), fan each to \(N_{\mathrm{bd}}=\lfloor b/16\rfloor\) leaves, pair into \(N_{\mathrm{bd}}\) merge gates \(w_{m,t}\in\partial_{\mathrm{in}} D_y^+\) (\(\mathrm{anc}_y=2s_0'>fg_*\)), and merge all \(f\) collectors into twin roots \(u_i^*, u_i^{*\prime}\) (\(w_{\mathrm{anc}}=2fs_0'=\Theta(f^2g_*)\)).
- **\(q=\lfloor\sqrt{fg_*}\rfloor\) bypass branches & prefix pools:** Fan \(u_i^*\) to \(q\) disjoint length-\(2r\) paths \(z_{m,1}\to\cdots\to z_{m,2r}\) feeding bottom blocks \(B_m^{\mathrm{bot}}\) (\(s_0\) terminals/class). From twin \(u_i^{*\prime}\) (unreachable from \(u_i^*\)), run \(q\) length-\(2r\) paths to sibling centers \(c_1,\dots,c_q\); each \(c_m\) holds a depth-\(\lceil\log_2(2r)\rceil\) binary shortcut tree into \(z_{m,1},\dots,z_{m,2r}\) (keeping indegree \(\le2\)) plus a dummy non-terminal tree \(T_m^{\mathrm{dum}}\) of size \(N_{\mathrm{dum}}=4qR_0'\) (\(R_0'=\Theta(b/g_*)\), so \(q N_{\mathrm{dum}}=O(bf)\) and \(|G_i|\le 10bf<32bf\), keeping \(|W_0|\le b^2 f\)). At branch \(m\)'s entry, weaken \(A_v\) by a private prefix pool \(A^{(i,m)}\) ordered before \(A^{(i,0)}\) (\(M_v=\varnothing\), \(q_x=s_0\implies c_v=\Theta(fg_*)\)); inside \(T_m^{\mathrm{dum}}\), weaken by a terminal-free first-ordered pool (\(c_v=0\)). Then \(B_r^+(u_i^*)\) reaches `0` terminals (distance \(>2r>r\)) with \(\sum c_v\le qr\cdot O(fg_*)=O(bf^2g_*)\), and \(B_r^+(c_m)\) hits \(s_0=O(fg_*)\) terminals with \(\sum c_v=O(bfg_*)\), verifying all four `71S (1)` caps globally!
- **Empty-annulus strip:** Since \(D^+(c_m)\subseteq B_{3\log_2 b}^+(c_m)\subset B_{R_j-a_1}^+(c_m)\), \(L_j(c_m)=\varnothing\). Because \(|B_{R_j-a_1}^+(c_m)|\ge N_{\mathrm{dum}}>2qR_0'>|B_{R_j-a_1}^+(u_i^*)|\) (and identically for \(w_{\mathrm{anc}}\)-weight), **every** order triggers \(c_1,\dots,c_q\) before \(u_i^*\), stripping all \(q\) branches uncut and leaving \(M_0(2fs_0')(qs_0)=\Theta(bf^{5/2}g_*^{5/2})\) direct \(T'\Rightarrow T'\) edges (`hybrid[2]`: `8` gates, Cap 3 `(0,(2,2))`, `104 < 424`, `L_0=0`, `32/32` bypass edges). \(\square\)

---

## Loop 3 · Mandatory `TRY 72X.rm2 → 73S.frege`: Unconditional `STOP`

Test [72X Thm 1.2](../seam_72x_nof3_pencil_rigidity_and_dualbch_regime3/SEAM_REPORT.md)'s multidegree-\((2,2,2)\) \(\mathrm{RM}(2,h)\) escape in pure depth-3 \(\mathsf{AC}^0[6]\)-Frege on \(G=H\square K_3\) ([69S Loops 4–6](../seam_69s_dropping_1prime_resmod6_and_unbounded_ep_frege/SEAM_REPORT.md), [70S Loop 3](../seam_70s_past_kappa3_resmod6_and_d6_perm/SEAM_REPORT.md), [71S Thm 3.2](../seam_71s_kappa2_spinerelay_resmod6_and_d6_perm/SEAM_REPORT.md), [72S Loop 3](../seam_72s_d6_perm_closure_and_peeling_pebbling/SEAM_REPORT.md)).

### Theorem 3.1 (`STOP: 72X.rm2 → 73S.frege` — Unconditional)
**Verdict: `STOP` (`STOP: 72X.rm2 → 73S.frege`).** Porting `72X Thm 1.2`'s multidegree-\((2,2,2)\) \(\mathrm{RM}(2,h)\) escape neither pushes pure depth-3 \(\mathsf{AC}^0[6]\)-Frege past \(\Omega_s(n^{3/2}/\sqrt L)\) nor strengthens `69S`/`70S`'s \(\Omega(n)\) Loop-4 grouped-query endpoint separation, at four unconditional walls:
1. *(Direction inversion):* `69S Loop 5` / `71S Thm 3.2` needs a deterministic height-\(t\) replay **upper bound** to prove \(D_F=\Omega_s(\min\{n^{3/2}/\sqrt{w_0 L}, n^2/t^2\})\), whereas `72X Thm 1.2` gives a rank **lower bound** (making replay harder and shrinking \(n^2/t^2\)).
2. *(Insensitivity of the \(t=1\) width-2 barrier):* Even for purely affine endpoints (\(t=1\), zero \(\mathrm{RM}(2,h)\) structure), `71S Thm 3.2(3)` locks pure depth-3 \(\mathsf{AC}^0[6]\)-Frege at \(\Omega_s(n^{3/2}/\sqrt L)\) via the width-2 literal-OR scan \(O((D_F+n)/J_1)\) vs. descent \(O(D_F L J_1/B)\).
3. *(Pair-Variable Chu–Vandermonde Collapse of sparse \(O(n)\)-line multidegree-\((2,2,2)\) endpoints):* On \(3h=\Theta(n)\) vertex-disjoint prisms in distinct Loop-4 groups (\(m=\lfloor h/2\rfloor\)), pure depth-3 \(\mathsf{AC}^0[6]\)-Frege builds
   \[
    E_{\mathrm{rm2}}(X,Y,Z) \;:=\; \bigoplus_{r=1}^m (x_{2r-1}\wedge x_{2r}\wedge y_{2r-1}\wedge y_{2r}\wedge z_{2r-1}\wedge z_{2r}) \tag{10}
   \]
   using \(m\) width-6 negated literal ORs in \(O(n)\) lines. Although \(E_{\mathrm{rm2}}\) breaks `72X Thm 1.2(1)`'s shift factorization (`15/15` nonzero \(x\)-shifts leak 3-party ANF at \(m=2\)) and produces non-Walsh \(\mathrm{RM}(2,2m)\) columns (`7/8` non-Walsh at \(m=3\), rank `8`; `rm2_stop[0]`), setting \(u_r:=x_{2r-1}x_{2r}\sim\mathrm{Bern}(1/4)\) yields for \(D_0=\lceil\sqrt{\frac{m}{2}\ln\frac{2}{\delta_0}}\rceil\), \(D=\min(m,2D_0)\):
   \[
    \operatorname{rank}_{\mathbb F_3}^{\mathrm{NOF}_3}\!\big((-1)^{E_{\mathrm{rm2}}},\delta_0\big) \;\le\; \operatorname{rank}_{\mathbb F_3}\!\big(M_{x\mid(y,z)},\delta_0\big) \;\le\; \sum_{k=0}^D\binom{m}{k} \;=\; 2^{O(\sqrt{m\ln(1/\delta_0)}\log m)}, \tag{11}
   \]
   with per-fiber error \(\le\delta_0\) (`rm2_stop[1]`: at \(m=4,D=2\), rank `11<16`, fiber error `13/256`, global error `253/16777216`). Meanwhile, restricting \(E_{\mathrm{rm2}}\) to \(z=1^{2m}\), \(x_{2r-1}=x_{2r}\), \(y_{2r-1}=y_{2r}\) gives only `69S`/`70S`'s existing \(\Omega(n)\) Loop-4 height (`8x8` Walsh rank `8`, max monochromatic rectangle `8/64`, `36/36` mod-6 affine collapses; `rm2_stop[2]`).
4. *(Veronese-vs.-line-count wall for dense \(\mathrm{RM}(2,h)\)):* Escaping `(11)` via full \(\mathrm{RM}(2,h)\) Veronese rank \(h+\binom{h}{2}=\Theta(h^2)\) (`10` at \(h=4\)) requires \(\Omega(h^2)\) distinct width-6 terms in a depth-2 parity gate. Fitting into \(O(n)\) depth-3 lines caps \(h=O(\sqrt n)\) (`h<=45`, direct-read Loop-4 height \(3h=135\ll n\) at \(n=1024\); `rm2_stop[3]`), strictly weaker than `70S`'s \(\Omega(n)\), while \(h=\Theta(n)\) forces \(\Omega(n^2)\) lines (above \(n^{3/2}/\sqrt L\)).

*Proof.* **(1)–(2)** Direct from `69S Loop 5`, `71S Thm 3.2(3)`. **(3)** Fix \((y,z)\), put \(S(y,z)=\{r:y_{2r-1}y_{2r}z_{2r-1}z_{2r}=1\}\) (\(w=|S|\le m\)), \(a=\max(0,\lfloor w/4\rfloor-D_0)\). Under uniform \(x\), \(N=\sum_{r\in S}u_r\sim\mathrm{Bin}(w,1/4)\) obeys \(\Pr_x[N\notin[a,a+D]]\le2e^{-2D_0^2/w}\le\delta_0\) by Hoeffding; unit-triangular Chu–Vandermonde \(V(a)_{j,k}=\binom{a+j}{k}\) yields \(c_0,\dots,c_D\in\mathbb F_3\) matching \((-1)^n\) on \([a,a+D]\), expanding \(\binom{N}{k}\) into `(11)`. **(4)** \(O(n)\) width-6 terms support \(O(n)\) pairs \(x_i x_j\), capping \(h=O(\sqrt n)\) for dense Veronese rank \(\Theta(h^2)\). \(\square\)

---

## Finite audit and reproduction

```sh
p=rhofloor/sketches/blueprints/seam_73s_alld_perm_and_hybrid_peeling_resmod6/probe_seam73s.py
taskset -c 5 python3 -B "$p"
taskset -c 5 python3 -O -W error -B "$p"
taskset -c 5 ./tools/mutate "$p" --data-checks --check-opt
taskset -c 5 ./tools/mutate "$p" --seed 73 --limit 8 --check-opt
```

**Core 5 verification ([probe_seam73s.py](probe_seam73s.py), `20,019 B` (`19.55 KiB`), `0.084 s`, `0` `assert`s, `0` floats):**
- **Parity (`python3 -B` vs `python3 -O -W error -B`):** byte-identical `317 B` stdout, empty stderr (`probe` SHA-256 `04f619bae9653efeb249c74d572ec0800e9b961d51a7add6e49827db824c1ec3`, `stdout` SHA-256 `e9354bd83b7c3681fd485e169a98ec644e34678b035efe0a9e79d236da0b0806`).
- **Targeted data-checks (`--data-checks --check-opt`):** `11/11` (`100%`) `TARGETED` in both normal and `-O` modes (`perm_alld`: `4/4`, `hybrid`: `3/3`, `rm2_stop`: `4/4`).
- **AST mutations (`--seed 73 --limit 8 --check-opt`):** `8/8` (`100%`) `KILLED_EXC` in both normal and `-O` modes (`0` survived out of `8` sampled from `1,809` candidates).
- **Witness stdout:**
  - `perm_alld (((4, 6), 1), (69, 57, 42, 105, 8), (5, 2, 56, 21, 0), (935, 425, 0, 300, 125, 5))`
  - `hybrid ((4, 16, 4, 20, 9), (1, 2, 36, 30), (8, 0, (2, 2), 104, 424, 32))`
  - `rm2_stop ((15, 8, 7, 8), (Fraction(1, 64), Fraction(13, 256), Fraction(253, 16777216)), (8, 8, 36), (10, 45, 135, Fraction(536870912, 5)))`
  - `targeted 11`
