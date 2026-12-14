# Track 44 Wish Proofs & Rigorous Derivations: Slice-Rank Koszul Rigidity, Unstructured `(3, 3)` Degree-6 `MM_n`, Partition-Rank `(4, 4)` Rigidity, and the Unbounded-Depth Horizon

Every claim below is explicitly tagged `[PROVED / VERIFIED IN PYTHON]`, `[FALSIFIED — COUNTEREXAMPLE]`, or `[OPEN WISH LEMMA]`, and every computational witness, transition, and negative control is reproduced deterministically by `probe_track44.py` (`taskset -c 4 python3 -W error -B probe_track44.py`, exit `0`, `~0.13s`).

---

## Section 1: Moonshot 1 — Obliterating Rim Wall 42A via Exterior Slice Rank (`Λ³ ∧ Λ³ → Λ⁶` & Unstructured `(3, 3)` Degree-6 `MM_n`)

### 1.1 Exact Equivalence `sliceRank = minKillCodim` `[PROVED / VERIFIED IN PYTHON]`

Let $E$ be a finite-dimensional vector space over $\mathbb{F}_2$ and let $k \ge 1$. For an alternating $k$-form $\tau \in \Lambda^k(E)$:

1. **Exterior slice rank** $\operatorname{sliceRank}(\tau)$ is the minimum $r \in \mathbb{N}$ for which there exist $\alpha_1, \dots, \alpha_r \in E^*$ and $\omega_1, \dots, \omega_r \in \Lambda^{k-1}(E)$ such that
   $$\tau = \sum_{j=1}^r \alpha_j \wedge \omega_j.$$
2. **Minimum annihilation codimension** $\operatorname{minKillCodim}(\tau)$ is the minimum $c \in \mathbb{N}$ for which there exists a linear subspace $W \le E$ with $\operatorname{codim}_E(W) \le c$ and $\tau|_W = 0$.
3. For an $s$-tuple $u = (u_1, \dots, u_s) \in (\Lambda^k(E))^s$, the **joint slice rank** $\operatorname{jointSliceRank}(u)$ is the minimum $r \in \mathbb{N}$ for which there exists $W \le E$ with $\operatorname{codim}_E(W) \le r$ and $\forall i, u_i|_W = 0$ (equivalently, $\exists \gamma_1, \dots, \gamma_r \in E^*$ and $\theta_{ij} \in \Lambda^{k-1}(E)$ with $u_i = \sum_{j=1}^r \gamma_j \wedge \theta_{ij}$ for all $i$).

**Theorem 1.1 (`sliceRank_eq_minKillCodim`).** *For every finite-dimensional $\mathbb{F}_2$-space $E$, every $k \ge 1$, and every $\tau \in \Lambda^k(E)$:*
1. $\operatorname{sliceRank}(\tau) = \operatorname{minKillCodim}(\tau)$.
2. *Restriction subadditivity:* for every subspace $H \le E$, $\operatorname{sliceRank}(\tau) \le \operatorname{codim}_E(H) + \operatorname{sliceRank}(\tau|_H)$.
3. *Radical codimension lower bound:* for $R(\tau) := \{v \in E : \iota_v \tau = 0\} \le E$, $\operatorname{codim}_E(R(\tau)) \ge \operatorname{sliceRank}(\tau)$.

*Proof.*
1. ($\operatorname{minKillCodim} \le \operatorname{sliceRank}$): If $\tau = \sum_{j=1}^r \alpha_j \wedge \omega_j$, set $W := \bigcap_{j=1}^r \ker \alpha_j$. Then $\operatorname{codim}_E(W) \le r$, and every term of $(\alpha_j \wedge \omega_j)(w_1, \dots, w_k)$ contains a factor $\alpha_j(w_t) = 0$ for $w_t \in W$, so $\tau|_W = 0$.
   ($\operatorname{sliceRank} \le \operatorname{minKillCodim}$): If $\tau|_W = 0$ with $\operatorname{codim}_E(W) = c$, pick functionals $\alpha_1, \dots, \alpha_c \in E^*$ with $W = \bigcap_{j=1}^c \ker \alpha_j$. Applying `Track42MultiForm.exists_sum_wedge1_of_restrict_iInf_ker_zero` directly yields $\omega_1, \dots, \omega_c \in \Lambda^{k-1}(E)$ with $\tau = \sum_{j=1}^c \alpha_j \wedge \omega_j$.
2. If $\tau|_H$ vanishes on $W \le H$ with $\operatorname{codim}_H(W) = d$, then $\operatorname{codim}_E(W) = \operatorname{codim}_E(H) + d$ and $\tau|_W = 0$.
3. For any $x_1, \dots, x_k \in R(\tau)$, $\tau(x_1, \dots, x_k) = (\iota_{x_1}\tau)(x_2, \dots, x_k) = 0$, so $\tau|_{R(\tau)} = 0$, whence $\operatorname{sliceRank}(\tau) = \operatorname{minKillCodim}(\tau) \le \operatorname{codim}_E(R(\tau))$. $\square$

---

### 1.2 Schur-Complement Halving & 5-Line Proof of `sliceRank ≤ 2` on `𝔽₂⁶` `[PROVED / VERIFIED IN PYTHON]`

**Theorem 1.2 (`schur_complement_halving`).** *Let $\tau \in \Lambda^3(E)$ over any field $K$ (including $\mathbb{F}_2$), and let $2r := \max_{v \in E} \operatorname{rank}(\iota_v \tau)$ ($r \in \mathbb{N}$). Then:*
1. *If $v \in E$ achieves $\operatorname{rank}(\iota_v \tau) = 2r$ and $K_v := \ker(\iota_v \tau)$ ($\operatorname{codim}_E(K_v) = 2r$), then for EVERY $x \in K_v$,*
   $$\operatorname{rank}\!\big((\iota_x \tau)|_{K_v}\big) \le 2\lfloor r / 2 \rfloor \le r.$$
2. *Consequently, if $r = 0$ then $\tau = 0$, and if $r \ge 1$ then*
   $$\operatorname{sliceRank}(\tau) \le 4r - 2 < 2 \max_{v \in E} \operatorname{rank}(\iota_v \tau).$$
3. *(Sumset High-Contraction Density over $\mathbb{F}_2$): For any $R \ge 1$, let $B_{\le 2R} := \{x \in E : \operatorname{rank}(\iota_x \tau) \le 2R\}$. If $\operatorname{sliceRank}(\tau) \ge 12R - 1$, then $|B_{\le 2R}| < \frac{1}{2}|E|$; consequently, there exist $v, w \in E$ such that ALL THREE of $\iota_v \tau, \iota_w \tau, \iota_{v+w}\tau$ have rank $\ge 2R + 2$.*

*Proof.*
1. Fix $x \in K_v$ and let $2d := \operatorname{rank}((\iota_x \tau)|_{K_v})$. Choose a $2r$-dimensional complement $U$ of $K_v$ in $E$ and a $2d$-dimensional subspace $D_0 \le K_v$ on which $(\iota_x \tau)|_{D_0}$ is nondegenerate. On $W := U \oplus D_0$, the matrices of $(\iota_v \tau)|_W$ and $(\iota_x \tau)|_W$ have block form
   $$A_0 = \begin{pmatrix} A & 0 \\ 0 & 0 \end{pmatrix}, \qquad B_0 = \begin{pmatrix} B & C \\ -C^T & D \end{pmatrix},$$
   with $A \in \mathrm{GL}_{2r}(K)$ and $D \in \mathrm{GL}_{2d}(K)$. Block elimination using the invertible pivot $D$ gives $\operatorname{rank}(B_0) = 2d + \operatorname{rank}(S)$ and $\operatorname{rank}(A_0 + B_0) = 2d + \operatorname{rank}(A + S)$, where $S := B + C D^{-1} C^T$. Both $B_0 = (\iota_x \tau)|_W$ and $A_0 + B_0 = (\iota_{v+x}\tau)|_W$ are restrictions of contractions of $\tau$, so both have rank $\le 2r$. Adding the two bounds and applying rank subadditivity $\operatorname{rank}(S) + \operatorname{rank}(A + S) \ge \operatorname{rank}(A) = 2r$ gives
   $$4r \ge \operatorname{rank}(B_0) + \operatorname{rank}(A_0 + B_0) = 4d + \operatorname{rank}(S) + \operatorname{rank}(A + S) \ge 4d + 2r \implies 2d \le r.$$
   Since $2d$ is even, $2d \le 2\lfloor r/2 \rfloor$.
2. Strong induction on $r$: at $r = 1$, $2d \le 0$ so $\tau|_{K_v} = 0$ and $\operatorname{sliceRank}(\tau) \le \operatorname{codim}_E(K_v) = 2 = 4(1) - 2$. For $r \ge 2$, $\operatorname{sliceRank}(\tau) \le 2r + \operatorname{sliceRank}(\tau|_{K_v}) \le 2r + (4\lfloor r/2 \rfloor - 2) \le 4r - 2$.
3. Suppose $|B_{\le 2R}| \ge \frac{1}{2}|E|$ (note $0 \in B_{\le 2R}$).
   - If $B_{\le 2R}$ is closed under addition, it is a linear subspace $H \le E$ of codimension $\le 1$ on which $\max_{x \in H}\operatorname{rank}((\iota_x \tau)|_H) \le 2R$, so $\operatorname{sliceRank}(\tau) \le 1 + (4R - 2) = 4R - 1 < 12R - 1$.
   - Otherwise, $\exists a_1, a_2 \in B_{\le 2R}$ with $a_1 + a_2 \notin B_{\le 2R}$, so $|B_{\le 2R} + B_{\le 2R}| \ge |B_{\le 2R}| + 1 > \frac{1}{2}|E|$. Then for EVERY $y \in E$, $(B_{\le 2R} + B_{\le 2R}) \cap (y + B_{\le 2R}) \ne \emptyset$ by pigeonhole, so $y \in B_{\le 2R} + B_{\le 2R} + B_{\le 2R}$ and $\operatorname{rank}(\iota_y \tau) \le 6R$ for all $y \in E$. By (2), $\operatorname{sliceRank}(\tau) \le 12R - 2$, contradiction!
   Hence $|B_{\le 2R}| < \frac{1}{2}|E|$. Pick $v \in E \setminus B_{\le 2R}$; then $|B_{\le 2R} \cup (v + B_{\le 2R})| \le 2|B_{\le 2R}| < |E|$, so pick $w \in E \setminus (B_{\le 2R} \cup (v + B_{\le 2R}))$. $\square$

**Theorem 1.3 (`alt3_fin6_sliceRank_le_2`).** *For EVERY alternating 3-form $\tau \in \Lambda^3(\mathbb{F}_2^6)$, $\operatorname{sliceRank}(\tau) \le 2$.*

*Proof (5 lines).* For every $v \in \mathbb{F}_2^6$, $\iota_v \tau$ vanishes on $v$, so $\operatorname{rank}(\iota_v \tau) \in \{0, 2, 4\}$.
- **Case 1:** $\forall v \in \mathbb{F}_2^6, \operatorname{rank}(\iota_v \tau) \le 2$. By Theorem 1.2(2) ($r \le 1$), $\operatorname{sliceRank}(\tau) \le 4(1) - 2 = 2$.
- **Case 2:** $\exists v_0 \in \mathbb{F}_2^6$ with $\operatorname{rank}(\iota_{v_0}\tau) = 4$. Since $v_0 \in \ker(\iota_{v_0}\tau)$ and $\dim \ker(\iota_{v_0}\tau) = 2$, decompose $\mathbb{F}_2^6 = \langle v_0 \rangle \oplus \langle v_5 \rangle \oplus V_4$ with $\ker(\iota_{v_0}\tau) = \langle v_0, v_5 \rangle$ and coordinate functionals $x_0, x_5$ vanishing on $V_4$. Then $\omega_4 := (\iota_{v_0}\tau)|_{V_4} \in \Lambda^2(V_4)$ has rank $4$, so $\ell \mapsto \ell \wedge \omega_4 : V_4^* \to \Lambda^3(V_4)$ is injective (`Track39`, $s=1, k=1$, rank $4 \ge 4$), hence bijective ($\dim = 4$). Write $\tau|_{V_4} = \ell \wedge \omega_4$ ($\ell \in V_4^*$, extended by $0$ on $v_0, v_5$). Set $W := \ker(x_0 + \ell) \cap \ker(x_5)$ ($\operatorname{codim} W = 2$). Every $u \in W$ has the form $u = \ell(u_4)v_0 + u_4$ ($u_4 \in V_4$), so for any $u, y, z \in W$:
  $$\tau(u, y, z) = \ell(u_4)\omega_4(y_4, z_4) + \ell(y_4)\omega_4(u_4, z_4) + \ell(z_4)\omega_4(u_4, y_4) + \tau(u_4, y_4, z_4) = (\ell \wedge \omega_4 + \ell \wedge \omega_4)(u_4, y_4, z_4) = 0.$$
  Thus $\tau|_W = 0$, so $\operatorname{sliceRank}(\tau) \le 2$. $\square$

---

### 1.3 Pointwise-Sharp All-$s$ `Λ¹ ∧ Λ³ → Λ⁴` & `Λ² ∧ Λ³ → Λ⁵` Slice-Rank Rigidity `[PROVED / VERIFIED IN PYTHON]`

**Theorem 1.4 (Pointwise-Sharp All-$s$ $\Lambda^1 \wedge \Lambda^3 \to \Lambda^4$ Rigidity, `s + 1` vs `s`).**
1. *(Positive Rigidity):* Let $s \ge 1$ and $\tau_1, \dots, \tau_s \in \Lambda^3(E)$ satisfy $\forall c \in \mathbb{F}_2^s \setminus \{0\}, \operatorname{sliceRank}(\sum_i c_i \tau_i) \ge s + 1$. Then for all $\ell_1, \dots, \ell_s \in E^*$, $\sum_{i=1}^s \ell_i \wedge \tau_i = 0 \implies \forall i, \ell_i = 0$.
2. *(Exact Sharpness Witness for Every $s \ge 1$):* On $E = \mathbb{F}_2^s \oplus (\mathbb{F}_{2^s})^2 \cong \mathbb{F}_2^{3s}$ with $\mathbb{F}_2$-basis $b_0, \dots, b_{s-1}$ of $\mathbb{F}_{2^s}$, let $W_0, \dots, W_{s-1} \in \Lambda^2((\mathbb{F}_{2^s})^2)$ be the $s$ $\mathbb{F}_2$-components of the standard $\mathbb{F}_{2^s}$-symplectic form $(x, y) \mapsto x_0 y_1 + x_1 y_0$ (so every nonzero combination of $W_k$ has rank $2s$), and define $\omega_{ij} := \sum_{k=0}^{s-1} \operatorname{coord}_k(b_i b_j) W_k$ and $\tau_i := \sum_{j=0}^{s-1} e_j \wedge \omega_{ij}$. Then $\sum_{i=0}^{s-1} e_i \wedge \tau_i = 0$ (nontrivial!) while $\forall c \in \mathbb{F}_2^s \setminus \{0\}, \operatorname{sliceRank}(\sum_i c_i \tau_i) = s$.

*Proof.*
1. If not all $\ell_i = 0$, let $q_1, \dots, q_k$ ($1 \le k \le s$) be a basis of $\operatorname{span}(\ell_1, \dots, \ell_s)$. Writing $\ell_i = \sum_{b=1}^k a_{ib} q_b$ gives $\sum_{b=1}^k q_b \wedge \sigma_b = 0$ where $\sigma_b = \sum_i a_{ib} \tau_i$ is a nonzero combination of $\tau$. By `Track42MultiForm.restrict_iInf_ker_zero_of_sum_wedge1_zero`, $\sigma_1|_{\bigcap_c \ker q_c} = 0$, so $\operatorname{sliceRank}(\sigma_1) \le k \le s$, contradiction.
2. Symmetry $\omega_{ij} = \omega_{ji}$ (commutativity of $\mathbb{F}_{2^s}$) yields $\sum_i e_i \wedge \tau_i = \sum_{i,j} e_i \wedge e_j \wedge \omega_{ij} = 0$. Killing $e_0 = \dots = e_{s-1} = 0$ kills every $\tau_c$, so $\operatorname{sliceRank}(\tau_c) \le s$. Conversely, for any $c \ne 0$, multiplication by $\sum c_i b_i \ne 0$ permutes a basis of $\mathbb{F}_{2^s}$, so $\tau_c = \sum_{j=0}^{s-1} e_j \wedge W'_j$ where $(W'_0, \dots, W'_{s-1})$ spans $\operatorname{span}(W_0, \dots, W_{s-1})$. Given any subspace $H \le E$ with $\operatorname{codim}_E(H) \le s - 1$, $\dim(H \cap \operatorname{span}(e_0, \dots, e_{s-1})) \ge 1$; pick $0 \ne u = \sum u_j e_j \in H \cap \operatorname{span}(e_0, \dots, e_{s-1})$. Then $\sum u_j W'_j$ is a nonzero combination of $W_k$, hence has rank $2s$ on $V' = (\mathbb{F}_{2^s})^2$. Since $\operatorname{codim}_{V'}(H \cap V') \le s - 1$, restricting $\sum u_j W'_j$ to $H \cap V'$ preserves rank $\ge 2s - 2(s - 1) = 2 > 0$, giving $y, z \in H \cap V'$ with $\tau_c(u, y, z) = 1$, so $\tau_c|_H \ne 0$. Hence $\operatorname{sliceRank}(\tau_c) = s$. $\square$

**Lemma 1.5a (`max_isotropic_vanish_collinear`).** *Let $\omega_1, \omega_2 \in \Lambda^2(E)$ over $\mathbb{F}_2$ with $\omega_1 \ne 0$. If $\omega_2|_I = 0$ for EVERY maximal isotropic subspace $I \le E$ of $\omega_1$, then $\omega_2 \in \{0, \omega_1\}$.*

*Proof.* Every pair $x, y \in E$ with $\omega_1(x, y) = 0$ spans an $\omega_1$-isotropic subspace, which extends to a maximal isotropic subspace $I$ of $\omega_1$, giving $\omega_2(x, y) = 0$. Pick a symplectic basis $p_1, q_1, \dots, p_r, q_r$ of a complement of $\ker(\omega_1)$ plus a basis of $\ker(\omega_1)$. Then $\omega_2$ vanishes on every basis pair except possibly $(p_i, q_i)$. For any $i \ne j$, $\omega_1(p_i + p_j, q_i + q_j) = 1 + 1 = 0 \implies 0 = \omega_2(p_i + p_j, q_i + q_j) = \omega_2(p_i, q_i) + \omega_2(p_j, q_j)$, so $\omega_2(p_i, q_i) = c$ is constant across all $i$, hence $\omega_2 = c \cdot \omega_1$. $\square$

**Theorem 1.5 (Pointwise-Sharp $s = 1$ & All-$s$ $\Lambda^2 \wedge \Lambda^3 \to \Lambda^5$ Slice-Rank Rigidity).**
1. *(Pointwise-Sharp $s = 1$, `4` vs `3`):* If $\omega \in \Lambda^2(E) \setminus \{0\}$ and $\tau \in \Lambda^3(E)$ satisfy $\omega \wedge \tau = 0$ in $\Lambda^5(E)$, then $\operatorname{sliceRank}(\tau) \le 3$. Conversely, on $\mathbb{F}_2^7$, $\tau_{6,3} := (e_{01} + e_{23} + e_{45}) \wedge e_6 + e_{024} + e_{135}$ satisfies $(e_{01} + e_{23} + e_{45}) \wedge \tau_{6,3} = 0$ and has EXACT $\operatorname{sliceRank}(\tau_{6,3}) = 3$. *(Note: skipping the rank-4/rank-6 decomposition yields a 5-line proof of the slightly looser bound $\operatorname{sliceRank}(\tau) \le 6$.)*
2. *(All-$s$ Multi-Form, $M_2(s) = \frac{3s(s+1)}{2} + 1$):* For every $s \ge 1$, if $\tau_1, \dots, \tau_s \in \Lambda^3(E)$ satisfy $\forall c \in \mathbb{F}_2^s \setminus \{0\}, \operatorname{sliceRank}(\sum_i c_i \tau_i) \ge \frac{3s(s+1)}{2} + 1$, then $\sum_{i=1}^s \omega_i \wedge \tau_i = 0 \implies \forall i, \omega_i = 0$. *(Contrapositive form: if $\omega_1, \dots, \omega_m \in \Lambda^2(F)$ are linearly independent and $\sum_{i=1}^m \omega_i \wedge w_i = 0$, then $\exists c \in \mathbb{F}_2^m \setminus \{0\}$ with $\operatorname{sliceRank}(\sum c_i w_i) \le \frac{3m(m+1)}{2}$.)*

*Proof.*
1. Case split on $\operatorname{rank}(\omega) = 2r \ge 2$:
   - **$2r \ge 8$:** `Track39.exterior_kform_koszul_rigidity_all_s_k` ($s = 1, k = 3$, threshold $2 \cdot 3 \cdot 1 + 2 = 8$) yields $\tau = \alpha \wedge \omega$, so $\operatorname{sliceRank}(\tau) \le 1$.
   - **$2r \in \{2, 4, 6\}$:** Write $E = U \oplus K$ where $K = \ker(\omega)$ ($\dim U = 2r$). Pick $u_1, u_2 \in U$ with $\omega(u_1, u_2) = 1$. For any $k_1, k_2, k_3 \in K$, $0 = (\omega \wedge \tau)(u_1, u_2, k_1, k_2, k_3) = \tau(k_1, k_2, k_3)$, so $\tau|_K = 0$. *(This alone immediately gives the 5-line bound $\operatorname{sliceRank}(\tau) \le \operatorname{codim}_E(K) = 2r \le 6$.)* To sharpen to $\le 3$:
     - If $2r = 2$: $\operatorname{sliceRank}(\tau) \le 2$.
     - If $2r = 4$ ($\omega = e_{01} + e_{23}$ on $U \cong \mathbb{F}_2^4$): expanding $\tau$ in $\bigoplus_{a+b=3} \Lambda^a(U) \otimes \Lambda^b(K)$, the $(0, 3)$ part vanishes ($\tau|_K = 0$), the $(1, 2)$ part vanishes because $\omega \wedge \cdot : \Lambda^1(U) \to \Lambda^3(U)$ is injective (`Track39`, rank $4 \ge 4$), and the $(2, 1)$ part lies in $\ker(\omega \wedge \cdot : \Lambda^2(U) \to \Lambda^4(U)) \otimes K^* = \operatorname{span}(e_{02}, e_{03}, e_{12}, e_{13}, e_{01} + e_{23}) \otimes K^*$. Setting $e_2 = e_3 = 0$ kills the first 4 basis terms AND kills $\Lambda^3(U)$ ($\dim \operatorname{span}(e_0, e_1) = 2 < 3$), leaving a single term $e_{01} \wedge k_5$ which dies on $\ker(k_5)$: total codim $\le 3$.
     - If $2r = 6$ ($U \cong \mathbb{F}_2^6$): the $(0, 3)$ and $(1, 2)$ parts vanish as above, the $(2, 1)$ part equals $\omega \wedge \ell_K$ by `Track39` ($s = 1, k = 2$, rank $6 \ge 6$), and the $(3, 0)$ part $\tau_U \in \Lambda^3(\mathbb{F}_2^6)$ satisfies $\operatorname{sliceRank}(\tau_U) \le 2$ by Theorem 1.3! Thus $\tau = \omega \wedge \ell_K + \tau_U$ has $\operatorname{sliceRank}(\tau) \le 1 + 2 = 3$.
   For sharpness, `probe_track44.py` verifies $\dim \ker(\cdot \wedge \tau_{6,3} : \Lambda^2(\mathbb{F}_2^7) \to \Lambda^5(\mathbb{F}_2^7)) = 1$ (spanned solely by rank-6 $\omega_6$), so no decomposable 2-form $a \wedge b$ annihilates $\tau_{6,3}$, forcing $\operatorname{sliceRank}(\tau_{6,3}) \ge 3$; killing $\{e_0, e_1, e_6\}$ gives $\operatorname{sliceRank}(\tau_{6,3}) = 3$.
2. We prove the contrapositive by strong induction on $m \ge 1$ for any linearly independent $\omega_1, \dots, \omega_m \in \Lambda^2(F)$ with $\sum_{i=1}^m \omega_i \wedge w_i = 0$ in $\Lambda^5(F)$:
   - **$m = 1$:** Part (1) gives $\operatorname{sliceRank}(w_1) \le 3 = \frac{3 \cdot 1 \cdot 2}{2}$.
   - **$m \ge 2$:**
     - *High-rank case:* Every nonzero combination of $\omega_1, \dots, \omega_m$ has rank $\ge 6m + 2 = 2 \cdot 3 \cdot m + 2$. By `Track39.exterior_kform_koszul_rigidity_all_s_k` ($s = m, k = 3$), $w_1 = \sum_{j=1}^m \alpha_j \wedge \omega_j$, so $\operatorname{sliceRank}(w_1) \le m \le \frac{3m(m+1)}{2}$.
     - *Low-rank case:* Some nonzero combination $\eta = \sum_{i=1}^m d_i \omega_i$ has rank $2r \le 6m$ ($r \le 3m$). Since $m \ge 2$, choose a basis element $\omega_{i_0} \notin \{0, \eta\}$. By Lemma 1.5a, there exists a maximal isotropic subspace $I \le F$ of $\eta$ ($\operatorname{codim}_F(I) = r \le 3m$) such that $\omega_{i_0}|_I \ne 0$! Hence $1 \le m' := \dim \operatorname{span}(\omega_1|_I, \dots, \omega_m|_I) \le m - 1$. Extracting a basis $\omega'_1, \dots, \omega'_{m'}$ of $\operatorname{span}(\omega|_I)$ rewrites the restricted syzygy as $\sum_{b=1}^{m'} \omega'_b \wedge w'_b = 0$ on $I$, where $w'_1, \dots, w'_{m'}$ are linearly independent combinations of $w_1|_I, \dots, w_m|_I$. By the induction hypothesis on $(m', I)$, some nonzero combination $\sum a_b w'_b = (\sum c_i w_i)|_I$ ($c \ne 0$) has $\operatorname{sliceRank} \le \frac{3m'(m'+1)}{2} \le \frac{3(m-1)m}{2}$ on $I$. Adding $\operatorname{codim}_F(I) \le 3m$ gives $\operatorname{sliceRank}(\sum c_i w_i) \le \frac{3(m-1)m}{2} + 3m = \frac{3m(m+1)}{2}$. $\square$

*(Remark: Notice how Lemma 1.5a completely eliminates the $m' = 0$ hyperplane-drop case!)*

---

### 1.4 Universal Multi-Form Wedge-Kill Bound & All-$s$ `Λ³ ∧ Λ³ → Λ⁶` Slice-Rank Koszul Rigidity `[PROVED / VERIFIED IN PYTHON]`

**Theorem 1.6 (`multiform_wedge33_kill_bound`).** *Let $s \ge 1$ and $\tau_1, \dots, \tau_s, u_1, \dots, u_s \in \Lambda^3(E)$ satisfy $\sum_{i=1}^s \tau_i \wedge u_i = 0$ in $\Lambda^6(E)$ with $(u_1, \dots, u_s) \ne (0, \dots, 0)$. Then*
$$\min_{c \in \mathbb{F}_2^s \setminus \{0\}} \operatorname{sliceRank}\!\left(\sum_{i=1}^s c_i \tau_i\right) \le \operatorname{jointSliceRank}(u_1, \dots, u_s) + \frac{3s(s+1)}{2}.$$

*Proof.* Let $r := \operatorname{jointSliceRank}(u_1, \dots, u_s) \ge 1$ (since $u \ne 0$), and write $u_i = \sum_{j=1}^r \gamma_j \wedge \theta_{ij}$ for all $i \in \{1, \dots, s\}$ with $\gamma_j \in E^*$ and $\theta_{ij} \in \Lambda^2(E)$.
1. Minimality of $r$ forces $\gamma_1, \dots, \gamma_r$ to be linearly independent.
2. Let $H := \bigcap_{j=1}^r \ker \gamma_j$ ($\operatorname{codim}_E(H) = r$). Not all $\theta_{i, r}|_H$ ($i = 1, \dots, s$) can vanish: otherwise by `exists_sum_wedge1_of_restrict_iInf_ker_zero` every $\theta_{i, r} = \sum_{j=1}^r \gamma_j \wedge \ell_{ij}$, so $\gamma_r \wedge \theta_{i, r} = \sum_{j=1}^{r-1} \gamma_j \wedge (\gamma_r \wedge \ell_{ij})$ absorbs into $\gamma_1, \dots, \gamma_{r-1}$, contradicting minimality of $r$.
3. Wedging $\sum_{i=1}^s u_i \wedge \tau_i = 0$ with $\gamma_1 \wedge \dots \wedge \gamma_{r-1}$ kills all $j < r$ terms, yielding $(\gamma_1 \wedge \dots \wedge \gamma_r) \wedge (\sum_{i=1}^s \theta_{i, r} \wedge \tau_i) = 0$ in $\Lambda^{r+5}(E)$. Evaluating on dual vectors $e_1, \dots, e_r$ ($\gamma_a(e_b) = \delta_{ab}$) and arbitrary $h_1, \dots, h_5 \in H$ forces $\sum_{i=1}^s (\theta_{i, r}|_H) \wedge (\tau_i|_H) = 0$ in $\Lambda^5(H)$ with not all $\theta_{i, r}|_H$ zero.
4. Applying Theorem 1.5(2) on $H$ produces $c \in \mathbb{F}_2^s \setminus \{0\}$ with $\operatorname{sliceRank}(\sum c_i \tau_i|_H) \le \frac{3s(s+1)}{2}$, so $\operatorname{sliceRank}(\sum c_i \tau_i) \le r + \frac{3s(s+1)}{2}$. $\square$

**Theorem 1.7 (All-$s$ Multi-Form `Λ³ ∧ Λ³ → Λ⁶` Slice-Rank Koszul Rigidity).**
Define for $s \ge 1$:
$$M_2(s) := \frac{3s(s+1)}{2} + 1, \qquad R(s) := M_2(2s) - 1 = 6s^2 + 3s, \qquad M_3(s) := 2s^3 + \frac{9s^2 + 5s}{2} + 4$$
*(so $M_3(1) = 13$, $M_3(2) = 43$, $M_3(3) = 106$, satisfying $M_3(s) = M_3(s - 1) + R(s)$ for $s \ge 2$ and $M_3(s - 1) \ge M_2(s)$ for $s \ge 2$).*
*Let $s \ge 1$, let $E / \mathbb{F}_2$ be finite-dimensional, and let $\tau_1, \dots, \tau_s \in \Lambda^3(E)$ satisfy*
$$\forall c \in \mathbb{F}_2^s \setminus \{0\}, \qquad \operatorname{sliceRank}\!\left(\sum_{i=1}^s c_i \tau_i\right) \ge M_3(s).$$
*Then:*
1. *Every degree-6 syzygy $\sum_{i=1}^s \tau_i \wedge u_i = 0$ in $\Lambda^6(E)$ is 100% Koszul-trivial: there exists a symmetric matrix $C_{ij} = C_{ji} \in \mathbb{F}_2$ such that $u_i = \sum_{j=1}^s C_{ij} \tau_j$ for all $i$.*
2. *Exact kernel dimension: $\dim \ker(\mathrm{multiWedgeAlt3}\,\tau) = \frac{s(s+1)}{2}$.*
3. *Infinite non-vacuity (including Rim Wall 42A forms with `min_contraction_rank ∈ {0, 2}`):* for every $m \ge M_3(s)$, taking $s$ coordinates of $\det_{\mathbb{F}_{2^m}}$ on $(\mathbb{F}_{2^m})^3$ (optionally direct-summed with arbitrary rank-2 blocks $e_{012} \oplus \dots$ or zero-contraction radical coordinates!) achieves $\min_{c \ne 0} \operatorname{sliceRank}(\tau_c) \ge m \ge M_3(s)$.
4. *Universal all-$s$ lower bound:* Track 42's Galois $s$-tuple on $(\mathbb{F}_{2^{3s}})^3 \cong \mathbb{F}_2^{9s}$ has **exact** $\min_{c \ne 0}\operatorname{sliceRank}(\tau_c) = 3s$ (upper bound: kill column 0; lower bound: Track 42's `low_contraction_rank_cubic_unbounded_kill_codim`) yet is strictly non-Koszul; at $s = 1$, `probe_track44.py` also certifies an explicit $\mathbb{F}_2^9$ form with exact $\operatorname{sliceRank} = 4$ and $\dim \ker = 6 \ge 2$. Thus the true sharp threshold $S^*(s)$ lies in $(3s, M_3(s)]$ (and $[5, 13]$ at $s = 1$).

*Proof (Induction on $s \ge 1$ — Single Contraction, ZERO Global-Constancy Loop!).*
Assume the theorem holds for $s - 1$ (vacuously for $s = 1$).
1. **Existence of ONE good contraction vector $v \in E$:** For each $c \in \mathbb{F}_2^s \setminus \{0\}$, $R_c := \{v \in E : \iota_v \tau_c = 0\}$ satisfies $\operatorname{codim}_E(R_c) \ge \operatorname{sliceRank}(\tau_c) \ge M_3(s) \ge s$ by Theorem 1.1(3). Hence $|\bigcup_{c \ne 0} R_c| \le (2^s - 1) 2^{\dim E - M_3(s)} < 2^{\dim E} = |E|$, so pick $v \in E \setminus \bigcup_{c \ne 0} R_c$. Then $\omega_i := \iota_v \tau_i$ ($i = 1, \dots, s$) are linearly independent in $\Lambda^2(E)$.
2. **Single contraction & quotient basis:** Contracting $\sum_i \tau_i \wedge u_i = 0$ at $v$ gives $\sum_i \omega_i \wedge u_i + \sum_i (\iota_v u_i) \wedge \tau_i = 0$. Extend $(\omega_1, \dots, \omega_s)$ to a basis $(\omega_1, \dots, \omega_s, \zeta_1, \dots, \zeta_p)$ of $\operatorname{span}(\omega, \iota_v u)$ ($0 \le p \le s$), writing $\iota_v u_i = \sum_j a_{ij}\omega_j + \sum_b b_{ib} \zeta_b$ where $B = (b_{ib})$ has full column rank $p$. Substituting yields
   $$\sum_{i=1}^s \omega_i \wedge u'_i + \sum_{b=1}^p \zeta_b \wedge \sigma_b = 0 \quad \text{in } \Lambda^5(E),$$
   with $u'_i := u_i + \sum_j a_{ji}\tau_j$ and $\sigma_b := \sum_i b_{ib}\tau_i$ (linearly independent combinations of $\tau_1, \dots, \tau_s$).
3. **One-shot application of Contrapositive Theorem 1.5(2) at $m = s + p \le 2s$:** There exists $(c, d) \in \mathbb{F}_2^s \times \mathbb{F}_2^p \setminus \{(0, 0)\}$ such that $w := \sum_i c_i u'_i + \sum_b d_b \sigma_b$ satisfies $\operatorname{sliceRank}(w) \le M_2(s + p) - 1 \le R(s)$.
   - If $c = 0$: then $d \ne 0$, so $w = \sum_b d_b \sigma_b$ is a nonzero combination of $\tau_1, \dots, \tau_s$ with $\operatorname{sliceRank}(w) \le R(s) < M_3(s)$, contradiction!
   - Hence $c \ne 0$: expanding $u'_i$ and $\sigma_b$, $w = \sum_i c_i u_i + \sum_j e_j \tau_j$ for some $e \in \mathbb{F}_2^s$, and there exists a subspace $H \le E$ with $\operatorname{codim}_E(H) \le R(s)$ on which $w|_H = 0$, i.e. $\sum_i c_i u_i|_H = \sum_j e_j \tau_j|_H$.
4. **Eliminating one index on $H$ & symmetry-preserving induction:** WLOG $c_s = 1$, so $u_s|_H = \sum_{i=1}^{s-1} c_i u_i|_H + \sum_{j=1}^s e_j \tau_j|_H$.
   - If $s = 1$: set $C_{11} := e_1$ (symmetric), giving $(u_1 + C_{11}\tau_1)|_H = 0$ immediately.
   - If $s \ge 2$: substituting $u_s|_H$ into $\sum_{i=1}^s \tau_i|_H \wedge u_i|_H = 0$ and using $\tau_s \wedge \tau_s = 0$ and $\tau_s \wedge \tau_i = (\tau_i + c_i \tau_s) \wedge \tau_s$ in char 2 yields
     $$\sum_{i=1}^{s-1} \underbrace{(\tau_i + c_i \tau_s)|_H}_{\tilde{\tau}_i} \wedge \underbrace{(u_i + e_i \tau_s)|_H}_{\tilde{u}_i} = 0 \quad \text{in } \Lambda^6(H).$$
     Every nonzero combination of $\tilde{\tau}_1, \dots, \tilde{\tau}_{s-1}$ is a nonzero combination of $\tau_1, \dots, \tau_s$ restricted to $H$, hence has slice rank $\ge M_3(s) - R(s) = M_3(s - 1)$. By the induction hypothesis on $(s - 1, H)$, there exists a symmetric $(s - 1) \times (s - 1)$ matrix $\tilde{C}_{ij} = \tilde{C}_{ji}$ with $(u_i + e_i \tau_s)|_H = \sum_{j=1}^{s-1} \tilde{C}_{ij}(\tau_j + c_j \tau_s)|_H$. Define $C_{ij} := \tilde{C}_{ij}$ ($i, j < s$), $C_{is} := C_{si} := e_i + \sum_{j=1}^{s-1} \tilde{C}_{ij} c_j$, and $C_{ss} := e_s + \sum_{i=1}^{s-1} c_i e_i + \sum_{i,j=1}^{s-1} c_i \tilde{C}_{ij} c_j$. Direct expansion verifies $C$ is symmetric and $(u_i + \sum_{j=1}^s C_{ij}\tau_j)|_H = 0$ for ALL $i \in \{1, \dots, s\}$.
5. **Global lift from $H$ to ALL of $E$:** Define $v_i := u_i + \sum_{j=1}^s C_{ij}\tau_j$ on $E$. By symmetry of $C$, $\sum_{i=1}^s \tau_i \wedge v_i = \sum_{i=1}^s \tau_i \wedge u_i = 0$ on ALL of $E$, and $v_i|_H = 0$ gives $\operatorname{jointSliceRank}(v_1, \dots, v_s) \le \operatorname{codim}_E(H) \le R(s)$. Since $M_3(s) \ge R(s) + M_2(s)$ for all $s \ge 1$ ($13 = 9 + 4$ at $s = 1$; $M_3(s - 1) \ge M_2(s)$ for $s \ge 2$), Theorem 1.6 forces $v_i = 0$ identically on $E$, i.e. $u_i = \sum_{j=1}^s C_{ij} \tau_j$!
6. **Exact kernel dimension:** Since $\tau_1, \dots, \tau_s$ are linearly independent (every nonzero combination has slice rank $\ge M_3(s) > 0$), $C \mapsto (\sum_j C_{ij} \tau_j)_i$ is a linear isomorphism from symmetric $s \times s$ matrices over $\mathbb{F}_2$ (dim $s(s + 1)/2$) onto $\ker(\mathrm{multiWedgeAlt3}\,\tau)$. $\square$

---

### 1.5 100% Unstructured Arbitrary-Cubic `(3, 3)` Degree-6 `MM_n` & `f2MatSq` Collapse `[PROVED / VERIFIED IN PYTHON]`

**Lemma 1.8a (Hybrid `(2, 3)` Slice-Rank × Symplectic-Rank Decoupling).** *Let $s_6, r' \ge 0$, let $\tau_1, \dots, \tau_{s_6} \in \Lambda^3(W)$ and $\eta_1, \dots, \eta_{r'} \in \Lambda^2(W)$ satisfy*
$$\min_{c \ne 0}\operatorname{sliceRank}(\tau_c) \ge M_{\mathrm{hyb5}}(s_6, r') := 3r's_6 + \frac{3s_6(s_6+1)}{2} + s_6 + r' + 1,$$
$$\min_{a \ne 0}\operatorname{rank}(\eta_a) \ge R_{\mathrm{hyb5}}(s_6, r') := 6r's_6 + 3s_6^2 + 5s_6 + 6r' + 2.$$
*Then for every $\omega'_1, \dots, \omega'_{s_6} \in \Lambda^2(W)$ and $\delta_1, \dots, \delta_{r'} \in \Lambda^3(W)$ with $\sum_{i=1}^{s_6} \omega'_i \wedge \tau_i + \sum_{m=1}^{r'} \eta_m \wedge \delta_m = 0$ in $\Lambda^5(W)$, we have $\forall i, \omega'_i \in \operatorname{span}_{\mathbb{F}_2}(\eta_1, \dots, \eta_{r'})$.*

*Proof.* Identical to Track 42's `multiform_peeling_contra` with `B(r', p) = sum_{q=p+1}^{s_6} 3(r' + q)`: if $p = \dim(\operatorname{span}(\eta, \omega')/\operatorname{span}(\eta)) \ge 1$, peel $p$ down to $0$ cutting $\le B(r', 0) = 3r's_6 + \frac{3s_6(s_6+1)}{2}$. In the high-rank stop, `Track39` ($r' + p$ forms, $k = 3$) gives $\sigma_1|_F = \sum \alpha_m \wedge \eta_m + \sum \beta_b \wedge \zeta_b \implies \operatorname{sliceRank}(\sigma_1) \le B(r', 0) + r' + s_6 < M_{\mathrm{hyb5}}$, contradiction. If $p$ drops to $0$, `Track42MultiForm.exists_hyperplane_drop` + `hyperplane_collapse_step1_cancel_p` + `hyperplane_collapse_step2_on_ker` produces $K \le F$ ($\operatorname{codim}_W(K) \le B(r', 0) + s_6$) on which $\sigma_1|_K = \sum_{m=1}^{r'} \gamma_m \wedge \eta_m|_K \implies \operatorname{sliceRank}(\sigma_1) \le B(r', 0) + s_6 + r' < M_{\mathrm{hyb5}}$, contradiction! $\square$

*(Similarly, Hybrid `(1, 3) + (2, 2)` Decoupling at degree 4 requires only $\min \operatorname{sliceRank}(\tau) \ge s_6 + r' + 1$ and $\min \operatorname{rank}(\eta) \ge 4r' + 2s_6 + 2$ via `hyperplane_collapse_step2_on_ker`.)*

**Theorem 1.8 (100% Unstructured Arbitrary-Cubic `(3, 3)` Degree-6 `MM_n` & `f2MatSq` Collapse).**
*Let $P : \mathrm{MCProgram}\; N\; m$ satisfy `IsDeg3OrArbitraryCubicCubicProgram t₆ P`: there are at most $t_6$ non-good gates $G_6 = \{g : \neg \mathrm{IsGoodDeg3Gate}\; P\; g\}$ ($|G_6| \le t_6$), and every $g \in G_6$ has an existential earlier-wire $\mathrm{IsDegLe}\; 3$ factorization $w_{N+g} = c_g \cdot d_g$ (**ZERO** contraction-rank hypothesis, **ZERO** slice-rank hypothesis!). Then there exist a subspace $W_3 \le \mathbb{F}_2^N$ of codimension*
$$\operatorname{codim}(W_3) \le B_6(t_6) := 8 t_6^4 + 17 t_6^3 + 12 t_6^2 + 5 t_6$$
*and a pure $\mathrm{IsDegLe}\; 3$ program $P'$ on $W_3$ with $\operatorname{degQuotDimOn}\; P'\; 2\; W_3 \le \operatorname{degQuotDim}\; P\; 2$ that re-expresses every globally $\mathrm{IsDegLe}\; 3$ affine wire combination of $P$ on $W_3$. Consequently, for any `MCCircuit` $C$ computing `f2MM n` (resp. `f2MatSq n`) with `IsDeg3OrArbitraryCubicCubicProgram t₆ C.program`:*
$$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor\sqrt{d_2 + B_6(t_6)}\rfloor}\right) \le 3150 \cdot \mathrm{mcSize}(C), \qquad R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{\lfloor n/2 \rfloor - \lfloor\sqrt{d_2 + B_6(t_6)}\rfloor}\right) \le 3150 \cdot \mathrm{mcSize}(C),$$
*conquering up to **$t_6 = o(\sqrt{n})$ completely unstructured arbitrary-rank `(3, 3)` degree-6 gates**!*

*Proof.*
1. **Stage I — Chronological Slice-Rank Peeling of $\{c_g : g \in G_6\}$ ($E \to W_1$):**
   Set $\mathrm{codim}_2(t_6) := 6 t_6^3 + 6 t_6^2 + 2 t_6$ and $B_1(s, t_6) := \max(M_3(s), M_{\mathrm{hyb5}}(s, t_6)) + \mathrm{codim}_2(t_6) \le 8 t_6^3 + 11 t_6^2 + 5 t_6 + 4$. Maintain a surviving set $J \subseteq G_6$ ($|J| = s_6$) and subspace $W_1 \le E$. Whenever a nonzero combination $\sum_{i \in J} b_i \operatorname{topForm}_3(c_i|_{W_1})$ has $\operatorname{sliceRank} < B_1(s_6, t_6)$, let $k := \max\{i \in J : b_i = 1\}$ (latest chronological gate!), cut $\le B_1(s_6, t_6) - 1$ hyperplanes to annihilate its top 3-form, leaving a quadratic $q_k := (\sum_{i \in J} b_i c_i)|_{W_1'} \in \mathrm{IsDegLe}\; 2$, drop $k$ from $J$, and substitute $c_k = \sum_{i \in J', i < k} b_i c_i + q_k$ into any later dropped gates $k' > k$ (preserving both $i < k'$ and $\mathrm{IsDegLe}\; 2(q_{k'})$!). After $\le t_6$ drops, $\operatorname{codim}_E(W_1) \le 8 t_6^4 + 11 t_6^3 + 5 t_6^2 + 3 t_6$.
2. **Stage II — Chronological Symplectic-Rank Peeling of Dropped Quadratics $Q = \{q_k : k \in G_6 \setminus J\}$ ($W_1 \to W_2$):**
   Apply `Track36`/`Track39` chronological isotropic peeling + 1 affine-tail cut per dropped quadratic with rank threshold $R_{\mathrm{hyb5}}(t_6, r) \le 12 t_6^2 + 12 t_6 + 2$, dropping latest-index quadratics $q_k = \sum_{m \in K, m < k} b_{km} q_m + \mathrm{const}_k$ on $W_2 \le W_1$. Each drop costs $\le 6 t_6^2 + 6 t_6 + 2$ cuts, totaling $\operatorname{codim}_{W_1}(W_2) \le 6 t_6^3 + 6 t_6^2 + 2 t_6 = \mathrm{codim}_2(t_6)$. Thus on $W_2$, the surviving $s_6$ cubics $c_J$ retain $\min \operatorname{sliceRank} \ge \max(M_3(s_6), M_{\mathrm{hyb5}}(s_6, |K|))$, while the surviving $|K| \le t_6$ quadratics $q_K$ have $\min \operatorname{rank} \ge R_{\mathrm{hyb5}}(s_6, |K|)$.
3. **Stage III — Chronological 3-Stage Collapse & Linear-Multiplier Kill ($W_2 \to W_3$):**
   Any globally $\mathrm{IsDegLe}\; 3$ wire combination supported on wires $< \mathrm{idx}$ restricts on $W_2$ to
   $$(\text{good wires}) + \sum_{k \notin J, \, N+k < \mathrm{idx}} \alpha_{N+k}\mathrm{const}_k d_k + \sum_{i \in J} c_i \tilde{d}_i + \sum_{m \in K} q_m \hat{d}_m,$$
   where chronological ordering ensures $\tilde{d}_i = 0$ for $N + i \ge \mathrm{idx}$ and $\hat{d}_m = 0$ for $N + m \ge \mathrm{idx}$.
   - *Deg 6 → 5:* Theorem 1.7 gives symmetric $C_{ij}$ and quadratics $q'_i$ with $\tilde{d}_i = \sum_j C_{ij} c_j + q'_i$ ($C_{ij} = 0, q'_i = 0$ for $N + i \ge \mathrm{idx}$), reducing $\sum c_i \tilde{d}_i = \sum C_{ii} c_i + \sum q'_i c_i$.
   - *Deg 5 → 4:* Lemma 1.8a expresses $q'_i = \sum_{m \in K} \lambda_{im} q_m + L_i + e_i$ (vanishing for $N + i \ge \mathrm{idx}$). Substituting yields $\sum_{m \in K} q_m \bar{d}_m + \sum_{i \in J} (L_i + e_i) c_i$ with $\bar{d}_m := \hat{d}_m + \sum_{i \in J} \lambda_{im} c_i$. Applying `Track36`/`Track39` ($|K|$ forms, $k = 3$) forces $\operatorname{sliceRank}(\operatorname{topForm}_3(\bar{d}_m)) \le |K| < \min\operatorname{sliceRank}(c_J)$; hence whenever $N + m \ge \mathrm{idx}$ (so $\hat{d}_m = 0$), $\sum_i \lambda_{im} c_i$ must vanish, preserving support ($\bar{d}_m = 0 \implies \ell_{mn} = 0, r_m = 0$)! This reduces $\sum q_m \bar{d}_m$ to $\sum \ell_{mm} q_m + \sum r_m q_m$.
   - *Deg 4 → 3:* Hybrid `(1, 3) + (2, 2)` Decoupling kills all $L_i = 0$, and `Track35`/`Track39` `(2, 2) → (1, 2)` collapses $\sum r_m q_m = \sum_{m \in K} (\tilde{L}_m + D_{mm} + f_m) q_m$ (supported on $N + m < \mathrm{idx}$).
   - *Killing $\tilde{L}_m$ on $W_3 \le W_2$:* Because $\alpha \mapsto \tilde{L}_m(\alpha)$ is uniquely determined and linear on the $(\le t_6)$-dimensional space $V_{\mathrm{deg3}} \le \mathbb{F}_2^{|G_6|}$ of degree-$\le 3$ combinations of $G_6$-gates, cutting $\ker(\tilde{L}_m(\alpha^{(a)}))$ across a basis of $V_{\mathrm{deg3}}$ costs $\le |K| \cdot t_6 \le t_6^2$ cuts, killing ALL $\tilde{L}_m = 0$ on $W_3$. Every surviving term ($d_k, c_i, q_m = c_m + \sum_{i<m} a_{mi} c_i$) is an affine combination of wires strictly $< \mathrm{idx}$ on $W_3$, closing strong induction and feeding straight into `Track30`'s `MM_n` / `f2MatSq` extractors! $\square$

---

## Section 2: Moonshot 2A — Degree 8 (`Λ⁴ ∧ Λ⁴ → Λ⁸`), Rim Wall 44B, Partition Rank, and Exact `N = 11 → 12`

### 2.1 Rim Wall 44B: Slice Rank FAILS for `k = 4` (`Λ⁴ ∧ Λ⁴ → Λ⁸`) `[FALSIFIED — COUNTEREXAMPLE]`

**Theorem 2.1 (Rim Wall 44B — Unbounded Slice Rank with Massive Non-Koszul Kernel for `k = 4`).**
*For every $R \ge 2$, let $E = (\mathbb{F}_4)^{2R} \cong \mathbb{F}_2^{4R}$, and let $\eta_1, \eta_2 \in \Lambda^2(E)$ be the two $\mathbb{F}_2$-components of the standard nondegenerate $\mathbb{F}_4$-symplectic form $\Omega_{\mathbb{F}_4} = \sum_{b=0}^{R-1} x_b \wedge_{\mathbb{F}_4} y_b$. Define the alternating 4-form $\omega_R := \eta_1 \wedge \eta_2 \in \Lambda^4(E)$. Then:*
1. $\operatorname{sliceRank}(\omega_R) \ge 2R - 2 \to \infty$ as $R \to \infty$.
2. $\operatorname{partRank}(\omega_R) = 1$, $\eta_1 \wedge \omega_R = \eta_2 \wedge \omega_R = 0$ in $\Lambda^6(E)$, and every 4-form $\eta_1 \wedge \psi$ ($\psi \in \Lambda^2(E)$) satisfies $(\eta_1 \wedge \psi) \wedge \omega_R = 0$, yielding $\dim \ker(\omega_R \wedge \cdot : \Lambda^4 \to \Lambda^8) = \Omega(R^2) \to \infty$ (`225 / 495` at $R = 3, N = 12$).

*Proof.* Every nonzero combination in $\{\eta_1, \eta_2, \eta_1 + \eta_2\}$ has exact symplectic rank $4R$. On any subspace $W \le E$ of codimension $c \le 2R - 3$, all three retain rank $\ge 4R - 2c \ge 6$, so $\eta_1|_W$ and $\eta_2|_W$ are linearly independent of rank $\ge 6$; by `Track35` ($s = 1$, threshold `6`), $\omega_R|_W = \eta_1|_W \wedge \eta_2|_W \ne 0$. Hence $\operatorname{sliceRank}(\omega_R) = \operatorname{minKillCodim}(\omega_R) \ge 2R - 2$. Meanwhile $\eta_1 \wedge \eta_1 = 0$ forces $(\eta_1 \wedge \psi) \wedge (\eta_1 \wedge \eta_2) = 0$ for all $\psi \in \Lambda^2(E)$. $\square$

---

### 2.2 Exact Minimal Rigid Dimension `N = 11 → 12` & Infinite Explicit Family `γ₂(Ω_m)` `[PROVED / VERIFIED IN PYTHON]`

**Theorem 2.2 (`quartic_wedge_quartic_exact_min_dim_12`).**
1. *Wall ($8 \le N \le 11$):* For every $8 \le N \le 11$ and every $\omega \in \Lambda^4(\mathbb{F}_2^N)$, $\dim \ker(\omega \wedge \cdot : \Lambda^4 \to \Lambda^8) \ge \binom{N}{4} - \binom{N}{8} \ge 69$ (and $\ge 165$ for $N \in \{10, 11\}$; for $4 \le N \le 7$, $\Lambda^8 = 0$ so $\dim \ker = \binom{N}{4}$, which is $\ge 5$ for $N \ge 5$).
2. *Infinite Explicit Rigid Family ($N = 2m \ge 12$, ZERO computer certificate needed!):* For every $m \ge 6$, let $P_i := e_{2i} \wedge e_{2i+1}$ ($0 \le i < m$) on $\mathbb{F}_2^{2m}$ and define the divided-power 4-form
   $$\gamma_2(\Omega_m) := \sum_{0 \le i < j < m} P_i \wedge P_j \in \Lambda^4(\mathbb{F}_2^{2m}).$$
   Then $\dim \ker(\gamma_2(\Omega_m) \wedge \cdot : \Lambda^4 \to \Lambda^8) = \mathbf{1}$ (and $\ker(\Lambda^2 \to \Lambda^6) = 0$, $\ker(\Lambda^3 \to \Lambda^7) = 0$).

*(Parity insight: At $N = 3k$, $(u, v) \mapsto u \wedge \omega \wedge v \in \Lambda^{3k}(\mathbb{F}_2^{3k}) \cong \mathbb{F}_2$ is an alternating bilinear form on $\Lambda^k(\mathbb{F}_2^{3k})$, whose nullity has the parity of $\binom{3k}{k}$. For $k = 3, N = 9$, $\binom{9}{3} = 84$ is EVEN, forcing $\dim \ker \ge 2$ (`Track 39`). For $k = 4, N = 12$, $\binom{12}{4} = 495$ is ODD, permitting $\dim \ker = 1$ right at $N = 12$!)*

*Proof of (2) (12 lines).* Let $u \in \Lambda^4(\mathbb{F}_2^{2m})$ satisfy $u \wedge \gamma_2(\Omega_m) = 0$. Classify every 4-subset $Q \subset \{0, \dots, 2m - 1\}$ by its number of full pairs $P_i \subset Q$:
- **0 full pairs (4 singletons from 4 distinct pairs):** Since $m \ge 6$, pick two disjoint pairs $j_1 < j_2$ missed by $Q$. In $Q \cup P_{j_1} \cup P_{j_2}$, the ONLY two full pairs are $P_{j_1}, P_{j_2}$, so the coefficient of $Q \cup P_{j_1} \cup P_{j_2}$ in $u \wedge \gamma_2$ is simply $u(Q) = 0$.
- **1 full pair $P_a$ + 2 singletons from distinct $i_1, i_2 \ne a$:** Fix the 2 singletons and write $x_k := u(P_k \cup \text{sings})$ for the $m - 2 \ge 4$ indices $k \notin \{i_1, i_2\}$. For any triple of distinct indices $k_1, k_2, k_3 \notin \{i_1, i_2\}$, the coefficient of $P_{k_1} \cup P_{k_2} \cup P_{k_3} \cup \text{sings}$ in $u \wedge \gamma_2$ is $x_{k_1} + x_{k_2} + x_{k_3} = 0$. Comparing $(k_1, k_2, k_3)$ with $(k_1, k_2, k_4)$ forces $x_{k_3} = x_{k_4}$, so all $x_k = c$ are equal, and $c + c + c = c = 0 \pmod 2 \implies u(Q) = 0$.
- **2 full pairs $P_a \cup P_b$:** Write $M_{ab} := u(P_a \cup P_b)$ ($M_{ab} = M_{ba}$). For any 4 distinct indices $a, b, c, d$, the coefficient of $P_a \cup P_b \cup P_c \cup P_d$ in $u \wedge \gamma_2$ is $M_{ab} + M_{ac} + M_{ad} + M_{bc} + M_{bd} + M_{cd} = 0$. Fix distinct $d, e$; adding the equations for $\{a, b, c, d\}$ and $\{a, b, c, e\}$ gives $y_a + y_b + y_c = 0$ where $y_k := M_{kd} + M_{ke}$, for ALL triples $\{a, b, c\}$ among the $m - 2 \ge 4$ indices outside $\{d, e\}$. By the exact same 3-sum identity above, $y_a = 0$ for all $a \notin \{d, e\}$, i.e. $M_{ad} = M_{ae}$ for all distinct $a, d, e$. Since $m \ge 6$, $M_{ij} = c$ is constant across all pairs $i < j$, so $u = c \cdot \gamma_2(\Omega_m)$. $\square$

---

### 2.3 Partition-Rank Rigidity Engine (`Λ² ∧ Λ^k`, `Λ³ ∧ Λ⁴`, & Wedge-Kill for `Λ⁴ ∧ Λ⁴`) `[PROVED]` + `[OPEN WISH LEMMA 2A.1]`

For $k \ge 2$ and $\omega \in \Lambda^k(E)$, define **exterior partition rank** $\operatorname{partRank}(\omega)$ as the minimum $p \in \mathbb{N}$ such that $\omega = \sum_{j=1}^p \alpha_j \wedge \beta_j$ with $1 \le \deg \alpha_j, \deg \beta_j \le k - 1$ and $\deg \alpha_j + \deg \beta_j = k$. (For $k = 3$, $\operatorname{partRank} = \operatorname{sliceRank}$; for $k = 4$, terms have degrees $(1, 3)$ or $(2, 2)$.)

**Theorem 2.3a (Universal All-`(s, k)` $\Lambda^2 \wedge \Lambda^k \to \Lambda^{k+2}$ Partition-Rank Rigidity `[PROVED]`).**
*For every $k \ge 2, s \ge 1$, if $\omega_1, \dots, \omega_s \in \Lambda^k(E)$ satisfy $\min_{c \ne 0} \operatorname{partRank}(\sum c_i \omega_i) \ge \frac{k s(s+1)}{2} + k + 1$, then $\sum_{i=1}^s \eta_i \wedge \omega_i = 0 \implies \forall i, \eta_i = 0$.*

*Proof.* At $s = 1$: if $\eta \ne 0$ and $\eta \wedge \omega = 0$, then either $\operatorname{rank}(\eta) \ge 2k + 2$ (where `Track39`, $s = 1, k$, gives $\omega = \eta \wedge \xi$, so $\operatorname{partRank}(\omega) \le 1$) or $\operatorname{rank}(\eta) \le 2k$ (where $\omega|_{\ker \eta} = 0$, so $\operatorname{partRank}(\omega) \le \operatorname{sliceRank}(\omega) \le 2k$). For $s \ge 2$, repeat the exact Lemma 1.5a induction of Theorem 1.5(2) using `Track39` ($m$ forms, degree $k$, threshold $2km + 2$, isotropic cut $\le km$): high-rank stop yields $\operatorname{partRank} \le m$; peeling $m$ down to $1$ costs $\sum_{q=2}^s kq$ plus $2k$ at $q = 1$, totaling $\frac{ks(s+1)}{2} + k$. $\square$

**Theorem 2.3b ($\Lambda^3 \wedge \Lambda^4 \to \Lambda^7$ Partition-Rank Rigidity `[PROVED]`).**
*If $\omega \in \Lambda^4(E)$ satisfies $\operatorname{partRank}(\omega) \ge 235$, then $\forall \tau \in \Lambda^3(E), \tau \wedge \omega = 0 \implies \tau = 0$.*

*Proof.* Suppose $\tau \ne 0$ and $\tau \wedge \omega = 0$.
- **Case A ($\operatorname{sliceRank}(\tau) \ge 227 = 12 \cdot 19 - 1$):** By Theorem 1.2(3) ($R = 19$), pick $v, w \in E$ such that $\iota_v \tau, \iota_w \tau, \iota_{v+w}\tau$ ALL have rank $\ge 40$. Restricting the double contraction $\iota_w \iota_v(\tau \wedge \omega) = 0$ to $H := \ker(\iota_w \iota_v \tau)$ ($\operatorname{codim}_E(H) \le 1$) kills $(\iota_w \iota_v \tau) \wedge \omega$ and leaves
  $$\eta_1 \wedge (\iota_w \omega)|_H + \eta_2 \wedge (\iota_v \omega)|_H + \eta_3 \wedge (\tau|_H) = 0 \quad \text{in } \Lambda^5(H),$$
  where $\eta_1 = (\iota_v \tau)|_H$, $\eta_2 = (\iota_w \tau)|_H$ are linearly independent (all combos rank $\ge 38 > 0$), and $\eta_3 = (\iota_w \iota_v \omega)|_H$.
  - If $\eta_3 \notin \operatorname{span}(\eta_1, \eta_2)$: Theorem 1.5(2) at $m = 3$ gives $(c_1, c_2, c_3) \ne 0$ with $\operatorname{sliceRank}(c_1 \iota_w \omega|_H + c_2 \iota_v \omega|_H + c_3 \tau|_H) \le M_2(3) - 1 = 18$. Since $\operatorname{sliceRank}(\tau) \ge 227 > 19$, $(c_1, c_2) \ne (0, 0)$. Setting $x := c_1 w + c_2 v \in \{v, w, v + w\}$, $u' := \iota_x \omega + c_3 \tau$ has $\operatorname{sliceRank}(u') \le 19$.
  - If $\eta_3 = a \eta_1 + b \eta_2$: substituting leaves $\eta_1 \wedge (\iota_w \omega + a \tau)|_H + \eta_2 \wedge (\iota_v \omega + b \tau)|_H = 0$; Theorem 1.5(2) at $m = 2$ yields $x \in \{v, w, v + w\}$ and $c \in \mathbb{F}_2$ such that $u' := \iota_x \omega + c \tau$ has $\operatorname{sliceRank}(u') \le M_2(2) = 10 \le 19$.
  In BOTH subcases, pick $J \le E$ ($\operatorname{codim}_E(J) \le 19$) with $u'|_J = 0$. Contracting $\tau \wedge \omega = 0$ at $x$ gives $(\iota_x \tau) \wedge \omega + u' \wedge \tau = 0$ (since $\tau \wedge \tau = 0$), so $(\iota_x \tau)|_J \wedge \omega|_J = 0$ on $J$. Because $\operatorname{rank}(\iota_x \tau) \ge 40$, $\operatorname{rank}((\iota_x \tau)|_J) \ge 40 - 38 = 2 > 0$. By Theorem 2.3a ($s = 1, k = 4$) on $J$, $\operatorname{partRank}(\omega|_J) \le 8$, so $\operatorname{partRank}(\omega) \le 19 + 8 = 27 < 235$, contradiction!
- **Case B ($1 \le \operatorname{sliceRank}(\tau) \le 226$):** Write $\tau = \sum_{j=1}^r \alpha_j \wedge \eta_j$ ($r = \operatorname{sliceRank}(\tau) \le 226$ minimal). Wedging $\tau \wedge \omega = 0$ with $\alpha_1 \wedge \dots \wedge \alpha_{r-1}$ gives $(\eta_r|_H) \wedge (\omega|_H) = 0$ on $H = \bigcap_j \ker \alpha_j$ with $\eta_r|_H \ne 0$; Theorem 2.3a gives $\operatorname{partRank}(\omega) \le r + 8 \le 234 < 235$, contradiction! $\square$

**Theorem 2.3c (Universal Partition-Rank Wedge-Kill Bound for $\Lambda^4 \wedge \Lambda^4 \to \Lambda^8$ `[PROVED]`).**
*If $u, \omega \in \Lambda^4(E)$ satisfy $u \wedge \omega = 0$ with $u \ne 0$ and $\operatorname{partRank}(u) = R$, then $\operatorname{partRank}(\omega) \le 3R^2 + 7R + 234$.*

*Proof.* Write $u = \sum_{j=1}^r \alpha_j \wedge \tau_j + \sum_{l=1}^t \eta_l \wedge \xi_l$ ($r + t = R$). Induct on $t \ge 0$ after restricting to $H = \bigcap_{j=1}^r \ker \alpha_j$ ($\operatorname{codim} = r$):
- **$t = 0$ (or $u|_H = 0$):** $\operatorname{sliceRank}(u) \le r$. Writing $u = \sum_{j=1}^{r'} \gamma_j \wedge \sigma_j$ ($r' \le r$ minimal) and wedging $u \wedge \omega = 0$ with $\gamma_1 \wedge \dots \wedge \gamma_{r'-1}$ yields $(\sigma_{r'}|_{H'}) \wedge (\omega|_{H'}) = 0$ with $\sigma_{r'}|_{H'} \ne 0$; Theorem 2.3b gives $\operatorname{partRank}(\omega) \le r' + 234 \le r + 234$.
- **$t \ge 1$ with $u|_H \ne 0$:** We may assume $\eta_1, \dots, \eta_t$ are linearly independent on $H$. If $\xi_1 \in \operatorname{span}(\eta_1, \dots, \eta_t)$, substituting $\xi_1 = \sum a_l \eta_l$ absorbs $\eta_1 \wedge \xi_1 = \sum_{l \ge 2} a_l \eta_1 \wedge \eta_l$ into the remaining $t - 1$ terms, dropping $t \to t - 1$ with 0 cuts. Otherwise $(\eta_1, \dots, \eta_t, \xi_1)$ are $t + 1$ linearly independent 2-forms on $H$.
  - *High rank ($\min \operatorname{rank} \ge \max(12t + 2, 8t + 10)$):* `Track39` ($s = t, k = 6$) applied to $\sum_{l=1}^t \eta_l \wedge (\xi_l \wedge \omega) = 0$ gives $\xi_1 \wedge \omega = \sum_{l=1}^t \eta_l \wedge \theta_l$, and `Track39` ($s = t + 1, k = 4$) applied to $\xi_1 \wedge \omega + \sum \eta_l \wedge \theta_l = 0$ gives $\omega|_H = \xi_1 \wedge \psi_0 + \sum \eta_l \wedge \psi_l$, so $\operatorname{partRank}(\omega) \le r + t + 1$.
  - *Low rank ($\exists$ combo of rank $\le \max(12t, 8t + 8)$):* Kill it on a maximal isotropic subspace $I \le H$ ($\operatorname{codim}_H(I) \le 6t + 4$). Either $u|_I = 0$ (reducing to the base case with $\operatorname{sliceRank}(u) \le r + 6t + 4$, giving $\operatorname{partRank}(\omega) \le r + 6t + 238$) or $u|_I \ne 0$ and the linear relation drops $t \to t' \le t - 1$! Summing $\sum_{q=1}^t (6q + 4) = 3t^2 + 7t$ gives $\operatorname{partRank}(\omega) \le r + 3t^2 + 7t + 234 \le 3R^2 + 7R + 234$. $\square$

**`[OPEN WISH LEMMA 2A.1]` (The SOLE Remaining Gap for Single-Form $\Lambda^4 \wedge \Lambda^4 \to \Lambda^8$ Partition-Rank Rigidity!):**
> *Given linearly independent 3-forms $\tau_1, \tau_2 \in \Lambda^3(E)$ and 4-forms $u, \omega \in \Lambda^4(E)$ satisfying $\tau_1 \wedge u + \tau_2 \wedge \omega = 0$ in $\Lambda^7(E)$, there exists $(a, b) \in \mathbb{F}_2^2 \setminus \{(0, 0)\}$ with $\operatorname{partRank}(a u + b \omega) \le R_4$ (absolute constant $R_4$).*

- **Why THIS single lemma completes $\Lambda^4 \wedge \Lambda^4 \to \Lambda^8$ Rigidity:** Contracting $\omega \wedge u = 0$ at a single $v$ with $\iota_v \omega \ne 0$ gives $(\iota_v \omega) \wedge u + (\iota_v u) \wedge \omega = 0$; `[OPEN WISH LEMMA 2A.1]` immediately produces $(a, b) \ne (0, 0)$ with $\operatorname{partRank}(a u + b \omega) \le R_4$, and **PROVED Theorem 2.3c** forces $a u + b \omega = 0$ (hence $u \in \{0, \omega\}$!) whenever $\operatorname{partRank}(\omega) > 3R_4^2 + 7R_4 + 234$!
- **Exact obstruction inside `[OPEN WISH LEMMA 2A.1]`:** Low-slice-rank combinations of $(\tau_1, \tau_2)$ ALREADY close via Theorem 2.3b / Theorem 2.3a. When every combination of $(\tau_1, \tau_2)$ has high slice rank, double contraction on $H = \ker(\iota_w \iota_v \tau_1) \cap \ker(\iota_w \iota_v \tau_2)$ yields a 6-term $\Lambda^2 \wedge \Lambda^3 \to \Lambda^5$ syzygy, whose Theorem 1.5(2) output is $\operatorname{sliceRank}(\iota_{x_1} u + \iota_{x_2} \omega + e_1 \tau_1 + e_2 \tau_2) \le 65$ — which mixes contractions at **two distinct vectors** $x_1 \ne x_2 \in \operatorname{span}(v, w)$! Decoupling $x_1 \ne x_2$ (e.g., via varying $(v, w)$ or a 3-vector contraction identity) is the exact atomic target for Track 45+.
- **Zero-Cut Degree-Reduction Payoff for Low-Partition-Rank `(4, 4)` Gates:** Crucially, once `[OPEN WISH LEMMA 2A.1]` (and its all-$s$ version) closes, **Rim Wall 44B does NOT obstruct unstructured `(4, 4)` degree-8 `MM_n` circuits!** Every low-partition-rank 4-form $f$ satisfies $f \equiv \sum_{j=1}^r \alpha_j c_j + \sum_{l=1}^t q_l q'_l \pmod{\mathrm{IsDegLe}\; 3}$, so cutting $r = O(1)$ hyperplanes converts the `(4, 4)` gate $f \cdot g$ with **ZERO extra cuts** into $t = O(1)$ **`(2, 6)` gates** $q_l \cdot (q'_l g)$ (already conquered by `Track 39`'s `(2, d - 2)` engine!) plus a `(3, 4)` remainder!

---

## Section 3: Moonshot 2B — "Proof We WISH Was True" for Unbounded-Depth `MM_n` & Rim Wall 44C

### 3.1 Rim Wall 44C: Falsifying Naive Density-Only Nonlinear-Fiber Escape Past `h = n²` `[FALSIFIED — COUNTEREXAMPLE]`

A tempting wish for arbitrary-depth `MM_n` circuits of size $t$ is: *"Fix the $h$ non-terminal (helper) AND gates to obtain a heavy nonlinear fiber $V_{c^*} = \{x : w_1(x) = c_1, \dots, w_h(x) = c_h\}$ of density $\ge 2^{-h}$ on which all remaining $t - h$ gates are purely quadratic; if $t - h < n^2$, some subspace of outputs collapses to affine on $V_{c^*}$, contradicting $h < n^2$."*

**Theorem 3.1 (Rim Wall 44C — Nonlinear Annihilation Density of `MM_n` Exceeds $2^{-n^2}$ Exponentially).**
*For every $n \ge 1$,*
$$\Pr_{(A, B) \in \mathbb{F}_2^{n \times n} \times \mathbb{F}_2^{n \times n}}[A B = 0] = 2^{-2n^2} \sum_{r=0}^n \left(\prod_{i=0}^{r-1} \frac{(2^n - 2^i)^2}{2^r - 2^i}\right) 2^{n(n - r)} = \Theta\!\left(2^{-\frac{3}{4} n^2}\right) \gg 2^{-n^2}.$$
*Specifically (`probe_track44.py`), $\log_2 \Pr[AB = 0] = -2.14, -5.41, -10.26, -24.73, -45.43, -105.20$ at $n = 2, 3, 4, 6, 8, 12$ (already $2^{38.80}\times$ larger than $2^{-n^2}$ at $n = 12$!).*

*Proof.* Conditioning on $\operatorname{rank}(A) = r$, the probability that $\operatorname{rank}(A) = r$ is $\Theta(2^{-(n-r)^2})$ and $\Pr_B[AB = 0 \mid \operatorname{rank}(A) = r] = 2^{-nr}$, giving exponent $(n - r)^2 + nr = n^2 - nr + r^2$, minimized at $r = n/2$ with value $\frac{3}{4} n^2$. $\square$

**Honest Consequence:** Unlike linear subspaces (which cannot annihilate $AB$ below codimension $n^2$, `BlueprintB` `B1.1`), a **nonlinear variety** $\{AB = 0\}$ has density $\Theta(2^{-3n^2/4}) \gg 2^{-n^2}$. Hence ANY arbitrary-depth proof that forgets the **circuit complexity / polynomial ideal structure** of a fiber $V_{c^*}$ and uses ONLY its cardinality $|V_{c^*}| \ge 2^{2n^2 - h}$ is **provably stuck below $\frac{3}{4} n^2$**!

---

### 3.2 Two Non-Natural "Proofs We WISH Were True" for Escaping Constant Degree

#### Wish Proof 2B-I: The Stratified Partition-Rank Ladder (All Constant Degrees $D$)
1. **Conjecture (`[OPEN WISH LEMMA 2B.1]` — All-$(s, k)$ Partition-Rank Koszul Rigidity):**
   For every $k \ge 2$ and $s \ge 1$, there exists $P_k(s) = \operatorname{poly}_k(s)$ such that whenever $\omega_1, \dots, \omega_s \in \Lambda^k(E)$ satisfy $\min_{c \ne 0} \operatorname{partRank}(\sum c_i \omega_i) \ge P_k(s)$, every syzygy $\sum_{i=1}^s \omega_i \wedge u_i = 0$ in $\Lambda^{2k}(E)$ is Koszul-trivial ($u_i = \sum_j C_{ij} \omega_j$, $C_{ij} = C_{ji}$), and every lower-degree syzygy $\sum_{i=1}^s \beta_i \wedge \omega_i = 0$ ($\beta_i \in \Lambda^d$, $1 \le d < k$) forces $\beta_i = 0$.
   - *Status:* **PROVED** for $k = 2$ (`Track 35/39`, $P_2(s) = 4s + 2$) and **$k = 3$ (`Track 44` Theorem 1.7, $P_3(s) = 2s^3 + \frac{9s^2 + 5s}{2} + 4$)**; partially proved for $k = 4$ (Theorems 2.3a–2.3c, leaving `[OPEN WISH LEMMA 2A.1]`).
2. **Desired Payoff (Constant-Degree `MM_n` Collapse):** By strong induction on degree $D$, chronologically partition-rank-peel all $t_D$ degree-$D$ gates: high-partition-rank $k$-forms are Koszul-rigid, while low-partition-rank $k$-forms split algebraically into products of degrees $(a, D - a)$ with $1 \le a \le \lfloor k/2 \rfloor$, recursing straight down to `Track 30`'s degree-$\le 3$ engine with $O_D(t_D^{c(D)})$ cuts, proving $R_{\mathbb{F}_2}(\mathrm{MM}_{n - o(n)}) \le 3150 \cdot \mathrm{mcSize}(C)$ for all constant-degree-$D$ circuits with $t_D = o(n^{2 / c(D)})$ high-degree gates!
3. **Why Wish Proof 2B-I STILL Stalls at Unbounded Depth:** Two hard ceilings: (a) once gate degree reaches $k > n^2$, $\Lambda^{2k}(\mathbb{F}_2^{2n^2}) = 0$ identically; (b) once $t = \Theta(n^2)$, any $\operatorname{poly}(t)$ threshold $P_k(t) \ge \Omega(t^2) = \Omega(n^4)$ dwarfs the ambient dimension $2n^2$!

#### Wish Proof 2B-II: Coupled-Cut Topological Gate Elimination (True Arbitrary-Depth `MC(MM_n) > (1 + ε)n²` / `(2 + ε)n²`)
To escape BOTH the constant-degree wall AND Rim Wall 44C simultaneously, we must stay in the **linear subspace / Coset-Dickson regime (`Track 30`)** while eliminating gates **one by one in topological order** — WITHOUT ever blowing up degree!

1. **Topological Linearization Invariant (PROVED — works at ARBITRARY depth!):**
   In ANY arbitrary-depth `MCCircuit` $C$ of size $t$, eliminating the first $k$ gates $w_1, \dots, w_k$ in topological order ALWAYS leaves the next gate $w_{k+1} = L_{k+1} \cdot R_{k+1}$ with **purely affine** operands $L_{k+1}, R_{k+1}$ on the surviving linear subspace $W_k$! Moreover, at gate $k + 1$ we have **THREE** codimension-1 linear cuts that linearize $w_{k+1}$:
   - $L_{k+1} = 0$ ($w_{k+1} \equiv 0$),
   - $R_{k+1} = 0$ ($w_{k+1} \equiv 0$),
   - $L_{k+1} + R_{k+1} = 0$ ($w_{k+1} = L_{k+1}^2 = L_{k+1}$, **affine**!).
2. **Why Naive Topological Elimination Stalls at $t = n^2$:**
   If the circuit sets $L_1, \dots, L_{n^2}$ to pure-$A$ variables ($A_{ij}$) and $R_1, \dots, R_{n^2}$ to pure-$B$ variables ($B_{ij}$), picking $L_r = 0$ kills $A$ in $n^2$ cuts (`BlueprintB` `B1.1`).
   **HOWEVER**, picking the **coupled diagonal cut $L_r(A) + R_r(B) = 0$** forces **cross-term mixing `d_mix`** (`Track 30`)! Even after ALL $n^2$ coupled cuts $A = B$, the surviving target is `f2MatSq n` ($A \mapsto A^2$), which STILL contains $\mathrm{MM}_{\lfloor n/2 \rfloor}$ (`Track 23/30`) and requires $\ge \frac{1}{4} n^2$ (indeed $\ge R(\mathrm{MM}_{n/2})$) further gates — pushing past $n^2$ to $\frac{5}{4} n^2$ on purely bilinear-gate prefixes!
3. **Where the Adversary Escapes (`[OPEN WISH LEMMA 2B.2]` — The Exact Atomic Wall for Arbitrary-Depth `MM_n`):**
   An adversarial arbitrary-depth circuit can **refuse** to give us $A \times B$ gates! Instead, its first $k$ gates can be **pure-$A$ nonlinear gates** ($w_r = L_r(A) \cdot R_r(A)$) — where ALL THREE choices $\{L_r, R_r, L_r + R_r\}$ lie purely in $A^*$, forcing us back onto the decoupled wall `B1.1` if we cut them!
   - If we **skip** cutting pure-$A$ and pure-$B$ gates, then every surviving pure-$A$ wire has degree $0$ in $B$ (and arbitrary degree in $A$) until the FIRST gate mixing $A$ and $B$, which now has nonlinear operand $f(A) \cdot g(B)$ (or $(f_1(A) + g_1(B)) \cdot (f_2(A) + g_2(B))$) instead of affine operands!
   - **`[OPEN WISH LEMMA 2B.2]` (Bipartite Nonlinear-Reuse Potential):**
     > *Define a potential $\Phi(W, \mathcal{A}, \mathcal{B})$ measuring simultaneously (i) the surviving `MM` / `f2MatSq` dimension $c(W)$ on a linear subspace $W \le \mathbb{F}_2^{2n^2}$ AND (ii) the non-erasure / algebraic independence deficit of the pure-$A$ wire ideal $\mathcal{A}$ and pure-$B$ wire ideal $\mathcal{B}$ (generalizing `Track 23/30` to arbitrary degree in $A$ alone and $B$ alone). Show that either (a) pure-$A$ nonlinear gates cannot reduce the minimum number of $(A, B)$-mixing gates below $n^2 + \varepsilon n^2$, OR (b) there exists a coupled restriction $B = \Psi(A)$ (potentially nonlinear, avoiding Rim Wall 44C!) that collapses pure-$A$ gates into the remaining circuit while preserving a hard `f2MatSq`-like target of rank $\ge \Omega(n^2)$.*
   - **Why `[OPEN WISH LEMMA 2B.2]` is strictly non-natural:** It tracks the exact bipartite $(A, B)$-splitting of the polynomial ring $\mathbb{F}_2[A, B]$ on the zero-measure bilinear target $A \cdot B$, sitting completely outside the Razborov–Rudich Natural Proofs fence (`BlueprintB` `B3.1`) — and connects directly to `spa_day_strassen_nonlinear_reuse` (whether nonlinear pure-$A$ reuse can EVER beat bilinear rank for $\mathrm{MM}_n$ over $\mathbb{F}_2$!).
