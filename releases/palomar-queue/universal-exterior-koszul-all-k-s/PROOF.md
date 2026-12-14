# Mathematical Proof Exposition & 21-Theorem Concordance for `universal-exterior-koszul-all-k-s`

This document presents the self-contained mathematical architecture formalized in `UniversalKoszul/` and exported through [`Solution.lean`](./Solution.lean) against [`Challenge.lean`](./Challenge.lean) (`21` headline theorems, `71` audited definitions/structures/non-`Prop` projections/instances plus `2` `Prop` structure projections, zero `sorry` in `Solution.lean` and `UniversalKoszul/`, strictly standard foundations `[propext, Classical.choice, Quot.sound]`, and independently cross-checked by [`verify_track39.py`](./verify_track39.py)).

---

## 1. Coordinate Exterior Algebra `ExtAlg N` & Coordinate-Free `AlternatingMap` Bridge (`Defs.lean`, `ExtAlg.lean`)

Over $\mathbb{F}_2 = \mathrm{ZMod}\; 2$, permutations act trivially on alternating forms (`alternatingMap_perm_zmod2`), so the exterior algebra $\Lambda^*(\mathbb{F}_2^N)$ is sign-free and commutative:

1. **Coordinate exterior algebra (`ExtAlg N`):** Defined as `structure ExtAlg (N : ℕ) where coeff : Finset (Fin N) → ZMod 2`, with multiplication $(f \cdot g)_U = \sum_{S \subseteq U} f_S g_{U \setminus S}$. It is equipped with `CommRing (ExtAlg N)`, `Module (ZMod 2) (ExtAlg N)`, and scalar-multiplication compatibility lemmas (`ExtAlg.smul_mul_assoc'`, `ExtAlg.mul_smul_comm'`) — rather than a Mathlib `Algebra (ZMod 2)` instance. Every element with $f_\emptyset = 0$ (in particular every homogeneous form of degree $m \ge 1$) satisfies the characteristic-2 square-zero law $f \cdot f = 0$ (`ExtAlg.mul_self_of_isHomog_pos`).
2. **Coordinate-free shuffle wedge product (`wedgeAlt`):** For any $\mathbb{F}_2$-vector space $E$ and degrees $p, q \in \mathbb{N}$, `AltFormOn E m := AlternatingMap (ZMod 2) E (ZMod 2) (Fin m)` and
   $$(\alpha \wedge \beta)(v_0, \dots, v_{p+q-1}) \;=\; \sum_{\substack{S \subseteq \mathrm{Fin}(p+q) \\ |S| = p}} \alpha(v|_S)\,\beta(v|_{S^c}).$$
   `wedgeAlt` is proved alternating, bilinear (`wedgeAlt_add_left/right`, `wedgeAlt_smul_left/right`), and functorial under linear pullbacks (`wedgeAlt_compLinearMap`).
3. **Exact graded algebra isomorphism (`toExtAlg_wedgeAlt`):** On $E = \mathbb{F}_2^N$, extracting subset coefficients via `toExtAlg` and reconstructing via `ofExtAlg` (built from elementary determinants `elemAlt`) yields a linear isomorphism `altFormEquivExtHomog N m : AltFormOn (Fin N → ZMod 2) m ≃ₗ ExtAlg.homogSubmodule N m` satisfying
   $$\mathrm{toExtAlg}(\alpha \wedge \beta) \;=\; \mathrm{toExtAlg}(\alpha) \cdot \mathrm{toExtAlg}(\beta), \qquad \dim_{\mathbb{F}_2}\Lambda^m(E) = \binom{\dim_{\mathbb{F}_2} E}{m}.$$

---

## 2. Front A — Universal All-`(s, k)` Exterior Symplectic Koszul Rigidity Dichotomy (`2ks + 2` vs `2ks`) (`AdaptedExtSplit.lean`, `AllSKDichotomy.lean`)

### 2.1 Master `q`-Fold Inductive Rigidity Theorem `Star(q, m)` (`exterior_qfold_koszul_rigidity_ext_fin`)

Let $\omega_0, \dots, \omega_{s-1} \in \Lambda^2(\mathbb{F}_2^N)$ be alternating 2-forms with minimum nonzero symplectic rank
$$\min_{c \in \mathbb{F}_2^s \setminus \{0\}} \operatorname{rank}\!\left(\sum_{i=0}^{s-1} c_i \omega_i\right) \;\ge\; 2(q + m - 1)s + 2.$$
Let `QSet s q := { I : Finset (Fin s) // I.card = q }`, define the $q$-fold wedge map
$$\Psi_q(C) \;=\; \sum_{|I| = q} C_I \cdot \prod_{i \in I} \omega_i \;\in\; \mathrm{ExtAlg}\; N,$$
and let `trivQFoldSubmodule q m ω` be `{0}` for $m < 2$, and for $m \ge 2$ the $\mathbb{F}_2$-span of:
- **Type 1** ($|I| = q$, $a \in I$, $\alpha \in \Lambda^{m-2}$): $e_I \otimes (\alpha \cdot \omega_a)$,
- **Type 2** ($|J| = q + 1$, $u, v \in J$, $\alpha \in \Lambda^{m-2}$): $e_{J \setminus \{u\}} \otimes (\alpha \cdot \omega_u) + e_{J \setminus \{v\}} \otimes (\alpha \cdot \omega_v)$.

**Theorem (`exterior_qfold_koszul_rigidity_ext_fin`):** For every $s, q, m \in \mathbb{N}$ with $1 \le q$ and $\min\text{-}\operatorname{rank}(\omega) \ge 2(q + m - 1)s + 2$, every homogeneous degree-$m$ tuple $C : \mathrm{QSet}\; s\; q \to \mathrm{ExtAlg}\; N$ with $\Psi_q(C) = 0$ lies in `trivQFoldSubmodule q m ω`.

*Proof outline (strong induction on $D = q + m$):*
1. **Abundant regular vectors & adapted splitting (`exists_many_regular_vectors`, `exists_adapted_equiv_of_regular`):** A vector $v_0 \in \mathbb{F}_2^N$ is *regular* if $\iota_{v_0}\omega_0, \dots, \iota_{v_0}\omega_{s-1}$ are linearly independent. Whenever $\min\text{-}\operatorname{rank}(\omega) \ge 2s + 2$, the bad union $\bigcup_{c \ne 0} \ker(\sum c_i \omega_i)$ has size $< 2^{N - 1}$, so strictly more than $2^{N-1}$ vectors are regular (forcing any linear map vanishing on all regular vectors to vanish identically via `linearMap_eq_zero_of_card_vanish_gt_half`). For any regular $v_0$, choosing dual vectors $f_0, \dots, f_{s-1}$ with $\omega_i(v_0, f_j) = \delta_{ij}$ and a complement $H_0$ of $\mathbb{F}_2 v_0$ in $H = \bigcap_i \ker(\iota_{v_0}\omega_i)$ gives a linear equivalence $e : \mathbb{F}_2^N \simeq \mathbb{F}_2^{1 + s + M}$ in which
   $$\omega_i \;=\; \varepsilon \cdot \varphi_i + \tilde{\omega}_i, \qquad \tilde{\omega}_i|_{H_0} = \omega_i^0, \qquad \min\text{-}\operatorname{rank}(\omega^0) \ge \min\text{-}\operatorname{rank}(\omega) - 2s.$$
   Every element $X \in \mathrm{ExtAlg}(1 + s + M)$ decomposes uniquely by its $\varepsilon$-present part `coeffA X S` and $\varepsilon$-absent part `coeffB X T` indexed by subsets of $F = \{1, \dots, s\}$, with values in $\mathrm{ExtAlg}\; M$.
2. **Base $m = 0$ (all $q \ge 1$):** For $q = 1$, $\min\text{-}\operatorname{rank}(\omega) \ge 2 > 0$ implies linear independence of the $\omega_i$. For $q \ge 2$, $\min\text{-}\operatorname{rank}(\omega) \ge 2(q - 1)s + 2 \ge 2s + 2$ supplies a regular vector $e_0$; transporting to the adapted basis on $1 + s + M$ and extracting the $\varepsilon$-present singleton slice `coeffA (qfoldWedge ωE C') {a} = 0` for each $a \in \mathrm{Fin}\; s$ produces a $(q - 1, 0)$ syzygy on $H_0$ for the $s - 1$ forms avoiding $a$ (`min_rank` drops by at most $2s$ to $\ge 2(q - 2)s + 2$). The induction hypothesis at parameter $q - 1 + 0 < q + 0$ forces $C'_I = 0$ whenever $a \in I$, hence $C' = 0$.
3. **Base $m = 1$ (all $q \ge 1$):** Contracting along every regular $v_0$ and applying $m = 0$ on $H_0$ forces every 1-form $C_I$ to vanish on $> 2^{N - 1}$ vectors, hence $C_I = 0$.
4. **Inductive step $m \ge 2, q \ge 1$:** Fix any regular $v_0$ and transport to the adapted basis `ExtAlg (1 + s + M)`. Because $\min\text{-}\operatorname{rank}(\omega^0) \ge \min\text{-}\operatorname{rank}(\omega) - 2s \ge 2(q + m - 2)s + 2$, the restriction $\omega^0$ on $H_0$ satisfies the rank hypothesis of $\mathrm{Star}(q', m')$ for every $(q', m')$ with strictly smaller induction parameter $q' + m' \le q + m - 1$. Prove by inner induction on $r = 0, 1, \dots, m + 1$ the asymmetric filtration invariant $\mathrm{Inv}(r)$: there exists $G \in \mathrm{trivQFoldSubmodule}\; q\; m\; \omega_E$ such that $C' := C_0 + G$ satisfies `coeffA (C' I) S = 0` for all $|S| \le r$ and `coeffB (C' I) T = 0` for all $|T| < r$:
   - **Base $r = 0$:** Extracting `coeffA (qfoldWedge ωE C₀) ∅ = 0` yields a $(q, m - 1)$ syzygy on $H_0$ for `A0 I := coeffA (C₀ I) ∅`. Invoking $\mathrm{Star}(q, m - 1)$ (strictly smaller parameter $q + m - 1 < q + m$) and lifting via `lift_trivQFold_A` at $S = \emptyset$ clears `coeffA · ∅` (`|S| ≤ 0`, while `|T| < 0` is vacuous).
   - **Step $r' \Rightarrow r' + 1$ (Stage 1 — eliminate `coeffB · T` for $|T| = r'$):**
     - At $r' = 0$: for each $a \in \mathrm{Fin}\; s$, extracting `coeffA (qfoldWedge ωE C₁) {a} = 0` (using $\mathrm{Star}(q - 1, m)$ on the $s - 1$ forms avoiding $a$ when $q \ge 2$) shows every `coeffB (C₁ I) ∅` lies in $\sum_j \Lambda^{m - 2} \cdot \omega_j^0$; `exists_triv_shift_to_pushMin` shifts `coeffB (C₁ ·) ∅` modulo `trivQFoldSubmodule q m ω0` into `pushMin ω0 F`, `coeffB (qfoldWedge ωE C₁) ∅ = 0` gives `qfoldWedge ω0 F = 0`, and $\mathrm{Star}(q + 1, m - 2)$ (strictly smaller parameter $(q + 1) + (m - 2) = q + m - 1 < q + m$) shows $F$ is trivial, hence `coeffB (C₁ ·) ∅ ∈ trivQFoldSubmodule q m ω0`, which `lift_trivQFold_B` at $T = \emptyset$ clears without disturbing `coeffA · ∅`.
     - At $r' \ge 1$: for each $|T| = r'$, extracting `coeffB (qfoldWedge ωE C₁) T = 0` gives a $(q, m - r')$ syzygy on $H_0$; invoking $\mathrm{Star}(q, m - r')$ ($q + m - r' < q + m$) and lifting via `lift_trivQFold_B` clears all $|T| = r'$ while preserving `|S| ≤ r'` and `|T'| < r'`.
   - **Step $r' \Rightarrow r' + 1$ (Stage 2 — eliminate `coeffA · S` for $|S| = r' + 1$):** Now that `coeffB (C₂ ·) T = 0` for all $|T| \le r'$, extracting `coeffA (qfoldWedge ωE C₂) S = 0` for each $|S| = r' + 1$ gives a $(q, m - 1 - (r' + 1))$ syzygy on $H_0$; invoking $\mathrm{Star}(q, m - 1 - (r' + 1))$ ($< q + m$) and lifting via `lift_trivQFold_A` clears all $|S| = r' + 1$ while keeping all `coeffB` slices $|T| \le r'$ zero.
   - At $r = m + 1$, homogeneity of degree $m$ forces every `coeffA` and `coeffB` slice of $C_0 + G$ to vanish, proving $C_0 = G \in \mathrm{trivQFoldSubmodule}\; q\; m\; \omega_E$. $\square$

### 2.2 Coordinate-Free All-`(s, k)` Rigidity (`exterior_kform_koszul_rigidity_all_s_k`)

Instantiating `exterior_qfold_koszul_rigidity_ext_fin` at $q = 1, m = k$ (where $2(1 + k - 1)s + 2 = 2ks + 2$) and transporting along any basis equivalence $E \simeq \mathbb{F}_2^{\dim E}$ yields: for every finite-dimensional $\mathbb{F}_2$-space $E$, every $s \ge 1$, every $k \ge 1$, and every $\omega : \mathrm{Fin}\; s \to \mathrm{Alt2FormOn}\; E$ with $\min\text{-}\operatorname{rank}(\omega) \ge 2ks + 2$, if $\sum_{i=0}^{s-1} \omega_i \wedge \tau_i = 0$ in $\Lambda^{k+2}(E)$ then:
- for $k = 1$, $\tau_i = 0$ for all $i$;
- for $k \ge 2$, there exists a symmetric matrix of $(k - 2)$-forms $A_{ij} = A_{ji} \in \Lambda^{k-2}(E)$ with $\tau_i = \sum_j A_{ij} \wedge \omega_j$.

### 2.3 Exact `s = 1` Symplectic Koszul Complex & Alternating Kernel Dimension (`finrank_ker_wedgeLeftAlt2_add_two`, `finrank_ker_wedgeLeftAlt2_eq_alt_sum`)

Over $\mathbb{F}_2$, $\omega \wedge \omega = 0$ makes $(\Lambda^*(E), L_\omega)$ with $L_\omega(\tau) = \omega \wedge \tau$ (`wedgeLeftAlt2 ω k`) a genuine cochain complex. Whenever $\operatorname{rank}(\omega) \ge 2(k + 2) + 2$, `exterior_kform_koszul_rigidity_all_s_k` at $s = 1$ proves exactness $\ker(L_\omega : \Lambda^{k+2} \to \Lambda^{k+4}) = \operatorname{im}(L_\omega : \Lambda^k \to \Lambda^{k+2})$. By rank-nullity and `finrank_altFormOn`,
$$\dim \ker_{k+2} + \dim \ker_k \;=\; \dim \operatorname{im}_k + \dim \ker_k \;=\; \binom{\dim E}{k}.$$
Iterating by steps of $2$ from $\dim \ker_0 = \dim \ker_1 = 0$ yields the exact alternating formula for every $k$ with $\operatorname{rank}(\omega) \ge 2k + 2$:
$$\dim_{\mathbb{F}_2} \ker\!\left(\omega \wedge \cdot : \Lambda^k(E) \to \Lambda^{k+2}(E)\right) \;=\; \sum_{j=1}^{\lfloor k / 2 \rfloor} (-1)^{j - 1} \binom{\dim E}{k - 2j}.$$

### 2.4 Universal Pointwise-Sharp Galois Obstruction Family & Exact Dichotomy (`galois_kform_obstruction_family_all_s_k`, `exterior_kform_koszul_exact_dichotomy_all_s_k`)

Fix arbitrary $s \ge 1$ and $k \ge 1$, let $K = \mathrm{GaloisField}\; 2\; s \cong \mathbb{F}_{2^s}$ with an $\mathbb{F}_2$-basis $(b_0, \dots, b_{s-1})$, and let $\lambda := b.\mathrm{coord}\; 0 : K \to_{\mathbb{F}_2} \mathbb{F}_2$ be the nonzero coordinate-0 functional. On $V = K^{2k} \cong \mathbb{F}_2^{2ks}$, define the $K$-bilinear standard symplectic 2-form and the $K$-alternating Lagrangian $k$-form:
$$\Omega(u, v) \;=\; \sum_{j=0}^{k-1} (u_{2j} v_{2j+1} + u_{2j+1} v_{2j}), \qquad T(v_0, \dots, v_{k-1}) \;=\; \det_{0 \le a, b < k}\!\bigl(v_a(2b)\bigr).$$
Define the $\mathbb{F}_2$-valued forms via the **dual pairing**:
$$\omega_i(u, v) \;=\; b.\mathrm{coord}\; i\,(\Omega(u, v)), \qquad \tau_i(v_0, \dots, v_{k-1}) \;=\; \lambda\!\bigl(b_i \cdot T(v_0, \dots, v_{k-1})\bigr).$$
(Note that naive same-basis coordinates $b.\mathrm{coord}\; i \circ T$ fail the syzygy identity already at $s = 3, k = 1$; the dual pairing $\lambda(b_i \cdot T)$ is essential for the bilinear contraction identity $\sum_i (b.\mathrm{coord}\; i(x)) \cdot \lambda(b_i y) = \lambda(x y)$.)
1. **Exact uniform rank $2ks$:** For every nonzero $c : \mathrm{Fin}\; s \to \mathbb{F}_2$, $\sum_i c_i \omega_i$ is nondegenerate on $K^{2k}$ because $\Omega$ is $K$-nondegenerate and $x \mapsto \sum_i c_i (b.\mathrm{coord}\; i(x))$ is a nonzero $\mathbb{F}_2$-linear functional on $K$; hence every nonzero combination has exact rank $2ks$.
2. **Exact syzygy $\sum_i \omega_i \wedge \tau_i = 0$:** By the dual-pairing contraction identity,
   $$\sum_{i=0}^{s-1} (\omega_i \wedge \tau_i)(v) \;=\; \lambda\!\bigl((\Omega \wedge_K T)(v)\bigr) \;=\; 0,$$
   because over $K$ every term of $\Omega$ contains an even coordinate $X_{2j}$, while $T = X_0 \wedge_K X_2 \wedge_K \cdots \wedge_K X_{2k-2}$ already contains all $k$ even coordinates, so $\Omega \wedge_K T = 0$ identically!
3. **Strict non-Koszulness:** On the Lagrangian $k$-tuple $(e_0, e_2, \dots, e_{2k-2}) \in (K^{2k})^k$, every $\omega_j$ vanishes pairwise on the span of $\{e_0, e_2, \dots, e_{2k-2}\}$, so every Koszul-trivial sum $\sum_j A_{ij} \wedge \omega_j$ vanishes on $(e_0, e_2, \dots, e_{2k-2})$; meanwhile $T(e_0, e_2, \dots, e_{2k-2}) = 1 \in K$, and picking $k_0$ with $\lambda(b_{k_0}) = 1$ gives $\tau_{k_0}(e_0, e_2, \dots, e_{2k-2}) = 1 \ne 0$.

Packaging positive rigidity (`2ks + 2`) with the universal Galois obstruction (`2ks`) proves `exterior_kform_koszul_exact_dichotomy_all_s_k` for every $s \ge 1, k \ge 1$.

---

## 3. Front B — All-Degree Boolean Bridge & Constant-Degree-`D` Unstructured `(2, d - 2)` Peeling (`ConstDegDCollapse.lean`)

### 3.1 All-Degree `(p, q)` Boolean Derivative Product Law & Surjective ANF Realization

- **`f2DerivIter_mul_eq_wedgeAlt`:** For any $p, q \in \mathbb{N}$ and any $f \in \mathrm{IsDegLe}\; p$, $g \in \mathrm{IsDegLe}\; q$ on an $\mathbb{F}_2$-space $E$, expanding `f2DerivIter` on $f \cdot g$ over all $2^{p+q}$ subsets $S \subseteq \mathrm{Fin}(p + q)$ (`f2DerivIter_mul_sum`) annihilates every subset with $|S| \ne p$ by degree counting, leaving the exact shuffle wedge product
  $$(\Delta_{\mathrm{dirs}}(f \cdot g))(x) \;=\; (\mathrm{topFormOn}\; p\; f\; hf \wedge \mathrm{topFormOn}\; q\; g\; hg)(\mathrm{dirs}).$$
- **`exists_isDegLe_with_topFormOn`:** On finite-dimensional $E \simeq \mathbb{F}_2^N$, every alternating $m$-form $A \in \Lambda^m(E)$ is realized as $\mathrm{topFormOn}\; m\; f\; hf = A$ by the explicit degree-$\le m$ ANF polynomial $\sum_{|S| = m} (\mathrm{toExtAlg}\; A)_S \prod_{i \in S} x_i$.

### 3.2 Uniqueness & Zero-Cut Downward All-Degree Koszul Collapse

- **`linear_quad_sum_unique`:** When $\min\text{-}\operatorname{rank}(\omega_0, \dots, \omega_{s-1}) \ge 2s + 2$ ($\omega_i = \mathrm{polarForm}\; q_i$), $\sum_i (L_i(x) + d_i) q_i(x) = 0$ identically forces $\sum_i \omega_i \wedge L_i = 0$ in $\Lambda^3(E)$, hence $L_i = 0$ by `exterior_kform_koszul_rigidity_all_s_k` ($k = 1$), and then $\sum_i d_i \omega_i = 0$ forces $d_i = 0$.
- **`downward_koszul_collapse_to_deg3`:** Under $\min\text{-}\operatorname{rank}(\omega_0, \dots, \omega_{s-1}) \ge 2(D - 2)s + 2$, strong induction on $k \le D - 2$ collapses any degree-$\le 3$ sum $\sum_i q_i P_i$ ($P_i \in \mathrm{IsDegLe}\; k$) with **zero additional subspace cuts**:
  - For $k \le 1$, each $P_i$ is already affine $L_i + d_i$.
  - For $k \ge 2$, `f2DerivIter_mul_eq_wedgeAlt` gives the $(k + 2)$-form syzygy $\sum_i \omega_i \wedge \mathrm{topFormOn}\; k\; P_i = 0$. Since $\min\text{-}\operatorname{rank}(\omega) \ge 2ks + 2$, `exterior_kform_koszul_rigidity_all_s_k` yields symmetric $A_{ij} = A_{ji} \in \Lambda^{k-2}(E)$ with $\mathrm{topFormOn}\; k\; P_i = \sum_j A_{ij} \wedge \omega_j$. Realizing symmetric polynomials $f_{ij} = f_{ji} \in \mathrm{IsDegLe}(k - 2)$ via `exists_isDegLe_with_topFormOn` and shifting
    $$P'_i \;:=\; P_i + \sum_{j=0}^{s-1} f_{ij} q_j + f_{ii}$$
    leaves $\sum_i q_i P'_i = \sum_i q_i P_i$ identically (because $f_{ij} q_i q_j$ cancels off-diagonally by symmetry in char 2, and $f_{ii} q_i^2 + f_{ii} q_i = 0$ since $q_i^2 = q_i$ over $\mathbb{F}_2$) while strictly dropping every $P'_i$ to $\mathrm{IsDegLe}(k - 1)$! Iterating down to $k = 1$ produces $(L_i, d_i)$ with $\sum_i q_i P_i = \sum_i (L_i + d_i) q_i$ identically.

### 3.3 Constant-Degree-`D` Unstructured `(2, d - 2)` Circuit Collapse & `MM_n` / `f2MatSq` Headlines

- **Semantic predicate & existential gate counting (`IsGoodDeg3Gate`, `nonDeg3GateCount`, `IsDeg3OrUnstructured2DProgram`):** Every gate $g$ of `P : MCProgram N m` must satisfy either:
  1. `IsGoodDeg3Gate P g`: there exist earlier-wire affine combinations $L_1, L_2$ multiplying to wire $N + g$ such that the gate output, $L_1$, and $L_2$ all lie in `IsDegLe 3`; or
  2. an earlier-wire product $L_1 \cdot L_2$ where one factor is in `IsDegLe 2` and the other is in `IsDegLe (D - 2)` (with zero rank cap on either operand).
  Crucially, either branch is allowed regardless of output degree: a degree-$\le 3$ gate can arise from a $\ge 4$-degree factor whose top-degree terms cancel — e.g. over $\mathbb{F}_2$ with $D = 6$ and earlier wires $ab, cd, abcd$, the degree-3 product $(1 + a + ab)(a + cd + abcd) = ab + cd + acd$ qualifies via the `(2, D - 2)` branch. Because `IsGoodDeg3Gate` is existential over earlier wires, `nonDeg3GateCount P` counts a gate toward $t$ if and only if no alternative earlier-wire degree-$\le 3$ factorization exists.
- **`unstructured_const_deg_D_collapse_to_deg3`:** Given $D \ge 4$ and `nonDeg3GateCount P ≤ t`:
  1. Collect the $\le t$ quadratic operands $q_p$ of all non-good gates and peel their alternating polar forms via `peel_alt2_span_to_min_rank_add` (`mult = D - 2`, `bonus = t`) to a subspace $V^* \le \mathbb{F}_2^N$ of codimension $\le (D - 2) \frac{t(t+1)}{2} + t^2$, where the chronological basis $J$ ($|J| = s^* \le t$) satisfies $\min\text{-}\operatorname{rank} \ge 2((D - 2)s^* + t) + 2$.
  2. Cut the $\le t$ affine tails $L_{\mathrm{tail}}(p)$ to pass to $W_1 \le V^*$ (additional codimension $\le t$, preserving $\min\text{-}\operatorname{rank} \ge 2(D - 2)s^* + 2$ on $W_1$).
  3. On $W_1$, every globally `IsDegLe 3` affine wire combination splits into good degree-$\le 3$ wires plus a degree-$\le 3$ sum $\sum_{a \in J} q_a P_a$ ($P_a \in \mathrm{IsDegLe}(D - 2)$). `downward_koszul_collapse_to_deg3` collapses it identically (zero cuts!) to $\sum_{a \in J} (L_a + d_a) q_a$.
  4. Projecting the space `Kdeg3` of degree-$\le 3$ wire combinations onto the $|G_{\mathrm{hi}}| \le t$ non-good gate coordinates has range dimension $d \le t$; cutting the kernel of the evaluation map `evalBasis : W₁ →ₗ (Fin s × Fin d → ZMod 2)` (at most $s \cdot d \le t^2$ linear functionals) passes to $W_2 \le W_1$ of total codimension $\le (D - 2)\frac{t(t+1)}{2} + 2t^2 + t$. Rebuilding the circuit by zeroing non-good gates via `mkMCProgram` gives $P' : \mathrm{MCProgram}\; N\; m$ whose wires all lie in `IsDegLe 3` **on $W_2$**, with `degQuotDimOn P' 2 W₂ ≤ degQuotDim P 2`, reproducing every globally `IsDegLe 3` affine wire combination of $P$ on $W_2$.
- **Headlines (`track39_const_deg_D_unstructured_mm`, `track39_const_deg_D_unstructured_matsq_quarter_nsq`):** Under the computation hypotheses `C.computes (f2MM n)` and `C.computes (f2MatSq n)` respectively, feeding $(W_2, P')$ into `deg3_non_erasure_one_cut_peeling` (`RM3Core.lean`) and the bi-polar tensor-rank bridges (`separable_polarForm_outputs_on_subspace_tensor_rank_le` and `separable_polarForm_matsq_outputs_tensor_rank_le` + `offdiag_diagonal_extraction_beyond_nsq`) proves:
  $$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor\sqrt{d_2(C) + B(D, t)}\rfloor}\right) \;\le\; 3150 \cdot C.\mathrm{mcSize}, \qquad R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{\lfloor n/2 \rfloor - \lfloor\sqrt{d_2(C) + B(D, t)}\rfloor}\right) \;\le\; 3150 \cdot C.\mathrm{mcSize},$$
  where $B(D, t) := (D - 2)\lfloor t(t+1)/2 \rfloor + 2t^2 + t$.

---

## 4. Front C — Cubic × Cubic Degree-6 Rigidity (`Λ³ ∧ Λ³ → Λ⁶`) (`CubicWedgeCubic.lean`)

### 4.1 Exact `(3, 3)` Boolean Bridge (`f2DerivIter_six_cubic_mul_cubic`)

Direct $(p, q) = (3, 3)$ specialization of `f2DerivIter_mul_eq_wedgeAlt`: for any $f, g \in \mathrm{IsDegLe}\; 3$, $\Delta_{\mathrm{dirs}}(f \cdot g)(x) = (\mathrm{topFormOn}\; 3\; f \wedge \mathrm{topFormOn}\; 3\; g)(\mathrm{dirs})$.

### 4.2 Universal `4 ≤ N ≤ 9` Impossibility Wall & `AG(2, 3)` Cartan Subspace

- **`cubic_wedge_cubic_wall_4_to_9`:** For every $4 \le N \le 9$ and every nonzero $\tau \in \Lambda^3(\mathbb{F}_2^N)$, $\dim \ker(\tau \wedge \cdot : \Lambda^3 \to \Lambda^6) \ge 2$:
  - For $4 \le N \le 8$: $\dim \Lambda^3 - \dim \Lambda^6 = \binom{N}{3} - \binom{N}{6} \ge 2$ purely combinatorially.
  - For $N = 9$: $\dim \Lambda^3 = \dim \Lambda^6 = 84$, and via the Poincaré volume pairing $(u, w) \mapsto (u \wedge w \wedge \tau)_{012345678}$, the bilinear form $B_\tau(u, w) := (\tau \wedge u \wedge w)(\mathrm{id})$ on $\Lambda^3(\mathbb{F}_2^9)$ is alternating (since $u \wedge u = 0$ in char 2) and has kernel $\ker(\tau \wedge \cdot)$. By `even_finrank_range_alternating`, $\operatorname{rank}(B_\tau)$ is even, so $\dim \ker(\tau \wedge \cdot) = 84 - \operatorname{rank}(B_\tau)$ is even; since $\tau \in \ker(\tau \wedge \cdot)$ is nonzero (`wedgeAlt_self_three`), $\dim \ker \ge 2$.
  - *Honest boundary:* At $N = 3$, $\dim \Lambda^3(\mathbb{F}_2^3) = 1$, so $\ker(\tau \wedge \cdot) = \Lambda^3$ has dimension $1$ trivially (and $\Lambda^3 = 0$ for $N \le 2$).
- **`ag23_cartan_isotropic_4dim_f2_9`:** The 4 parallel classes of lines in the affine plane $\mathrm{AG}(2, 3)$ on $\{0, \dots, 8\}$ define 4 linearly independent 3-forms $\tau_0, \tau_1, \tau_2, \tau_3 \in \Lambda^3(\mathbb{F}_2^9)$ satisfying $\tau_a \wedge \tau_b = 0$ for all $a, b \in \mathrm{Fin}\; 4$ (each parallel class consists of 3 pairwise disjoint triples, and any two triples from different parallel classes intersect in exactly one point, so their wedge vanishes identically).

### 4.3 Universal Contraction-Rank `≥ 22` Rigidity & Boolean Corollary

- **`cubic_wedge_cubic_koszul_rigidity`:** Let $\tau \in \Lambda^3(E)$ be nonzero on a finite-dimensional $\mathbb{F}_2$-space $E$ with $\operatorname{rank}(\iota_v \tau) \ge 22$ for every nonzero $v \in E$, and suppose $\tau \wedge u = 0$ ($u \in \Lambda^3(E)$).
  1. Contracting $\tau \wedge u = 0$ along any nonzero $v \in E$ yields the 5-form syzygy $\omega \wedge u + \eta \wedge \tau = 0$ (`contractAlt3_wedge33_eq_zero`), where $\omega := \iota_v \tau$ and $\eta := \iota_v u$ are the contractions of $\tau$ and $u$ at the **same** vector $v$.
  2. To prove $\eta \in \{0, \omega\}$, suppose for contradiction that $\eta \ne 0$ and $\eta \ne \omega$, and split at rank $14$:
     - If $\operatorname{rank}(\eta) < 14$ (so $\operatorname{rank}(\eta) = 2r$ with $1 \le r \le 6$), the low-rank contradiction lemma `cubic_wedge_cubic_low_rank_contra` picks an $\eta$-isotropic subspace $I$ of codimension $\le r \le 6$, locates a vector $y_0 + z$ separating $\omega$ from $\eta$ on $I$, and derives a contradiction against $\operatorname{rank}(\iota_w \tau) \ge 22$.
     - If $\operatorname{rank}(\omega + \eta) < 14$, applying `cubic_wedge_cubic_low_rank_contra` to $u' := u + \tau$ (which still satisfies $\tau \wedge u' = 0$ since $\tau \wedge \tau = 0$) yields the same contradiction.
     - Otherwise $\operatorname{rank}(\eta) \ge 14$, $\operatorname{rank}(\omega + \eta) \ge 14$, and $\operatorname{rank}(\omega) \ge 22 \ge 14$, so every nonzero $\mathbb{F}_2$-combination of $(\omega, \eta)$ has rank $\ge 14 = 2 \cdot 3 \cdot 2 + 2$. Applying Front A's `exterior_kform_koszul_rigidity_all_s_k` at $s = 2, k = 3$ to $\omega \wedge u + \eta \wedge \tau = 0$ yields 1-forms $\ell_0, \ell_1$ with $\tau = \ell_0 \wedge \omega + \ell_1 \wedge \eta$. Since $\dim E \ge 22$, there is a nonzero $w \in \ker \ell_0 \cap \ker \ell_1$, on which `finrank_range_contract_wedge12_le_two` gives $\operatorname{rank}(\iota_w(\ell_0 \wedge \omega)) \le 2$ and $\operatorname{rank}(\iota_w(\ell_1 \wedge \eta)) \le 2$, forcing $\operatorname{rank}(\iota_w \tau) \le 4 < 22$, contradiction!
  3. Thus $\iota_v u \in \{0, \iota_v \tau\}$ for every $v \in E$, and additivity of $v \mapsto \iota_v u$ and $v \mapsto \iota_v \tau$ on $v_1, v_2, v_1 + v_2$ forces a single global scalar $c_0 \in \mathbb{F}_2$ with $\iota_v(u + c_0 \tau) = 0$ for every $v \in E$, giving $u = c_0 \tau \in \{0, \tau\}$ and $\dim \ker(\tau \wedge \cdot) = 1$.
- **`cubic_mul_cubic_deg5_koszul_rigidity`:** Combining `f2DerivIter_six_cubic_mul_cubic` with `cubic_wedge_cubic_koszul_rigidity` immediately yields: if $c_1, c_2 \in \mathrm{IsDegLe}\; 3$ and $\mathrm{topFormOn}\; 3\; c_1$ has contraction rank $\ge 22$ everywhere nonzero, then $\mathrm{IsDegLe}\; 5\;(c_1 c_2) \implies \mathrm{IsDegLe}\; 2\; c_2 \lor \mathrm{IsDegLe}\; 2\;(c_1 + c_2)$.

### 4.4 Infinite Non-Vacuity Galois `coord_0(det)` Family (`galois_det3_contraction_rank_exact`, `galois_det3_koszul_rigidity_all_m_ge_11`)

For every $m \ge 1$, let $K = \mathrm{GaloisField}\; 2\; m$ with an $\mathbb{F}_2$-basis $b$ and nonzero coordinate-0 projection $\lambda = b.\mathrm{coord}\; 0 : K \to_{\mathbb{F}_2} \mathbb{F}_2$ (the proof works identically for any nonzero $\mathbb{F}_2$-linear functional on $K$; it does not require the canonical field trace). Define $\tau_m \in \Lambda^3(K^3) \cong \Lambda^3(\mathbb{F}_2^{3m})$ by
$$\tau_m(x, y, z) \;=\; \lambda\!\bigl(\det_K(x, y, z)\bigr).$$
For any nonzero $v \in K^3$, complete $v$ to a $K$-basis $(v, w_1, w_2)$ of $K^3$; then $\iota_v \tau_m$ vanishes on $K \cdot v$ (dimension $m$) and induces the nondegenerate alternating pairing $(a w_1 + b w_2, a' w_1 + b' w_2) \mapsto \lambda((a b' + b a') \det_K(v, w_1, w_2))$ on the $2m$-dimensional complement $K w_1 \oplus K w_2$, giving **exact uniform contraction rank $2m$** for every nonzero $v \in \mathbb{F}_2^{3m}$. Instantiating `cubic_wedge_cubic_koszul_rigidity` for every $m \ge 11$ ($2m \ge 22$, $N = 3m \ge 33$) produces an infinite explicit family of rigid alternating 3-forms with $\dim \ker(\tau_m \wedge \cdot) = 1$.

*Open refinement:* Empirically (`verify_track39.py` Check C.2), `coord_0(det)` already achieves $\dim \ker = 1$ at $m = 4$ ($N = 12$, uniform contraction rank $8$ exhaustively checked on all $4{,}095$ nonzero vectors), and an explicit 9-term 3-form achieves $\dim \ker = 1$ at $N = 10$. Closing the $[8, 22]$ contraction-rank gap remains open.

---

## 5. Complete 21-Theorem Concordance (`Challenge.lean` ↔ `Solution.lean` ↔ `Audit.lean` ↔ `comparator.json`)

| # | Headline Declaration (`UniversalKoszul.*`) | Proof Module | Section |
|---:|---|---|---|
| 1 | `toExtAlg_wedgeAlt` | `ExtAlg.lean` | §1 |
| 2 | `exterior_qfold_koszul_rigidity_ext_fin` | `AllSKDichotomy.lean` | §2.1 |
| 3 | `exterior_kform_koszul_rigidity_all_s_k` | `AllSKDichotomy.lean` | §2.2 |
| 4 | `finrank_ker_wedgeLeftAlt2_add_two` | `AllSKDichotomy.lean` | §2.3 |
| 5 | `finrank_ker_wedgeLeftAlt2_eq_alt_sum` | `AllSKDichotomy.lean` | §2.3 |
| 6 | `galois_kform_obstruction_family_all_s_k` | `AllSKDichotomy.lean` | §2.4 |
| 7 | `exterior_kform_koszul_exact_dichotomy_all_s_k` | `AllSKDichotomy.lean` | §2.4 |
| 8 | `f2DerivIter_mul_eq_wedgeAlt` | `ConstDegDCollapse.lean` | §3.1 |
| 9 | `exists_isDegLe_with_topFormOn` | `ConstDegDCollapse.lean` | §3.1 |
| 10 | `linear_quad_sum_unique` | `ConstDegDCollapse.lean` | §3.2 |
| 11 | `downward_koszul_collapse_to_deg3` | `ConstDegDCollapse.lean` | §3.2 |
| 12 | `unstructured_const_deg_D_collapse_to_deg3` | `ConstDegDCollapse.lean` | §3.3 |
| 13 | `track39_const_deg_D_unstructured_mm` | `ConstDegDCollapse.lean` | §3.3 |
| 14 | `track39_const_deg_D_unstructured_matsq_quarter_nsq` | `ConstDegDCollapse.lean` | §3.3 |
| 15 | `f2DerivIter_six_cubic_mul_cubic` | `CubicWedgeCubic.lean` | §4.1 |
| 16 | `cubic_wedge_cubic_wall_4_to_9` | `CubicWedgeCubic.lean` | §4.2 |
| 17 | `ag23_cartan_isotropic_4dim_f2_9` | `CubicWedgeCubic.lean` | §4.2 |
| 18 | `cubic_wedge_cubic_koszul_rigidity` | `CubicWedgeCubic.lean` | §4.3 |
| 19 | `cubic_mul_cubic_deg5_koszul_rigidity` | `CubicWedgeCubic.lean` | §4.3 |
| 20 | `galois_det3_contraction_rank_exact` | `CubicWedgeCubic.lean` | §4.4 |
| 21 | `galois_det3_koszul_rigidity_all_m_ge_11` | `CubicWedgeCubic.lean` | §4.4 |
