# Complete Mathematical Exposition & 44-Theorem Concordance (`beyond-deg-filtration-and-unary-ec-mc`)

All **44 headline theorems** below are unconditionally formalized and mechanically checked in the Lean 4.36.0 kernel over pure Mathlib4 (`v4.36.0`) in [`BeyondDegUnaryEC/`](./BeyondDegUnaryEC/) and exported through [`Solution.lean`](./Solution.lean), matching [`Challenge.lean`](./Challenge.lean) and [`comparator.json`](./comparator.json) 1-to-1 as audited by [`Audit.lean`](./Audit.lean). Every theorem in [`Solution.lean`](./Solution.lean) depends strictly on `[propext, Classical.choice, Quot.sound]`.

Independent mathematical verification (exact `floor_sum` & dyadic certificate recomputations for Front A, exact `fractions.Fraction` inequality checks and 13 negative controls for Front B, a numerical `p = 103` brute-force sanity check, and Check D.1 package hygiene) is provided in [`verify_track38.py`](./verify_track38.py).

---

## Part I — Front A1: Strictly Beyond Boyar–Find Degree Filtration (`BeyondDegreeCore.lean`)

### 1.1 Circuit Models & Exact `B₂ → MC` Simulation

- **Unrestricted `MCCircuit N m` (`BeyondDegUnaryEC/Defs.lean`):** A straight-line `MCProgram N mcSize` of `mcSize` two-input `AND` gates of arbitrary depth and fan-out, where each gate multiplies two arbitrary $\mathbb{F}_2$-affine linear forms (`MCAffine`) over primary inputs and earlier gate wires, followed by `m` affine output forms (`outputs : Fin m → MCAffine (N + mcSize)`).
  - Promise-domain correctness `C.computesOn P F` requires $\forall x,\, P(x) \to C.\mathrm{eval}(x) = F(x)$; total correctness `C.computes F` requires $\forall x,\, C.\mathrm{eval}(x) = F(x)$.
- **Full 16-Gate `B2Circuit N m` (`BeyondDegUnaryEC/Defs.lean`):** Every gate applies an arbitrary binary operation `op : Bool → Bool → Bool` (`B2Op`). Of the 16 operations, 8 are affine (2 constants, 4 unary projections/negations, `XOR`, `XNOR`) and 8 are nonlinear (`isAndTypeB2Op op = isEssentialB2Op op && !isLinearB2Op op`).
- **Exact Wire-for-Wire Simulation (`b2Circuit_to_mcCircuit`):** Structural induction over `B2Program` compiles every `B2Circuit N m` into a pointwise-equivalent `MCCircuit N m` with the **exact same** `mcSize = B.nonlinearGateCount` on all inputs. Thus every lower bound on `C.mcSize` transfers identically to `B.nonlinearGateCount` for every promise domain $P$.

### 1.2 ANF Degree Filtration (`MC ≥ D + r - 2`, Boyar–Find §3.1 Theorem 5)

Let `F2Fun N := (Fin N → Bool) → ZMod 2`, `monom S x := ∏ i ∈ S, boolToZ2 (x i)`, and `PolyLe N d` be the $\mathbb{F}_2$-span of $\{\mathrm{monom}(S) \mid |S| \le d\}$.

- **Prefix-gate degree (`mcProgram_gate_mem_polyLe`):** Gate $t$ ($0 \le t < g$) of an `MCProgram N g` lies in `PolyLe N (t + 2)` (proved by first-gate peeling induction via `peelFirstGate` and `polyLe_subst_quad`: substituting a quadratic $q \in \mathrm{PolyLe}(N, 2)$ into the last coordinate of any $f \in \mathrm{PolyLe}(N + 1, d)$ lands in $\mathrm{PolyLe}(N, d + 1)$).
- **Coordinate-face annihilation (`faceSum_eq_zero_of_mem_polyLe`):** For a coordinate face `F = ⟨base, free⟩` of dimension `F.dim = |F.free|` and any degree `d < F.dim`, `faceSum F f := ∑ x ∈ facePoints F, f x` vanishes on `PolyLe N d` by coordinate-flip involution on any $j \in F.\mathrm{free} \setminus S$.
- **Degree-filtration bound (`mc_ge_of_face_rowSpan_finrank`, `mc_ge_of_face_full_span`):** On any face $F$ with $F.\mathrm{dim} \ge D \ge 2$ lying inside the promise $P$, all inputs, constants, and the first $D - 2$ `AND` gates ($t < D - 2$, degree $\le D - 1$) vanish under `faceSum F`. Thus each vector `faceRow F func` lies in the $\mathbb{F}_2$-span of the remaining $g - (D - 2)$ gate output masks, forcing $r \le g - (D - 2)$, i.e., **$g \ge D + r - 2$**. This generalizes J. Boyar & M. G. Find (2018, *Theoretical Computer Science* 720:36–46, §3.1 Theorem 5, DOI `10.1016/j.tcs.2018.02.023`), where Theorem 5 explicitly proves the $2n - 3$ instance at $D = n - 1, r = n$.

### 1.3 Universal Top-Degree `D`-Blade Decomposability at Equality (`MC = D + r - 2`)

**Kernel Extraction (`exists_nonzero_prefix_circuit_of_eq_bound`):** Suppose `C : MCCircuit N m` computes `func` on `P` with `C.mcSize = D + m - 2` ($D \ge 2, m \ge 1$). The output-mask coefficients on the last $m - 1$ gates ($t = D - 1, \dots, D + m - 3$) define an $\mathbb{F}_2$-linear map $\Phi : \mathbb{F}_2^m \to \mathbb{F}_2^{m - 1}$. Because $\dim(\mathbb{F}_2^m) = m > m - 1$, there exists a **nonzero** $c : \mathrm{Fin}\,m \to \mathbb{F}_2$ in $\ker \Phi$, so the combined output $\sum_j c_j \cdot \mathrm{func}_j$ agrees on $P$ with a single-output circuit $C'$ using **only the prefix of the first $D - 1$ `AND` gates**.

**Top-Degree `D`-Blade Theorem (`mcProgram_affine_topDegree_blade`, `mcCircuit_topDegree_blade_det`):**
For every `g, N : ℕ`, `P : MCProgram N g`, and `A : MCAffine (N + g)`, there exists a $(g + 1) \times N$ matrix $L : \mathrm{Fin}(g + 1) \to \mathrm{Fin}\,N \to \mathbb{F}_2$ such that
$$\bigl(x \mapsto \mathrm{boolToZ2}(A.\mathrm{eval}(P.\mathrm{evalWires}(x)))\bigr) + \mathrm{linProd}(L) \;\in\; \mathrm{PolyLe}(N, g),$$
where $\mathrm{linProd}(L)(x) := \prod_{r} \sum_{i} L_{r,i} x_i$.

*Proof (first-gate peeling induction on $g$, quantifying simultaneously over all input widths $N$):*
- **Base ($g = 0$):** $A.\mathrm{eval}(P.\mathrm{evalWires}(x))$ is affine over $\mathbb{F}_2$, so its linear part is a $1$-blade $\mathrm{linProd}(L)$ matching it modulo the constant subspace $\mathrm{PolyLe}(N, 0)$.
- **Inductive step ($g + 1$):** Peel the **first** `AND` gate (`peelFirstGate P`), whose output is the quadratic $q(x) = L_1(x) R_1(x) \in \mathrm{PolyLe}(N, 2)$, and replace its wire by a fresh input coordinate $t = x_N$ to obtain a $g$-AND program $P'$ on $N + 1$ inputs $(x, t)$. By the induction hypothesis on $(g, N + 1)$, the output agrees modulo $\mathrm{PolyLe}(N + 1, g)$ with a single $(g + 1)$-blade $\mathrm{linProd}(M)(x, t)$.
  - **Case 1 (column $t$ of $M$ is zero):** Then $\mathrm{linProd}(M)(x, q(x))$ depends only on $x$ and already belongs to $\mathrm{PolyLe}(N, g + 1)$, while substituting $t = q(x)$ into the $\mathrm{PolyLe}(N + 1, g)$ error lands in $\mathrm{PolyLe}(N, g + 1)$ (`polyLe_subst_quad`); the zero $(g + 2)$-blade witnesses the claim.
  - **Case 2 (some row $r_0$ has $M_{r_0, t} = 1$):** Add row $r_0$ to every other row $r \neq r_0$ with $M_{r, t} = 1$ to form $M'$. Over $\mathbb{F}_2$, row addition leaves top-degree face sums invariant (`faceSum_linProd_rowAdd`), so $\mathrm{linProd}(M) + \mathrm{linProd}(M') \in \mathrm{PolyLe}(N + 1, g)$ while isolating $t$ exclusively into row $r_0$. Writing row $r_0$ as $\ell_{r_0}(x) + t$ gives $\mathrm{linProd}(M')(x, t) = \ell_{r_0}(x)\, b(x) + t\, b(x)$, where $b(x) = \prod_{r \neq r_0} \ell_r(x)$ is a decomposable $g$-blade in $x$ alone and $\ell_{r_0}(x) b(x) \in \mathrm{PolyLe}(N, g + 1)$. Substituting $t = L_1(x) R_1(x)$ turns $t\, b(x)$ into a single decomposable $(g + 2)$-blade $\mathrm{linProd}(L)$ (formed by the $g$ rows of $b$ plus the homogeneous linear parts of $L_1$ and $R_1$) modulo $\mathrm{PolyLe}(N, g + 1)$, while the $\mathrm{PolyLe}(N + 1, g)$ error maps into $\mathrm{PolyLe}(N, g + 1)$ via `polyLe_subst_quad`.

Consequently (`mcCircuit_topDegree_blade_det`), for any single-output circuit $C'$ with $C'.\mathrm{mcSize} \le D - 1$ ($D \ge 1$), every $(D + 1)$-face vanishes, and there exists $L : \mathrm{Fin}\,D \to \mathrm{Fin}\,N \to \mathbb{F}_2$ such that on every $D$-face $F$ with bijection $e : \mathrm{Fin}\,D \simeq F.\mathrm{free}$,
$$\mathrm{faceSum}(F, C') = \det\bigl(L_{r, e(c)}\bigr)_{r, c \in \mathrm{Fin}\,D} \in \mathbb{F}_2.$$
(Expanding $\mathrm{linProd}(L)$ into monomials and summing over `facePoints F` kills every non-bijective assignment and leaves $\sum_{\sigma \in S_D} \prod_r L_{r, e(\sigma(r))} = \det(L_{r, e(c)})$ over $\mathbb{F}_2$.) $\square$

### 1.4 Universal 3-Term Plücker & Hodge-Dual `rank ≤ 2` Obstructions (`MC, B₂ NL ≥ D + r - 1`)

Inspired by the sibling exterior-obstruction discovery in `cave-math/geometry/product/README.md` starting at commit `1baba66` (after `a6ccaa8`), we formalize two universal obstructions eliminating the Boyar–Find equality threshold $D + m - 2$:

1. **3-Term Plücker Identity (`plucker_three_term_zero`, `mc_ge_add_sub_one_of_plucker_obstruction`, `b2_nl_ge_add_sub_one_of_plucker_obstruction`):**
   For any $D \times N$ matrix $L$ over $\mathbb{F}_2$ ($D \ge 2$), fix $D - 2$ columns $a$ and 4 columns $v_0, v_1, v_2, v_3$, and let $\mathrm{minor}(p, q) = \det(L|_{a, v_p, v_q})$.
   - If the $D - 2$ columns $\{L_{\cdot, a_t}\}$ are linearly dependent, every $\mathrm{minor}(p, q) = 0$.
   - Otherwise they span a $(D - 2)$-dimensional subspace $W \subseteq \mathbb{F}_2^D$; projecting to the 2-dimensional quotient $\pi : \mathbb{F}_2^D \to \mathbb{F}_2^2$ gives $\mathrm{minor}(p, q) = \det[\pi(v_p), \pi(v_q)] = \pi(v_p)_0 \pi(v_q)_1 + \pi(v_p)_1 \pi(v_q)_0$, and direct algebra over $\mathbb{F}_2$ yields
     $$\mathrm{minor}(0, 1)\mathrm{minor}(2, 3) + \mathrm{minor}(0, 2)\mathrm{minor}(1, 3) + \mathrm{minor}(0, 3)\mathrm{minor}(1, 2) = 0.$$
   Hence if a full-span $D$-face family inside $P$ has the property that every nonzero $c \in \mathbb{F}_2^m \setminus \{0\}$ (whose $(D + 1)$-faces in $P$ vanish) has 6 valid $D$-faces violating the 3-term Plücker identity (`= 1`), then no circuit computing `func` on $P$ can achieve `mcSize = D + m - 2`, forcing **`D + m - 1 ≤ C.mcSize`** and **`D + m - 1 ≤ B.nonlinearGateCount`**.

2. **Hodge-Dual Cross-Matrix Rank-`≤ 2` Obstruction (`hodge_dual_cross_rank_le_two`, `mc_ge_add_sub_one_of_crossDet3_obstruction`, `b2_nl_ge_add_sub_one_of_crossDet3_obstruction`):**
   For $D = N - 2$ ($N \ge 2$) and any $(N - 2) \times N$ matrix $L$ over $\mathbb{F}_2$, consider $T = \mathrm{mulVecLin}\,L : \mathbb{F}_2^N \to \mathbb{F}_2^{N - 2}$. By rank–nullity, $\dim(\ker T) \ge 2$:
   - If $\dim(\ker T) \ge 3$, then $\dim(\mathrm{range}\,T) < N - 2$ and every complementary $(N - 2) \times (N - 2)$ minor vanishes.
   - If $\dim(\ker T) = 2$ with basis $\{u, v\}$, then $\det(L|_{\mathrm{univ} \setminus \{i, j\}}) = 0$ iff there is a nonzero $w \in \ker T$ with $w_i = w_j = 0$, iff $\det\bigl(\begin{smallmatrix}u_i & v_i\\ u_j & v_j\end{smallmatrix}\bigr) = 0$; over $\mathbb{F}_2$, this yields the exact identity $\det(L|_{\mathrm{univ} \setminus \{i, j\}}) = u_i v_j + v_i u_j$.
   Consequently every $3 \times 3$ submatrix of complementary cross-minors has `det3Z2 = 0` (`det3Z2_rank_le_two`), so exhibiting a valid $3 \times 3$ cross-minor of determinant $1$ for every nonzero $c \in \mathbb{F}_2^m \setminus \{0\}$ forces **`(N - 2) + m - 1 ≤ C.mcSize`** and **`(N - 2) + m - 1 ≤ B.nonlinearGateCount`**.

### 1.5 Concrete Separations Strictly Past Boyar–Find

- **Infinite Sharp Family (`beyondSharpTarget_mc_ge_add_sub_one`, $\forall D \ge 2, r \ge 2$):**
  On $N = (D - 2) + 2r$ bits, `beyondSharpTarget D r` maps $(x, u, v) \mapsto (\bigwedge_{t < D - 2} x_t) \wedge (u \cdot_{\mathbb{F}_{2^r}} v)$. Every output bit lies in `PolyLe N D` (so all $(D + 1)$-faces vanish identically and Boyar–Find is hard-capped at $D + r - 2$). Fixing $a_t = x_t$ and varying $(u_i, v_j)$ gives the $r \times r$ pairing matrix $M_{i,j} = \lambda(b_i b_j)$ for the nonzero $\mathbb{F}_2$-linear functional $\lambda(z) = \sum_k c_k b_k^*(z)$. Because $\mathbb{F}_{2^r}$ is a field, $M$ is invertible of size $r \ge 2$, hence has an invertible $2 \times 2$ submatrix $(i_1 \neq i_2, j_1 \neq j_2)$, giving $\mathrm{val}(0, 1) = 0$ and $\mathrm{val}(0, 2)\mathrm{val}(1, 3) + \mathrm{val}(0, 3)\mathrm{val}(1, 2) = 1$. Applying the Plücker obstruction gives **`MC, B₂ NL ≥ D + r - 1`**.
- **Literal Canonical Modular Multiplication (`modMul_253_{mc,b2_nl}_ge_21_on_valid`, `modMul_509_{mc,b2_nl}_ge_24_on_valid`):**
  For $p = 253$ ($n = 8, D = 14, r = 8$) and $p = 509$ ($n = 9, D = 16, r = 9$), omitting any bit $a + 2$ of $x$ and $b + 2$ of $y$ forces $x, y \le 2^n - 1 - 4 < p$, so every $(2n - 2)$-dimensional cross-face lies strictly inside `ValidModMulPair n p`. Pure Core Lean `rfl` certificates in `ExteriorCert.lean` verify the packed cross-matrices (`packedS253`, `packedS509`), full $\mathbb{F}_2$-rank $n$, and explicit $3 \times 3$ rank-3 witnesses (`det3Mod2 = 1`) for all $2^8 - 1 = 255$ and $2^9 - 1 = 511$ nonzero combinations $c$, proving **`MC, B₂ NL ≥ 21`** ($p = 253$, past Boyar–Find $20$) and **`MC, B₂ NL ≥ 24`** ($p = 509$, past Boyar–Find $23$) on canonical valid pairs $0 \le x, y < p$.

---

## Part II — Front A2 & A3: New Modular Multiplication Records (`StripEngine.lean`, `P521Record1053.lean`, `SecpRecord518.lean`)

### 2.1 Shared Quotient-Strip Reciprocity & Zero-Parity `D`-Vector Recurrence (`StripEngine.lean`)

For a rectangular coordinate face `rectFace n w 0 maskY` ($x < 2^w$, $y \subseteq \mathrm{maskY}$), `faceRow` decomposes as $\bigoplus_{y \subseteq \mathrm{maskY}} \mathrm{strip}(y, w)$, where $\mathrm{strip}(y, w)_b = \sum_{x < 2^w} \mathrm{bit}_b((x \cdot y) \bmod p) \in \mathbb{F}_2$.
Partitioning $[0, 2^w)$ by quotient $q = \lfloor x y / p \rfloor \in [0, k]$ ($k = \lfloor (2^w - 1) y / p \rfloor$) splits $\mathrm{strip}(y, w)$ into $k$ complete strips over $[0, p)$ with starting offsets $v_j = (-j p) \bmod y$ plus one partial strip over $[0, \mathrm{lastVal}]$. Threshold-crossing reciprocity (`threshold_reciprocity`) expresses every bit $b \ge 1$ via $\sum_{t = 1}^{\lfloor U / 2^b \rfloor} \lfloor (t \cdot 2^b + y - 1 - v_j) / y \rfloor \bmod 2$, which is evaluated in $O(n)$ bit operations per odd modulus via the top-down zero-parity `D`-vector recurrence (`evalOddD12_sound`).

### 2.2 Literal `NIST P-521` Record: `MC, B₂ NL ≥ 1,053` (`P521Record1053.lean`, `P521Cert15A/B.lean`)

At $k = 15$, consider the $534$-dimensional quarter face $x < 2^{519}$, $y < 2^{15}$ ($519 + 15 = 534$) and its 521 cyclic bit-rotations `p521RotFace15 s` ($s \in \mathrm{Fin}\,521$):
- For every $y = u \cdot 2^e < 2^{15}$ ($u$ odd), multiplication by $2^e \bmod (2^{521} - 1)$ is exact cyclic left bit-rotation by $e$ (`bitZ2_mul_two_pow_mod_p521`).
- `P521Cert15A/B.lean` certifies `p521Tree15 14 0 = p521QuarterVal15` in pure Core Lean (`rfl`, default recursion/heartbeat budgets), independently covering all $2^{15}$ strips.
- Invertibility of the $521 \times 521$ circulant matrix generated by the 521 cyclic bit-rotations of `p521QuarterVal15` (weight $263$) is proved **directly over $\mathbb{F}_2$** by exhibiting the explicit inverse word `p521RotInvMask15` and certifying `combineRot521Tree p521QuarterVal15 p521RotInvMask15 10 0 = 1`, i.e., $a(X) \cdot a^{-1}(X) \equiv 1 \pmod{X^{521} - 1}$ in $\mathbb{F}_2[X] / (X^{521} - 1)$ (`p521_k15_faces_full_span`). *(Odd Hamming weight is necessary but not sufficient for invertibility modulo $X^{521} - 1$; the Lean proof certifies the exact explicit inverse word directly.)*
- Every rotated face `p521RotFace15 s` fixes two consecutive bits of $x$ to `0` (forcing $x < 2^{521} - 1 = p$) and restricts $y < 2^{15} < p$, so every face point satisfies `ValidP521Pair`.
- Applying `mc_ge_of_face_full_span` and `b2_nl_ge_of_face_full_span` yields **`MC, B₂ NL ≥ 534 + 521 - 2 = 1,053`** on promised canonical valid pairs $0 \le x, y < 2^{521} - 1$ (`p521_modMul_{mc,b2_nl}_ge_1053_on_valid` and total counterparts, surpassing Track 28's `1,052`).

### 2.3 Literal Bitcoin `secp256k1` Record: `MC, B₂ NL ≥ 518` (`SecpRecord518.lean`, `SecpCert12A/B.lean`)

At $k = 12$ ($y < 4{,}096$ at $w = 255$, $y < 2{,}048$ at $w = 254$):
- `SecpCert12A/B.lean` certifies complete binary lookup trees `t255_full` ($4{,}096$ strips) and `t254_full` ($2{,}048$ strips) of `secpStripFast12` in pure Core Lean (`rfl`), proved sound via `evalOddD12_sound` (high $256 - e$ bits) and `lowBitsLoop12_sound` (low $e$ bits).
- `secp12_faces_cert` certifies 256 faces `secp256k1Faces12` (`252` at $w = 255$ with $\mathrm{popcount}(m) \ge 9$, `4` at $w = 254$ with $\mathrm{popcount}(m) \ge 10$), all having dimension $w + \mathrm{popcount}(m) \ge 264$ and lying strictly inside `ValidSecp256k1Pair` ($x < 2^{255} < p$, $y < 4{,}096 < p$).
- `secp12_inv_cert` certifies an exact $256 \times 256$ $\mathbb{F}_2$ left inverse $\mathrm{Inv} \cdot M = I_{256}$, proving `secp256k1_k12_faces_full_span` and yielding **`MC, B₂ NL ≥ 264 + 256 - 2 = 518`** on promised canonical valid pairs $0 \le x, y < 2^{256} - 2^{32} - 977$ (`secp256k1_modMul_{mc,b2_nl}_ge_518_on_valid` and total counterparts, surpassing Track 28's `515` by $+3$).

---

## Part III — Front B: Unconditional Arbitrary-Depth `MC`, `B₂`, & Promise-Masked `MAJ ∘ XOR` for Unary `secp256k1` & `NIST P-521` Operations (`UnaryFieldMC.lean`)

### 3.1 Exact Quadratic Gauss Sums, Sharp Elliptic Weil Bounds, & 2-Term Lyapunov Riesz–Weil

1. **Exact Quadratic Gauss Sum Modulus (`norm_sum_stdAddChar_quadratic_eq_sqrt`):** For every odd prime $p \ge 3$ and $a, b \in \mathbb{F}_p$ with $a \neq 0$, writing $S = \sum_{x \in \mathbb{F}_p} \psi_p(a x^2 + b x)$ and expanding $|S|^2 = \sum_{x, y} \psi_p(a(x - y)(x + y) + b(x - y)) = \sum_{h} \psi_p(a h^2 + b h) \sum_y \psi_p(2 a h y) = p$ (since $2a \neq 0$ annihilates all $h \neq 0$) proves **$\|S\| = \sqrt{p}$**.
2. **2-Term Rational Lyapunov Riesz–Weil Transfer (`modulus_walsh_riesz_L1_le_2term_tight`):** Combining `Riesz.trigPoly_modulus_L1_le_grid_L1` ($A = 2^{m+1}, B = c = 2^{m-1}, M = 4 \cdot 2^m$) with `Lyapunov2Term.walshRiesz_dyadic_L1_le_2term` ($\lambda_2 = 1323/1000$, $C_{w,2} = 263/200$) bounds the prime-modulus Walsh–Riesz $L^1$ average:
   - `secp256k1` ($m = 255$): $\sqrt{p}\, L_1 \le \frac{21503}{10000} \cdot 2^{231}$;
   - `NIST P-521` ($m = 520$): $\sqrt{p}\, L_1 \le \frac{6127}{2000} \cdot 2^{470}$.
3. **Walsh-Twisted Exponential Sums (`quad_walsh_twist_le`, `quad_preimage_walsh_twist_le`, `elliptic_aff_walsh_twist_le`):** Discrete Fourier inversion on $\mathbb{F}_p$ couples the Walsh–Riesz $L^1$ average directly with exact quadratic Gauss sums ($\sqrt{p}$) and unconditional sharp elliptic Weil bounds (`TraceWeilFence1B.lean` + `BombieriFence2.lean` + `WeilCharSumEngine.lean`, $\le 4\sqrt{p}$ for $\eta \neq 0$ and $\le 3\sqrt{p}$ for $\eta = 0, \xi \neq 0$, plus Hasse bound $|\#E_{\mathrm{aff}}(\mathbb{F}_p) - p| \le 2\sqrt{p}$ certified unconditionally from `secp256k1_n_prime`, `p521_n_prime` via 27-step ECPP, and `shortWeierstrass_cofactor_one_card_and_sum`).

### 3.2 Tiny-Band Bridge for Literal `bit_255` on Bitcoin `secp256k1` (`secp_bit255_band_sin_le`)

On `NIST P-521` ($p = 2^{521} - 1$), $y \ge 2^{520} \iff 2y > p$ is exact. On Bitcoin `secp256k1` ($p = 2^{256} - 2^{32} - 977$), $p/2 < 2^{255}$ leaves a tiny band $p < 2y < 2^{256}$ of width $(2^{32} + 977)/2$ where $\sin(2\pi y / p)$ disagrees in sign with $\mathrm{bit}_{255}(y)$.
- On this band, $0 < 2y - p < 2^{32} + 977$, so $|\sin(2\pi y / p)| = \sin(\pi (2y - p)/p) \le 4(2^{32} + 977)/p \le 2^{-220}$ (`secp_bit255_band_sin_le`).
- Summing over all inputs adds at most $2^{256} \cdot 2^{-220} = 2^{36}$ to the weighted sum — over $190$ bits below the main signal $2^{255}$ — absorbed inside $10^{-6} \cdot 2^{231}$ rational slack across all three `secp256k1` unary families.

### 3.3 Twin-Invariant Paired-Sine Minorant & Single-Bit Flagships (`MC`, `B₂`, & Promise-Masked `MAJ ∘ XOR`)

For any odd $p \ge 5$, `paired_sine_minorant` establishes:
1. $0 \le \mathrm{pairedSineMinor}(p, t) = \sin^2(\pi t/p)\sin^2(2\pi t/p)$,
2. $\mathrm{pairedSineMinor}(p, t) \le (-1)^{[p < 2(\mathrm{evenTwin}\,t).\mathrm{val}]}\,\mathrm{pairedSineAgree}(p, t)$ for all $t \neq 0$,
3. Exact 4-character expansion of `pairedSineAgree` (all 4 frequencies nonzero mod $p$) and exact 7-character expansion of `pairedSineMinor` ($1/4$ DC term plus 6 nonzero frequencies $\pm 1, \pm 2, \pm 3$ with $\ell^1$ coefficient sum $1/2$).

`paired_sine_master_mc_and_maj` combines this minorant with `Riesz.mc_lower_of_weighted_minorant` (arbitrary-depth linear-subspace collapse) and `maj_poly1_lower_of_weighted_minorant` using **promise-masked real targets** (`fun x => if promise x then z2SignR (boolToZ2 (target x)) else 0`), where `ComputedByMajOfPolyDeg 1 s` imposes zero constraint whenever `target x = 0`. Thus off-promise inputs are genuinely unconstrained across **all three** models (`MC`, `B₂`, and `MAJ ∘ XOR`):

- **Unary Modular Squaring `x ↦ x² mod p` (total on `Fin 255 → Bool` / `Fin 520 → Bool`, LSB & literal MSB):**
  - `secp256k1_quad_lsb_floors`, `secp256k1_quad_msb_floors`: **`MC, B₂ NL ≥ 22`**, **`MAJ ∘ XOR ≥ 3,900,000`**.
  - `p521_quad_lsb_floors`, `p521_quad_msb_floors`: **`MC, B₂ NL ≥ 47`**, **`MAJ ∘ XOR ≥ 180,000,000,000,000`**.
- **Unary `QR_p` Modular Square Root (`y ↦ bit_{255/520}(even-√y)` & `y ↦ LSB(small-√y)`, promise-only on nonzero quadratic residues `y < 2^m` via the two-to-one surjection onto nonzero quadratic residues `t ↦ t²` on $\mathbb{F}_p^\times$):**
  - `secp256k1_qr_sqrt_floors`: **`MC, B₂ NL ≥ 21`**, promise-only **`MAJ ∘ XOR ≥ 1,900,000`**.
  - `p521_qr_sqrt_floors`: **`MC, B₂ NL ≥ 46`**, promise-only **`MAJ ∘ XOR ≥ 90,000,000,000,000`**.
- **Forward Bitcoin BIP-340 `lift_x` (`y² = x³ + 7 mod secp_p`) & `NIST P-521` Point Decompression (`y² = x³ - 3x + b₅₂₁ mod p521_p`), promise-only on valid `x < 2^m` with `y ≠ 0`:**
  - `secp256k1_forward_lift_x_floors`: **`MC, B₂ NL ≥ 19`**, promise-only **`MAJ ∘ XOR ≥ 480,000`**.
  - `p521_forward_decompress_floors`: **`MC, B₂ NL ≥ 44`**, promise-only **`MAJ ∘ XOR ≥ 22,000,000,000,000`**.

### 3.4 Multi-Output Low Bits & Canonical Full-Width Unary Squaring (`MC, B₂ NL ≥ 32` & `≥ 95`)

- **Direct Affine-Independence (`mc_ge_d_of_indep_mod_aff`):** If a `d`-output Boolean function $F : (\mathrm{Fin}\,m \to \mathrm{Bool}) \to \mathrm{Fin}\,d \to \mathrm{Bool}$ has output coordinates $\mathbb{F}_2$-linearly independent modulo `affSubspace m`, then any `MCCircuit m d` computing $F$ requires `d ≤ C.mcSize` (if $C.\mathrm{mcSize} < d$, a nonzero output combination kills all gate output masks and therefore lies in `affSubspace m`).
- **Block-Overshoot Identity $Q \cdot 2^d = p + \mathrm{gap}$:** Covering $[0, p)$ by $Q$ full blocks of width $2^d$ satisfying the exact identity $Q \cdot 2^d = p + \mathrm{gap}$:
  - `secp256k1`: $d = 32, Q = 2^{224} - 1, \mathrm{gap} = 977$; and $d = 27, Q = 2^{229} - 2^5, \mathrm{gap} = 977$;
  - `NIST P-521`: $d = 95, Q = 2^{426}, \mathrm{gap} = 1$; and $d = 88, Q = 2^{433}, \mathrm{gap} = 1$,
  and subtracting the $\mathrm{gap}$-element overshoot $[p, Q \cdot 2^d)$ yields uniform correlation bounds $< 2^m$ (for direct affine independence) and $\le 2^{m - 3}$ (for `BiasSharing.sharing_mcCircuit_ge_d_add_m` with $m_{\mathrm{bias}} = 3$).
- **Zero-AND Full-Width Canonical Lifting (`restrictLastFalseProj`):** Restricting the MSB input bit $x_{255} = 0$ (`secp256k1`) or $x_{520} = 0$ (`NIST P-521`) and projecting onto the $d$ low output bits adds **0 `AND` gates**, lifting `MC, B₂ NL ≥ 32` (`secp256k1_quad_low32_and_full_mc_ge_32`) and **`MC, B₂ NL ≥ 95`** (`p521_quad_low95_and_full_mc_ge_95`) to every circuit computing canonical full-width $x \mapsto x^2 \bmod p$ on all inputs $0 \le x < p$, alongside the bias-sharing bounds **`MC, B₂ NL ≥ 30`** (`d = 27`, `secp256k1_quad_low27_track25_sharing_ge_30`) and **`MC, B₂ NL ≥ 91`** (`d = 88`, `p521_quad_low88_track25_sharing_ge_91`).

---

## Complete 44-Theorem Concordance (`Solution.lean` ↔ `Challenge.lean` ↔ `comparator.json`)

| # | Headline Theorem (`BeyondDegUnaryEC.*`) | Proof Module | Mathematical Claim |
|---:|---|---|---|
| 1 | `mcProgram_affine_topDegree_blade` | `BeyondDegreeCore.lean` | Every affine wire combination of a `g`-AND `MCProgram` equals a `(g + 1)`-blade modulo `PolyLe N g` |
| 2 | `mcCircuit_topDegree_blade_det` | `BeyondDegreeCore.lean` | Every `(D - 1)`-AND single-output circuit has `D`-face parities given by `D × D` minors of a `D × N` matrix over `𝔽₂` and vanishing `(D + 1)`-faces |
| 3 | `plucker_three_term_zero` | `BeyondDegreeCore.lean` | Universal 3-term Plücker identity over `𝔽₂` for every `D × N` matrix (`D ≥ 2`) |
| 4 | `hodge_dual_cross_rank_le_two` | `BeyondDegreeCore.lean` | Every complementary `(N - 2) × (N - 2)` minor of an `(N - 2) × N` matrix over `𝔽₂` factors as `u_i v_j + v_i u_j` (rank `≤ 2`) |
| 5 | `mc_ge_add_sub_one_of_plucker_obstruction` | `BeyondDegreeCore.lean` | Universal promise-domain `MC ≥ D + m - 1` from a full-span `D`-face family and 3-term Plücker obstruction |
| 6 | `b2_nl_ge_add_sub_one_of_plucker_obstruction` | `BeyondDegreeCore.lean` | Universal promise-domain `B₂ NL ≥ D + m - 1` via 3-term Plücker obstruction |
| 7 | `mc_ge_add_sub_one_of_crossDet3_obstruction` | `BeyondDegreeCore.lean` | Universal promise-domain `MC ≥ (N - 2) + m - 1` via `3 × 3` complementary cross-determinant obstruction |
| 8 | `b2_nl_ge_add_sub_one_of_crossDet3_obstruction` | `BeyondDegreeCore.lean` | Universal promise-domain `B₂ NL ≥ (N - 2) + m - 1` via `3 × 3` complementary cross-determinant obstruction |
| 9 | `beyondSharpTarget_mc_ge_add_sub_one` | `BeyondDegreeCore.lean` | Infinite separation family (`∀ D ≥ 2, r ≥ 2`): degree `≤ D`, yet `MC, B₂ NL ≥ D + r - 1` strictly past Boyar–Find `D + r - 2` |
| 10 | `modMul_253_mc_ge_21_on_valid` | `BeyondDegreeCore.lean` | Literal `(x * y) mod 253` on canonical valid pairs `0 ≤ x, y < 253`: `MC ≥ 21` (past Boyar–Find `20`) |
| 11 | `modMul_253_b2_nl_ge_21_on_valid` | `BeyondDegreeCore.lean` | Literal `(x * y) mod 253` on canonical valid pairs `0 ≤ x, y < 253`: `B₂ NL ≥ 21` |
| 12 | `modMul_509_mc_ge_24_on_valid` | `BeyondDegreeCore.lean` | Literal `(x * y) mod 509` on canonical valid pairs `0 ≤ x, y < 509`: `MC ≥ 24` (past Boyar–Find `23`) |
| 13 | `modMul_509_b2_nl_ge_24_on_valid` | `BeyondDegreeCore.lean` | Literal `(x * y) mod 509` on canonical valid pairs `0 ≤ x, y < 509`: `B₂ NL ≥ 24` |
| 14 | `p521_k15_faces_full_span` | `P521Record1053.lean` | Full `521`-bit `𝔽₂`-span of the 521 rotated `534`-dim `NIST P-521` faces `p521RotFace15` |
| 15 | `p521_modMul_mc_ge_1053_on_valid` | `P521Record1053.lean` | Literal `NIST P-521` modular multiplication on canonical valid pairs `0 ≤ x, y < 2^521 - 1`: **`MC ≥ 1,053`** |
| 16 | `p521_modMul_mc_ge_1053` | `P521Record1053.lean` | Literal `NIST P-521` modular multiplication (total `(521 + 521)`-bit domain): **`MC ≥ 1,053`** |
| 17 | `p521_modMul_b2_nl_ge_1053_on_valid` | `P521Record1053.lean` | Literal `NIST P-521` modular multiplication on canonical valid pairs `0 ≤ x, y < 2^521 - 1`: **`B₂ NL ≥ 1,053`** |
| 18 | `p521_modMul_b2_nl_ge_1053` | `P521Record1053.lean` | Literal `NIST P-521` modular multiplication (total `(521 + 521)`-bit domain): **`B₂ NL ≥ 1,053`** |
| 19 | `secp256k1_k12_faces_full_span` | `SecpRecord518.lean` | Full `256`-bit `𝔽₂`-span of the 256 `≥ 264`-dim Bitcoin `secp256k1` faces `secp256k1Faces12` |
| 20 | `secp256k1_modMul_mc_ge_518_on_valid` | `SecpRecord518.lean` | Literal Bitcoin `secp256k1` modular multiplication on canonical valid pairs `0 ≤ x, y < secp256k1P`: **`MC ≥ 518`** |
| 21 | `secp256k1_modMul_mc_ge_518` | `SecpRecord518.lean` | Literal Bitcoin `secp256k1` modular multiplication (total `(256 + 256)`-bit domain): **`MC ≥ 518`** |
| 22 | `secp256k1_modMul_b2_nl_ge_518_on_valid` | `SecpRecord518.lean` | Literal Bitcoin `secp256k1` modular multiplication on canonical valid pairs `0 ≤ x, y < secp256k1P`: **`B₂ NL ≥ 518`** |
| 23 | `secp256k1_modMul_b2_nl_ge_518` | `SecpRecord518.lean` | Literal Bitcoin `secp256k1` modular multiplication (total `(256 + 256)`-bit domain): **`B₂ NL ≥ 518`** |
| 24 | `mc_ge_d_of_indep_mod_aff` | `UnaryFieldMC.lean` | Affine-independence lower bound `d ≤ C.mcSize` for `d`-output Boolean maps independent modulo `affSubspace m` |
| 25 | `norm_sum_stdAddChar_quadratic_eq_sqrt` | `UnaryFieldMC.lean` | Exact quadratic Gauss sum modulus `‖∑_{x ∈ 𝔽_p} ψ_p(a x² + b x)‖ = √p` for odd prime `p ≥ 3`, `a ≠ 0` |
| 26 | `quad_walsh_twist_le` | `UnaryFieldMC.lean` | Walsh-twisted quadratic exponential-sum bound `≤ √p · L₁` over `[0, 2^m)` |
| 27 | `quad_preimage_walsh_twist_le` | `UnaryFieldMC.lean` | Walsh-twisted quadratic-preimage exponential-sum and DC bounds over `{t ∈ 𝔽_p : (t²).val < 2^m}` |
| 28 | `elliptic_aff_walsh_twist_le` | `UnaryFieldMC.lean` | Walsh-twisted affine elliptic-curve exponential-sum (`≤ 4√p · L₁`) and DC (`≤ 3√p · L₁ + 2√p`) bounds |
| 29 | `paired_sine_minorant` | `UnaryFieldMC.lean` | Nonnegativity, domination, and exact additive-character expansions of `pairedSineAgree` and `pairedSineMinor` |
| 30 | `paired_sine_master_mc_and_maj` | `UnaryFieldMC.lean` | Master `MCCircuit` and promise-masked `MAJ ∘ XOR` inequalities from Walsh-twisted sums and paired-sine weights |
| 31 | `secp_bit255_band_sin_le` | `UnaryFieldMC.lean` | Pointwise tiny-band bound `|sin(2π y / secp256k1_p)| ≤ 2^{-220}` for `secp256k1_p < 2y < 2^{256}` |
| 32 | `secp256k1_quad_lsb_floors` | `UnaryFieldMC.lean` | Literal `secp256k1` unary squaring LSB: **`MC, B₂ NL ≥ 22`**, **`MAJ ∘ XOR ≥ 3,900,000`** |
| 33 | `secp256k1_quad_msb_floors` | `UnaryFieldMC.lean` | Literal `secp256k1` unary squaring MSB (`bit 255`): **`MC, B₂ NL ≥ 22`**, **`MAJ ∘ XOR ≥ 3,900,000`** |
| 34 | `p521_quad_lsb_floors` | `UnaryFieldMC.lean` | Literal `NIST P-521` unary squaring LSB: **`MC, B₂ NL ≥ 47`**, **`MAJ ∘ XOR ≥ 180,000,000,000,000`** |
| 35 | `p521_quad_msb_floors` | `UnaryFieldMC.lean` | Literal `NIST P-521` unary squaring MSB (`bit 520`): **`MC, B₂ NL ≥ 47`**, **`MAJ ∘ XOR ≥ 180,000,000,000,000`** |
| 36 | `secp256k1_quad_low32_and_full_mc_ge_32` | `UnaryFieldMC.lean` | Literal `secp256k1` `32` low bits & canonical full-width `0 ≤ x < p` unary squaring: **`MC, B₂ NL ≥ 32`** |
| 37 | `secp256k1_quad_low27_track25_sharing_ge_30` | `UnaryFieldMC.lean` | Literal `secp256k1` `27` low bits of unary squaring via bias-sharing (`m_bias = 3`): **`MC, B₂ NL ≥ 30`** |
| 38 | `p521_quad_low95_and_full_mc_ge_95` | `UnaryFieldMC.lean` | Literal `NIST P-521` `95` low bits & canonical full-width `0 ≤ x < p` unary squaring: **`MC, B₂ NL ≥ 95`** |
| 39 | `p521_quad_low88_track25_sharing_ge_91` | `UnaryFieldMC.lean` | Literal `NIST P-521` `88` low bits of unary squaring via bias-sharing (`m_bias = 3`): **`MC, B₂ NL ≥ 91`** |
| 40 | `secp256k1_qr_sqrt_floors` | `UnaryFieldMC.lean` | Literal `secp256k1` `QR_p` square root (`EvenMSB` & `SmallLSB`): promise-only **`MC, B₂ NL ≥ 21`**, **`MAJ ∘ XOR ≥ 1,900,000`** |
| 41 | `p521_qr_sqrt_floors` | `UnaryFieldMC.lean` | Literal `NIST P-521` `QR_p` square root (`EvenMSB` & `SmallLSB`): promise-only **`MC, B₂ NL ≥ 46`**, **`MAJ ∘ XOR ≥ 90,000,000,000,000`** |
| 42 | `secp256k1_forward_lift_x_floors` | `UnaryFieldMC.lean` | Literal Bitcoin BIP-340 forward `lift_x` (`EvenMSB` & `SmallLSB`): promise-only **`MC, B₂ NL ≥ 19`**, **`MAJ ∘ XOR ≥ 480,000`** |
| 43 | `p521_forward_decompress_floors` | `UnaryFieldMC.lean` | Literal `NIST P-521` forward decompression (`EvenMSB` & `SmallLSB`): promise-only **`MC, B₂ NL ≥ 44`**, **`MAJ ∘ XOR ≥ 22,000,000,000,000`** |
| 44 | `track38_master_capstone` | `Solution.lean` | Single zero-hypothesis conjunction bundling all main Front A and Front B circuit lower bounds |

---

## Bibliography & Attribution

- **Boyar & Find (2018):** J. Boyar & M. G. Find, *The multiplicative complexity of vector valued Boolean functions*, Theoretical Computer Science **720**, pp. 36–46, §3.1 Theorem 5 (DOI `10.1016/j.tcs.2018.02.023`).
- **Boyar, Peralta, & Pochuev (2000) / Boyar & Find (2015) / Schnorr (1988, 1989):** Linear-subspace collapse for arbitrary-depth multiplicative complexity and degree-filtration foundations.
- **Sibling exterior-obstruction discovery:** `cave-math/geometry/product/README.md` starting at commit `1baba66` (after `a6ccaa8`).
- **Fouvry & Mauduit (1996):** *Méthodes de crible et fonctions sommes des chiffres*, Acta Arithmetica **77**, pp. 339–351; *Sommes des chiffres et nombres presque premiers*, Math. Ann. **305**, pp. 571–599.
- **Stepanov (1972) / Bombieri (1973):** Elementary polynomial method for exponential sums over finite fields and curves (*Sém. Bourbaki* 430).
- **Goldwasser & Kilian (1986) / Carman:** Elliptic-curve primality proving (`ECPP.lean`, `P521.lean`) certifying `p521_n_prime` inside the Lean 4 kernel.
