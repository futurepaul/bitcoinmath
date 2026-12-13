# Sketch 63 Full Verbatim Telemetry, Primary-Source Reference Tables, & Lean 4 Audit — `openai/math` [108] ($\Omega(n^3)$ Border Determinantal LB) & [135] (Homogeneous Depth-5 $n^{\Theta(\sqrt{n})}$), Char-2 / `x_i² = x_i` Survival, & Functional `IPS`

- **Executive Synthesis:** [`63-border-det-depth5-and-functional-ips.md`](63-border-det-depth5-and-functional-ips.md)
- **Lean 4.36.0 Module:** [`RhoFloor/BorderDetAndDepth5IpsFloor.lean`](../RhoFloor/BorderDetAndDepth5IpsFloor.lean) (`3,370` lines, `333` declarations, `0 sorry`, `0 native_decide`, `0 warnings`)
- **Reproducible Workbench & Verifier:** [`colab-border-det-depth5-ips/`](colab-border-det-depth5-ips/) (`results.json`: `18,507` bytes `< 500 KB`; [`verify_exact_witnesses.py`](colab-border-det-depth5-ips/verify_exact_witnesses.py): **`ALL 10/10 EXACT WITNESSES PASSED!`**, `0` floats, `0` true-division `/`, pure stdlib)

---

## 1. Primary-Source Forensic Reference Tables (`openai/math` [108] & [135])

Direct inspection of `github.com/openai/math` (sparse blobless checkout in `/tmp/w40b-inspect/`, deleted prior to commit; also verified `CONTENTS.md` has no IPS/Frege entries, with `[107]`, `[112]`, `[116]`, `[126]`, `[138]`, `[378]`, `[379]` covering matrix multiplication, depth-3 Boolean, noncommutative PIT, SDP matching, Subset Sum, ETH, and Euclidean tensor geometry for `VP ≠ VNP`).

### 1.1 `openai/math` [108] — *A cubic lower bound for border determinantal complexity of the permanent* (Sept 24, 2026)

Lean statement files: `lean/ComparatorChallenges/PermanentCubic.lean` (`OAI.PermanentBorder.permanent_cubic_lower_bounds`) and `lean/ComparatorChallenges/SmoothInitialForm.lean` (`OAI.PermanentBorder.smooth_initial_form_lower_bound`).

| Preprint Locator | Mathematical Statement / Engine | Field / Model Assumptions | Char-2 ($\mathbb{F}_2$) & Boolean Quotient (`⟨x_i² - x_i⟩`) Status |
|---|---|---|---|
| `Sec 2`: `Lem 2.1`, `Prop 2.2`, `Thm 2.3` | Affine substitution preserves $\overline{\mathrm{dc}}$; coefficientwise closure equals projective determinant-orbit closure $[z^{n-m}\mathrm{perm}_m] \in \overline{\mathrm{GL}_{n^2}\cdot[\det_n]}$; for smooth homogeneous $G_r \in \mathbb{C}[x_1,\dots,x_d]$ ($r, d \ge 2$), $\overline{\mathrm{dc}}_{\mathbb{C}}(G_r) \ge \frac{(r-1)(d-1)}{4e}$. | $\mathbb{C}$ (complex topology, IFT, smoothness). | **DIES in char 2:** Fermat $r = 2^t$ has $\mathrm{dc}_{\mathbb{F}_2} \le 2^t$ (`fermat_pow2_char2_det_collapse`); smooth cubic $\sum x_i^3$ has $H_G \equiv 0$ & `0` simple polars (`smooth_fermat_cubic_char2_polar_collapse`). **DIES mod $\langle x_i^2 - x_i \rangle$:** `f³` kills $\nabla, H$ over every ring (`zeroOne_cube_kills_grad_and_hessian`). |
| `Sec 3`: `Prop 3.1`, `Cor 3.2` | Exact affine permanent projection $\mathrm{perm}_{11k-2q}(A(X)) = a_0 G_D(X)$ where $G_D(X) = [s^q t^q]\,\mathrm{perm}_k(X + sI + tD)$, $q = \lfloor(k-1)/3\rfloor$, $r = k - 2q$, using 2 count gates + $2k$ signed $3 \times 3$ gadgets $H$ (`perm(H) = -2`), $a_0 = (-2)^{2k}((k-q)!)^4$. | Needs $a_0 \neq 0$ (char $0$, or $p > k - q$ and $p \neq 2$). | **DIES in char 2:** `Φ_w(I, O) ≡ 0 mod 2` across all 16 states (`gadgetH108_collapses_f2`), $a_0 \equiv 0 \pmod 2$, and $\mathrm{perm}_m = \det_m$ has $\mathrm{dc}_{\mathbb{F}_2} = m$. |
| `Sec 4–6`: `Lem 4.1–4.2`, `Prop 4.3`, `Lem 5.1`, `Prop 5.2`, `Prop 6.1`, `Lem 6.3–6.4`, `Prop 6.5` | **Ironic Char-2 Detour:** Over $K = \overline{\mathbb{F}_2}$, $\mathrm{perm}_k = \det_k$ yields plane curve $C_X = V(\det(sI + t\bar{D} + uX))$; $\nabla G_{\bar{D}}(X) = 0 \implies \mathrm{length}(Z_X) \ge T = \binom{q+2}{2} \implies \delta(C_X) \ge T$ (FGvS conductor inequality in arbitrary char) $\implies$ Severi bound (Christ–He–Tyomkin 2023) + $\dim \mathrm{Hilb}_N(C) \le N$ give $\mathrm{codim}\{\nabla G_{\bar{D}} = 0\} \ge T - k$. | Works over $\overline{\mathbb{F}_2}$ *precisely because* $\mathrm{perm}_k = \det_k$! | Used solely as an auxiliary dimension bound for a zero-characteristic lift; does NOT yield a char-2 lower bound (indeed $\overline{\mathrm{dc}}_{\mathbb{F}_2}(\mathrm{perm}_k) = k$!). |
| `Sec 7`: `Lem 7.1`, `Prop 7.2`, `Prop 7.3` | Upper semicontinuity on $\mathrm{Proj}(\mathbb{Z}[\theta][X]/(\nabla G_D))$ transfers $\mathrm{codim} \ge T - k$ to $\mathbb{C}$ (using Euler's identity $r G_D = \sum X_{ij} \partial_{ij} G_D$); general linear section of dim $d = \lfloor k^2 / 100 \rfloor$ gives smooth degree-$r$ form $G$ in $d$ vars (`k ≥ 128`). | $\mathbb{C}$ (general linear section + Bertini/dimension count + $r \neq 0$). | Explains why `[108]` MUST take a **non-multilinear** section: every multilinear homogeneous form of degree $r \ge 3$ is singular at ALL coordinate axes (`multilinear_hom_deg_ge_three_singular_at_axes`)! |
| `Sec 8`: `Lem 8.1`, `Lem 8.2`, `Prop 8.3` | Global top polar count $\mu = r(r-1)^{d-2}$ simple points (`Lem 8.1`); complex IFT preserves simple polars for one nearby exact $\det A$ (`Prop 8.3`); rank-$(n-1)$ adjugate $\mathrm{adj}(A) = \rho p b^\top$ lifts to $\mathbb{P}^{d-1}\times\mathbb{P}^{n-1}\times\mathbb{P}^{n-1}$; excess-tolerant multihomogeneous Bézout bound (`Lem 8.2`) gives $\mu \le B(n, d-2) \le 2^{d-2}\binom{2n-1}{d-1}$. | $\mathbb{C}$ (complex IFT + smooth polar transversality). | Exact combinatorial bound `bezout108_le_two_pow_mul_choose` holds over $\mathbb{N}$; already at $d=5, r=4, n=4$: $\mu = 108 > B(4,3) = 95$ (`bezout108_beats_mignon_ressayre_d5_r4`). Polar transversality **collapses in char 2** (`smooth_fermat_cubic_char2_polar_collapse`). |
| `Sec 9`: `Thm 1.1`, `Cor 9.1–9.3` | $\mathrm{dc}_{\mathbb{C}}(\mathrm{perm}_m) \ge \overline{\mathrm{dc}}_{\mathbb{C}}(\mathrm{perm}_m) \ge \frac{m^3}{5\,529\,600\,e}$ ($m \ge 1408$); same $\Omega(m^3)$ for ABP vertices/edges & fixed-budget border ABPs; `Cor 9.3` applies to lowest nonzero Taylor term $G_r$ of any inhomogeneous $g$. | $\mathbb{C}$ only. | Transfers cleanly to semantically multilinear exact & border `Det-IPS_LIN` / `VBP-IPS_LIN` over $\mathbb{C}$ via our **Sign-Flip Trick** (`signFlip_ipsLin_extracts_target_initial_form`) with zero constant-subtraction loss! |

### 1.2 `openai/math` [135] — *Homogeneous depth-five lower bounds for iterated matrix multiplication* (Sept 25, 2026)

Lean statement file: `lean/ComparatorChallenges/DepthFive.lean` (`OAI.Problem335.Depth5Circuit`, `OAI.Problem335.main`), matching the syntactic-homogeneity `ΣΠΣΠΣ` model of [`RhoFloor/Depth5ArithFloor.lean`](../RhoFloor/Depth5ArithFloor.lean).

| Preprint Locator | Mathematical Statement / Engine | Field / Model Assumptions | Char-2 ($\mathbb{F}_2$) & Boolean Quotient (`⟨x_i² - x_i⟩`) Status |
|---|---|---|---|
| `Sec 1`: `Thm 1.1` | Every syntactically homogeneous $\Sigma\Pi\Sigma\Pi\Sigma$ circuit (arbitrary fan-in, fan-out, gate sharing, unrestricted bottom linear-form support) over $\mathbb{C}$ computing $\mathrm{IMM}_{n,n}$ has $\ge n^{c\sqrt{n}}$ gates ($c = 1/400$, $n \ge n_0$). | `CharZero` + syntactic homogeneity. | **Breaks** for inhomogeneous Depth-5 (`Prop 3.1` needs $\sum e_j = n$) and char-$p$ target LB when $p$ divides maximal minors. |
| `Sec 2`: `Lem 2.1` | Partition $n$ layers into $k = (n-s)/2$ in $V$ and $m = (n+s)/2$ in $U$ ($s \approx \sqrt{n}$, non-adjacent-$V$ schedule $V U^{\ell_1}\cdots V U^{\ell_k}$). Operator $F_g = g_{[k,m]}(\partial_V, U) : H_V(a)\otimes H_U(b) \to H_V(a-k)\otimes H_U(b+m)$ with $a, b = \Theta(n^{5/2})$, $D = h(v, a) h(u, b)$. | Definition valid over **every** `CommRing K` (`diffMulOp`). | In char 2, ordinary $\partial_V$ annihilates all Frobenius squares (`diffMulOp_kills_frobenius_square_f2`), and Hasse derivatives break multiplicativity (`hasse_not_multiplicative_char2`). |
| `Sec 3`: `Prop 3.1`, `Lem 3.2–3.3` | **Circuit Upper Bound:** $R(g) \le 2 S^2 D \exp(C\sqrt{n}) n^{-\sqrt{n}/100}$. Uses $T_{Q_1 Q_2} = T_{Q_1} T_{Q_2}$, bidegree decomposition, intermediate-space bottleneck $\prod H_{e_j}$ with integer-degree rounding gaps $|i_j - \lambda e_j|$, expanding at most 1 middle factor of degree $\ge t_0 = n/(4s)$. | **100% CHARACTERISTIC-FREE!** Holds over every field $K$, including $\mathbb{F}_2$ (`diffMulOp_mul`, `finrank_range_comp_le_mid`). | **Survives in char 2** for the circuit upper bound; **survives mod $\langle x_i^2 - x_i \rangle$ at homogeneous degree $D = n$** when paired with $F_g^{\mathrm{ml}} = \mathrm{trunc}_U \circ F_g$ (`diffMulOpML_immune_to_hom_bool_ghost`), **dies** at $D > n$ (`f²`) or inhomogeneous Depth-5. |
| `Sec 4–5`: `Prop 4.1`, `Lem 4.2`, `Lem 5.1` | **Target Lower Bound:** Over $\mathbb{C}$, Bargmann–Fock inner product $\langle z^M, z^M \rangle = M!$ gives PSD $H = F_f^* F_f$ and $R(\mathrm{IMM}_{n,n}) \ge (\mathrm{tr}\, H)^2 / \mathrm{tr}(H^2) \ge D \exp(-C'\sqrt{n})$ via 4-path occupation-moment pairing. | **REQUIRES `CharZero`** (complex inner product + falling factorials $a(a-1)\cdots$ vanish mod $p \le a = \Theta(n^{5/2})$!). | **FAILS in char $p$:** Even at tiny $w = 3, d = 2$ on the **squarefree `0/1` subspace `ML`**, `rk_Q = 9` drops to **`rk_F2 = 8`** (`imm32_ml_mod2_kernel_witness`); full space drops `18 → 8` (`p = 2`) and `IMM(2,2)` `a=3,b=1` drops `8 → 4` (`p = 3`)! |
| `Sec 6`: `Cor 6.1`, `Prop 6.2` | `Cor 6.1`: transfers $n^{\sqrt{n}/400}$ to **every** char-0 field with field-independent $n_0$ via integer minors. `Prop 6.2`: over **every** field ($n \ge 2$), block expansion ($t = \lceil\sqrt{n}\rceil$) achieves $\le 2n^3 + rn^2 + rn^{t+1} + n^{r-1} + 1 \le n^{\sqrt{n}+4}$ gates. | `Cor 6.1`: `CharZero`. `Prop 6.2`: **all fields**. | Transfers to graded / homogeneous-slice semantically multilinear Depth-5 `IPS_LIN` over every char-0 field via `signFlip_ipsLin_extracts_target_initial_form`. |

---

## 2. Verbatim Python Telemetry (`sketches/colab-border-det-depth5-ips/results.json`)

### 2.1 Exp 1 — `[108]` Gadget `H`, Bézout Separation, Char-2 Mignon–Ressayre (`Det_n` & `HC_n`), & `Det_n - 1`

#### A. `[108]` Prop. 3.1 `3 × 3` Equality Gadget $H$ (`w_test = 5`)
- $H = \begin{pmatrix}-1&-1&1\\-1&-1&1\\1&1&1\end{pmatrix}$, $\mathrm{perm}(H) = -2$.
- Exact `16`-state completion table $\Phi_w(I, O)$ over $\mathbb{Z}$:
  - `I = [], O = []`: **`-2`**
  - `I = [0, 1], O = [0, 1]`: **`-2w = -10`**
  - All other `14` boundary states `(I, O)`: **`0`** identically.
- Over $\mathbb{F}_2$: **`table_f2_all_zero = true`** (`16/16` states vanish identically!).

#### B. `[108]` Multihomogeneous Bézout Bound vs. Smooth Polar Count $\mu = r(r-1)^{d-2}$ & Mignon–Ressayre
| $d$ | $r$ | $h = d - 2$ | Size $n$ | $\mu = r(r-1)^h$ | Exact Bézout $B(n, h)$ | Upper $2^h \binom{2n-1}{h+1}$ | Rules Out Size $n$? | M–R Ceiling $\lceil d/2 \rceil$ |
|---:|---:|---:|---:|---:|---:|---:|:---:|---:|
| 3 | 3 | 1 | 2 | `6` | `3` | `6` | **`True`** | `2` |
| 4 | 3 | 2 | 3 | `12` | `16` | `40` | `False` | `2` |
| 4 | 4 | 2 | 4 | `36` | `52` | `140` | `False` | `2` |
| **5** | **4** | **3** | **4** | **`108`** | **`95`** | `280` | **`True`** *(beats deg `4` & M–R `3`!)* | `3` |
| 5 | 5 | 3 | 5 | `320` | `325` | `1008` | `False` | `3` |
| 6 | 5 | 4 | 6 | `1280` | `2136` | `7392` | `False` | `3` |
| 7 | 5 | 5 | 7 | `5120` | `14504` | `54912` | `False` | `4` |

#### C. Exact $\mathbb{F}_2$-Rank of $H_{\det_n}(\mathrm{diag}(1^r, 0^{n-r}))$ (Universal Char-2 Mignon–Ressayre!)
Every entry has `diag_zero = true` (alternating symmetric) and `le_2n_if_singular = true`:

| $n$ | $r = 0$ | $r = 1$ | $r = 2$ | $r = 3$ | $r = 4$ | $r = 5$ | Max Singular Rank ($r < n$) vs. $2n$ |
|---:|---:|---:|---:|---:|---:|---:|:---:|
| 1 | `0` | `0` | — | — | — | — | `0 ≤ 2` |
| 2 | `4` | `4` | `4` | — | — | — | `4 ≤ 4` |
| 3 | `0` | `4` | `6` | `8` | — | — | `6 ≤ 6` |
| 4 | `0` | `0` | `4` | `8` | `16` | — | `8 ≤ 8` |
| 5 | `0` | `0` | `0` | `4` | `10` | `24` | `10 ≤ 10` |

#### D. Explicit Char-2 `HC_n` Determinantal Lower-Bound Witnesses Over $\mathbb{F}_2$
- **`HC_4` (`hc4ZeroWitness`, $K_4$ minus `0→1, 1→2, 2→3`, `9` edges):** `#HC(ℤ) = 2`, `HC_4(𝔽₂) = 0`, `12 × 12` off-diagonal Hessian row bitmasks `[2144, 928, 2200, 2436, 1092, 643, 17, 2606, 1034, 162, 272, 141]`, exact inverse bitmasks `[2670, 3517, 2363, 3383, 2606, 2527, 2209, 1634, 3630, 401, 394, 383]`, **`hessian_rank_F2 = 12` $\implies \mathrm{dc}_{\mathbb{F}_2}(\mathrm{HC}_4) \ge 6 > 4 = \mathrm{dc}_{\mathbb{F}_2}(\mathrm{Det}_4)$**!
- **`HC_5` ($K_5$ minus `0→1, 1→2, 2→3, 3→4, 4→1`):** `#HC(ℤ) = 6`, `HC_5(𝔽₂) = 0`, **`hessian_rank_F2 = 16` $\implies \mathrm{dc}_{\mathbb{F}_2}(\mathrm{HC}_5) \ge 8 > 5$**!

#### E. Char-2 Smooth Cubic Collapse, `{0,1}` Cube Killer, & `det_n - 1` Constant-Subtraction Obstruction
- Smooth Fermat cubic $\sum_{i=0}^3 x_i^3$: `0` nonzero singular points over $\mathbb{F}_4$, `12` simple polar intersections in char 0, **`0`** in char 2 (`hessian_identically_zero = true`).
- `{0,1}`-valued cube killer `f³`: `zeroOne_cube_killer_16of16 = true` (matches `f` on `16/16` Boolean inputs while annihilating `∇` and `H` at every zero).
- `det_n(X) - 1` at $I_n$:

| $n$ | $\mathrm{rk}_{\mathbb{Q}}(H_{\det_n - 1}(I_n))$ | $\mathrm{dc}_{\mathbb{Q}}(\det_n - 1)$ LB | $\mathrm{rk}_{\mathbb{F}_2}(H_{\det_n - 1}(I_n))$ | $\mathrm{dc}_{\mathbb{F}_2}(\det_n - 1)$ LB |
|---:|---:|---:|---:|---:|
| 2 | `4` | `2` | `4` | `2` |
| 3 | `9` | `5` | `8` *(n - 1 = 2 ≡ 0 mod 2)* | `4` |
| 4 | `16` | `8` | `16` | `8` |
| 5 | `25` | `13` | `24` *(n - 1 = 4 ≡ 0 mod 2)* | `12` |

---

### 2.2 Exp 2 — `[135]` Operator $F_{\mathrm{IMM}}$ Ranks Across $\mathbb{Q}, \mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5$, Squarefree Mod-2 Kernel, & Boolean Cliff

| Instance (`w, d`, `V`, `a, b`) | Full Dim `C × D` | Full `rk_Q` | Full `rk_F2` | Full `rk_F3` | Full `rk_F5` | ML Dim `C × D` | ML `rk_Q` | ML `rk_F2` | ML `rk_F3` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `IMM(2,2) V={0} a=1 b=0` | `2 × 2` | `2` | `2` | `2` | `2` | `2 × 2` | `2` | `2` | `2` |
| `IMM(2,2) V={0} a=2 b=0` | `4 × 3` | `3` | **`1`** | `3` | `3` | `4 × 1` | `1` | `1` | `1` |
| `IMM(2,2) V={0} a=2 b=1` | `6 × 6` | `6` | **`2`** | `6` | `6` | `2 × 2` | `2` | `2` | `2` |
| `IMM(2,2) V={0} a=3 b=1` | `9 × 8` | `8` | **`6`** | **`4`** | `8` | — | — | — | — |
| `IMM(2,3) V={0} a=2 b=1` | `112 × 18` | `18` | **`6`** | `18` | `18` | `40 × 6` | `6` | `6` | `6` |
| `IMM(2,3) V={1} a=2 b=0` | `40 × 10` | `10` | **`6`** | `10` | `10` | `24 × 6` | `6` | `6` | `6` |
| `IMM(2,3) V={0,2} a=2 b=0` | `4 × 10` | `4` | `4` | `4` | `4` | `4 × 6` | `4` | `4` | `4` |
| `IMM(2,3) V={0,2} a=3 b=0` | `16 × 20` | `12` | **`4`** | `12` | `12` | `16 × 4` | `4` | `4` | `4` |
| **`IMM(3,2) V={0} a=2 b=1`** | `18 × 18` | `18` | **`8`** | `18` | `18` | `9 × 9` | **`9`** | **`8`** *(squarefree drop!)* | `9` |
| `IMM(2,4) V={0,2} a=2 b=0` | `21 × 21` | `8` | `8` | `8` | `8` | `15 × 15` | `8` | `8` | `8` |

- **Exact Squarefree `IMM(3,2)` Mod-2 Kernel:** $p = x_0 x_1 y_2 + x_1 x_2 y_0 + x_2 x_0 y_1 \mapsto 2 x_0 y_1 y_2 + 2 x_1 y_0 y_2 + 2 x_2 y_0 y_1$ (`imm32_ml_kernel_img_F2_empty = true`).
- **Hasse Derivative Non-Multiplicativity in Char 2:** $D^{(1)}(D^{(1)}(x^2)) \equiv 0 \pmod 2 \neq 1 \equiv D^{(2)}(x^2) \pmod 2$.
- **Homogeneous Degree-$n$ Boolean Survival & Ghost:** $x_0^2 x_1 - x_0 x_1^2$ vanishes on all `8/8` Boolean points; inclusion–exclusion recovers exact coefficient `7` on `7 x₀ x₁ x₂ + 11 x₀² x₁ - 11 x₀ x₁²`; Frobenius square `IMM(2,2)²` agrees on `16/16` Boolean points over $\mathbb{F}_2$.

---

### 2.3 Exp 3 — Sign-Flip `IPS_LIN` Extraction, Any-Order `roABP-IPS_LIN` Over $\mathbb{F}_2$, & `Mul_n` Audit

#### A. Sign-Flip Single-Axiom Extraction ($F(X, y) = (1 - 2y)M - P(X)$)
| Target $P$ | $n_{\text{vars}}$ | $\deg P$ | $M$ | Unsat All $\{0,1\}^{n+1}$? | Expected $(M^2-1)^{-1}$ ($\mathbb{Q}$) | Low Degrees `0..d-1` = 0 ($\mathbb{Q}$ & $\mathbb{F}_{101}$) | Exact Degree-$d$ Match ($\mathbb{Q}$ & $\mathbb{F}_{101}$) |
|---|---:|---:|---:|:---:|:---:|:---:|:---:|
| `IMM_2_2` | `4` | `2` | `3` | `True` | `1/8` | **`True / True`** | **`True / True`** |
| `IMM_2_3` | `8` | `3` | `5` | `True` | `1/24` | **`True / True`** | **`True / True`** |
| `perm_2` | `4` | `2` | `3` | `True` | `1/8` | **`True / True`** | **`True / True`** |
| `perm_3` | `9` | `3` | `7` | `True` | `1/48` | **`True / True`** | **`True / True`** |

#### B. Fixed-Cut & Order-Oblivious `roABP-IPS_LIN` Over $\mathbb{F}_2$ + Honest Tseitin Control
- Fixed-cut involution $J_{2^m} - I_{2^m}$ over $\mathbb{F}_2$: for $m = 1, 2, 3, 4$, `is_involution_F2 = true`, exact ranks **`2, 4, 8, 16`**, `sat_both = 0` (`sat_F = 2^m`, `sat_G = 2^{2m} - 2^m`), forcing `2^m ≤ 2 m w`.
- Order-oblivious $K_{2m}$ selector system: `m = 1` (`3` vars, `1` edge) and `m = 2` (`10` vars, `6` edges) verified exhaustively unsat over $\mathbb{F}_2$, with universal bound `2^m ≤ 2 m w` across EVERY variable ordering.
- Naive one-hot Tseitin witness control (`m = 3`): **`naive_tseitin_witness_width2_collapse_m3 = true`** (width $\le 2$).

#### C. Boolean `Mul_n` Mignon–Ressayre Hessian Ceiling Over $\mathbb{F}_2$
| Target | Input Vars $2n$ | Bit-by-Bit `(bit: ANF deg, max zero H-rk, dc_F2 LB)` | Universal M–R Ceiling |
|---|---:|---|---:|
| `Mul_2` | `4` | `b0:(2,2,1)`, `b1:(2,4,2)`, `b2:(4,2,1)`, `b3:(4,2,1)` | `dc ≥ 2 = n` |
| `Mul_3` | `6` | `b0:(2,2,1)`, `b1:(2,4,2)`, `b2:(4,6,3)`, `b3:(5,6,3)`, `b4:(6,6,3)`, `b5:(5,4,2)` | `dc ≥ 3 = n` |
| `Mul_4` | `8` | `b0:(2,2,1)`, `b1:(2,4,2)`, `b2:(4,6,3)`, `b3:(5,8,4)`, `b4:(6,8,4)`, `b5:(7,8,4)`, `b6:(7,8,4)`, `b7:(6,6,3)` | `dc ≥ 4 = n` |

---

## 3. Verbatim Python Exact Verifier Output (`verify_exact_witnesses.py`)

```text
$ PYTHONDONTWRITEBYTECODE=1 python3 sketches/colab-border-det-depth5-ips/verify_exact_witnesses.py
[V1] PASS: [108] 3x3 gadget H 16-state table exact over Z (-2, -2w, 14 zeros) & 100% zero mod 2
[V2] PASS: [108] multihomogeneous Bezout bound exact; d=5,r=4 gives mu=108 > B(4,3)=95 => dc_bar >= 5
[V3] PASS: Mignon-Ressayre holds over F_2 (rk<=2n); HC_4 witness has H*H_inv=I_12 => dc_F2(HC_4)>=6>4
[V4] PASS: Smooth Fermat char-2 polar collapse, {0,1} f^3 killer, and Det_n-1 Hessian rk=n^2 verified
[V5] PASS: [135] F_IMM char-2 drop exact (IMM(3,2): 18->8 full, 9->8 ML via 2*(...)===0 mod 2)
[V6] PASS: Hasse derivative non-multiplicativity over F_2 exact (0 != 1 on x^2)
[V7] PASS: Homogeneous degree-n inclusion-exclusion survival & deg-3 Boolean ghost verified
[V8] PASS: Sign-flip IPS_LIN extraction exact over Q & F_101 for perm_2, perm_3, IMM_2_2, IMM_2_3
[V9] PASS: Any-order split roABP-IPS_LIN over F_2 exact involution rk=2^m (m=1..6) & Tseitin width-2 control
[V10] PASS: Boolean Mul_n Hessian ceiling verified & verifier AST-clean (0 floats, 0 true-divs)
ALL 10/10 EXACT WITNESSES PASSED!
```

---

## 4. Verbatim Lean 4.36.0 Build & Axiom Audit Logs

### 4.1 Clean Zero-Warning Build
```text
$ LEAN_NUM_THREADS=2 taskset -c 0-3 lake build RhoFloor.BorderDetAndDepth5IpsFloor
Build completed successfully (5072 jobs).
```

### 4.2 Repository-Standard `lake exe axioms` Audit
```text
$ LEAN_NUM_THREADS=2 taskset -c 0-3 lake exe axioms RhoFloor.BorderDetAndDepth5IpsFloor
RhoFloor.BorderDetAndDepth5IpsFloor: 333 decls checked, bad=0
TOTAL: 1 modules, 333 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

### 4.3 Verbatim `#print axioms` Output for All 26 Headline Theorems
```text
'RhoFloor.BorderDetAndDepth5IpsFloor.mignon_ressayre_hessian_lb_any_field' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BorderDetAndDepth5IpsFloor.hc4_exact_det_lb_f2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BorderDetAndDepth5IpsFloor.gadgetH108_table_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BorderDetAndDepth5IpsFloor.gadgetH108_collapses_f2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BorderDetAndDepth5IpsFloor.bezout108_le_two_pow_mul_choose' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BorderDetAndDepth5IpsFloor.bezout108_beats_mignon_ressayre_d5_r4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BorderDetAndDepth5IpsFloor.fermat_pow2_char2_det_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BorderDetAndDepth5IpsFloor.smooth_fermat_cubic_char2_polar_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BorderDetAndDepth5IpsFloor.multilinear_hom_deg_ge_three_singular_at_axes' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BorderDetAndDepth5IpsFloor.zeroOne_cube_kills_grad_and_hessian' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BorderDetAndDepth5IpsFloor.detPoly_sub_one_hessian_full_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BorderDetAndDepth5IpsFloor.diffMulOp_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BorderDetAndDepth5IpsFloor.diffMulOp_kills_frobenius_square_f2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BorderDetAndDepth5IpsFloor.imm32_ml_mod2_kernel_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BorderDetAndDepth5IpsFloor.hasse_not_multiplicative_char2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BorderDetAndDepth5IpsFloor.hom_deg3_bool_ghost' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BorderDetAndDepth5IpsFloor.hom_deg_n_multilin_coeff_eq_inclusion_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BorderDetAndDepth5IpsFloor.diffMulOpML_immune_to_hom_bool_ghost' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BorderDetAndDepth5IpsFloor.signFlip_unsat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BorderDetAndDepth5IpsFloor.signFlip_ipsLin_extracts_target_initial_form' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BorderDetAndDepth5IpsFloor.allOnesSubOne_rank_f2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BorderDetAndDepth5IpsFloor.splitEq_roabp_ipsLin_lb_f2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BorderDetAndDepth5IpsFloor.obliviousAxiomsF2_unsat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BorderDetAndDepth5IpsFloor.orderOblivious_roabp_ipsLin_exp_lb_f2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BorderDetAndDepth5IpsFloor.tseitinWitness_collapse_width_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BorderDetAndDepth5IpsFloor.wave40b_border_det_depth5_and_ips_master' depends on axioms: [propext, Classical.choice, Quot.sound]
```
