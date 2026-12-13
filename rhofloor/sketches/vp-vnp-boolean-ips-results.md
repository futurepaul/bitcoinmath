# Sketch 57 Full Verbatim Telemetry, Exact Algebraic Proofs & Lean 4 Audit — `anthropics/formal-math/vp-vnp/` Over $\mathbb{F}_2$ & $\mathbb{F}_p$, Disappearing Ink (`x_i² = x_i`), Functional `IPS` / `roABP-IPS`, & Semaev / `secp256k1` Smart `n = p` Loophole

- **Executive Synthesis:** [`57-vp-vnp-boolean-ips-and-secp-arithmetic.md`](57-vp-vnp-boolean-ips-and-secp-arithmetic.md)
- **Lean 4.36.0 Module:** [`RhoFloor/VpVnpBooleanAndIpsFenceFloor.lean`](../RhoFloor/VpVnpBooleanAndIpsFenceFloor.lean)
- **Workbench & Verifier:** [`colab-vp-vnp-boolean-ips/`](colab-vp-vnp-boolean-ips/) (`results.json`: `29,630` bytes `< 500 KB`; [`verify_exact_witnesses.py`](colab-vp-vnp-boolean-ips/verify_exact_witnesses.py): **`10/10 PASS`**, `0` floats, `0` true-division, pure stdlib)

---

## 1. Primary-Source Forensic Reference Table (`anthropics/formal-math/vp-vnp/`)

Direct inspection of `github.com/anthropics/formal-math/tree/main/vp-vnp` (Lean 4.33.1, Mathlib commit `0df444a360e`, `0 sorry` outside `Challenge.lean`, verified by Lean kernel + `nanoda`, checked in `/tmp/w38b-inspect/` and deleted prior to commit):

| Paper Result (`paper.pdf`) | Exact Lean File & Theorem Name | Mathematical Role & Characteristic-2 / `x_i² = x_i` Status |
|---|---|---|
| Def. 1.3, Thm. 1.1, Cor. 1.2, Thm. 1.4 | `Statement.lean:Computes, perm, hc, MainTheorem, Approximates, MainTheoremApprox, Separation, SeparationClosure` & `Solution.lean` | Formal arithmetic circuits (`MvPolynomial V R`) and Laurent-series border circuits (`MvPolynomial V (LaurentSeries F)`). Proves $s > m^{c(\log_2 m)^{1/3}}$ ($c = 1/1600^2$) for `hc` over **every field** (including $\mathbb{F}_2$) and `perm` for $\mathrm{char}(F) \neq 2$. |
| Def. A.1, Lem. A.2–A.3, Prop. A.5, Thm. A.6 | `Paper/Prices.lean:def_spectral, lem_exponents, lem_hubs, def_price, prop_gauge, thm_duality` | Strassen spectral points $\varphi$ (non-explicit via Zorn's lemma), pseudometric $d_\varphi(u,v) \in [0, 1]$ with $\varphi(\langle q \rangle_{uv}) = q^{d_\varphi(u,v)}$, hub-routing inequality, and Strassen duality. **Characteristic-free.** |
| Prop. B.2–B.3, Thm. C.1, Prop. C.3 | `Paper/Identity.lean:prop_identity`, `Paper/Crossing.lean:prop_crossing`, `Paper/Curvature.lean:thm_cn, prop_space` | **Integer-tensor** crossing-wire identity via Frobenius symbols $\implies$ crossing inequality $\implies$ Bruhat–Tits CN curvature $\implies$ every price embeds in a complete CAT(0) Hadamard space. **Zero division by 2.** |
| Def. D.1, Thm. D.2 | `Paper/Alternative.lean:def_cases, Flat, Contracting, thm_alt` | Over every field $K$, either `Flat K` (all finite Euclidean subsets are prices) or `Contracting K` ($D(\mu) \le s D(1)$ with $s^2 < \mu$ on party-label group $\mathrm{Mat}_\mu(\mathbb{F}_2)$). **Characteristic-free.** |
| Prop. E.1, Cor. E.2 | `Paper/Grids.lean:prop_grid, gridComplete_perm, cor_clauses` | **THE ONLY STEP REQUIRING `2 ≠ 0`!** Uses incidence rows $\frac{1}{2}(A_n + B_n + A_{\sigma n} - C_n)$ and $A_n + B_n - A_{\sigma n} + C_n$ whose product has squarefree part $2(A_n B_n + A_{\sigma n} C_n) \equiv 0 \pmod 2$. Dies in characteristic 2 where `Perm = Det ∈ VP(𝔽₂)`. |
| Prop. M.2, Thm. M.3, Cor. M.4 | `Paper/HcGrid.lean:prop_hc_grid, gridComplete_hc, cor_clauses_hc`, `Nc/Hc/Segments.lean`, `Nc/Hc/Grid.lean`, `Paper/Fields.lean:lem_transfer, thm_allfields, cor_allclasses` | Replaces `prop_grid` with **0/1-entry bidirectional 3-vertex XOR gadgets** (`a ↔ b ↔ c`, `40|I|` vertices, **ZERO division by 2**!). `lem_transfer` reduces any field of characteristic $p$ to $\overline{\mathbb{F}_p}$ via Hilbert's Nullstellensatz. |
| Lem. E.4, Prop. E.5, Prop. E.10, Thm. E.11 | `Paper/Flat.lean:fkl, lem_balanced, prop_flat_lower`, `Paper/Convex.lean`, `Paper/Rate.lean:prop_flat_rate_lengths, thm_flat_rate` | **ARROW `C₁` (BREAKS AT `x_i² = x_i`!):** Extracts `linearPart P` via disjoint multiplicative splits `A ⊔ B = S`. Killed in `+1` gate over $\mathbb{F}_2$ by Frobenius square `f²` (`linearPart(f²) = 0`) and on 1-hot inputs by `F_bool`. |
| Thm. F.6, Thm. G.2, Thm. H.2, Thm. J.4, Lem. K.2–K.3, Thm. K.6–K.7 | `Paper/Groups.lean`, `Laws.lean`, `Tree.lean`, `Cuts.lean`, `LowDeg.lean:line_coeff_eq, lem_lowdeg`, `Scales.lean`, `NoAcc.lean:thm_noacc` | **ARROW `C₂` (BREAKS AT `x_i² = x_i`!):** `lem_lowdeg` extracts `∑_{i ≤ d} homogeneousComponent i p` via formal scaling `X_v ↦ t · u_v` (`line_coeff_eq`). Killed over $\mathbb{F}_2$ by `f²` (for homogeneous `f`) or `f^{2^k}` (`+k` gates for general `f`), and `X² - X ↦ (t² - t) X ≠ 0`. |
| Def. N.1, Lem. N.2–N.3, Prop. N.4, Thm. N.5 | `Paper/Approximate.lean:def_approx, lem_few_approx, exists_cut_off, thm_approx` | Extends BOTH branches to border complexity $\overline{\mathrm{VP}}$ over $K((\varepsilon))$ by cutting off Laurent series to $K[\varepsilon, \varepsilon^{-1}]$. Still formal polynomials — broken identically by `x_i² = x_i`. |

---

## 2. Verbatim Python Telemetry — Exp 1 (`Q1`: Char-2 `HC` vs. `Perm = Det` & `Nc.Hc` XOR Gadgets)

### 2.1 Undirected Simple Graphs (`K_4`, `K_5`, `Prism_6`, `Cube_8`, `2×C_4`, `C_8`)
| Graph | $n$ | $m$ | `#HC` (unoriented) | `#2Factor` | `HC == 2F`? | `#SAT(HC) / 2^m` | `#SAT(2F) / 2^m` | `dirHC(sym)` over $\mathbb{Z}$ | `dirHC(sym) mod 2` |
|---|---:|---:|---:|---:|:---:|---:|---:|---:|:---:|
| `K_4` | 4 | 6 | 3 | 3 | `True` | `10 / 64` | `10 / 64` | 6 | `0` |
| `K_5` | 5 | 10 | 12 | 12 | `True` | `132 / 1024` | `132 / 1024` | 24 | `0` |
| `Prism_6` | 6 | 9 | **3** | **4** | **`False`** | `22 / 512` | `22 / 512` *(differs on 8 inputs!)* | 6 | `0` |
| `Cube_8` | 8 | 12 | **6** | **9** | **`False`** | **`66 / 4096`** | **`88 / 4096`** | 12 | `0` |
| `2×C_4` | 8 | 8 | **0** | **1** | **`False`** | **`0 / 256`** | **`1 / 256`** | 0 | `0` |
| `C_8` | 8 | 8 | **1** | **1** | `True` | **`1 / 256`** | **`1 / 256`** | 2 | `0` |

### 2.2 Directed Generic $n \times n$ Row-Cut $\mathbb{F}_2$-Rank (`HC_n` vs. `Perm_n = Det_n`)
| $n$ | Cut | $\mathrm{rank}_{\mathbb{F}_2}(\mathrm{Perm}_n = \mathrm{Det}_n) = \binom{n}{\lfloor n/2 \rfloor}$ | $\mathrm{rank}_{\mathbb{F}_2}(\mathrm{HC}_n)$ | `HC > Det`? | Per-Crossing-Size Block Ranks `(t: #blocks × rk)` |
|---:|:---:|---:|---:|:---:|---|
| 3 | `1\|2` | `3` | `2` | `False` | `t=0: 1×0`, `t=1: 2×1` |
| 4 | `2\|2` | `6` | `6` | `False` | `t=0: 1×0`, `t=1: 4×1`, `t=2: 1×2` |
| 5 | `2\|3` | `10` | **`12`** | **`True`** | `t=0: 1×0`, `t=1: 6×1`, `t=2: 3×2` |
| 6 | `3\|3` | `20` | **`31`** | **`True`** | `t=0: 1×0`, `t=1: 9×1`, `t=2: 9×2`, `t=3: 1×4` |
| 7 | `3\|4` | `35` | **`64`** | **`True`** | `t=0: 1×0`, `t=1: 12×1`, `t=2: 18×2`, `t=3: 4×4` |
| 8 | `4\|4` | `70` | **`160`** | **`True`** | `t=0: 1×0`, `t=1: 16×1`, `t=2: 36×2`, `t=3: 16×4`, `t=4: 1×8` |

### 2.3 Live Execution of Anthropic's `Nc/Hc/Segments.lean` XOR Gadgets
- **1-XOR 2-segment (`V = 5`):** `HC_5(ℤ) = Perm_5(ℤ) = Det_5(ℤ) = u₀w₁ + u₁w₀` (no detached 2-cycle cover fits on 3 odd vertices).
- **2-XOR parallel-opposite 2-segment (`V = 8`, `xorGadget8`):**
  - Exact 4 nonzero permutations:
    1. `pA1 = [1, 4, 7, 2, 3, 0, 5, 6]`: **`#cycles = 1`** (`[0, 1, 4, 3, 2, 7, 6, 5]`), `sign = -1`, weight `w₀ * u₁`.
    2. `pA2 = [1, 4, 3, 2, 5, 0, 7, 6]`: **`#cycles = 3`** (`[0, 1, 4, 5], [2, 3], [6, 7]`), `sign = -1`, weight `w₀ * u₁`.
    3. `pB1 = [2, 0, 3, 4, 5, 6, 7, 1]`: **`#cycles = 1`** (`[0, 2, 3, 4, 5, 6, 7, 1]`), `sign = -1`, weight `w₁ * u₀`.
    4. `pB2 = [2, 0, 7, 4, 3, 6, 5, 1]`: **`#cycles = 3`** (`[0, 2, 7, 1], [3, 4], [5, 6]`), `sign = -1`, weight `w₁ * u₀`.
  - Result: **`HC_8(ℤ) = HC_8(𝔽₂) = u₀w₁ + u₁w₀`**, while **`Perm_8(ℤ) = 2(u₀w₁ + u₁w₀)`**, **`Det_8(ℤ) = -2(u₀w₁ + u₁w₀)`**, so **`Perm_8(𝔽₂) = Det_8(𝔽₂) = 0`** identically!
- **2-XOR fan-out COPY 3-segment (`V = 9`):** `HC_9(𝔽₂) = u₀v₀w₁ + u₁v₁w₀`.

### 2.4 Flat-Case Euclidean Hub Saving (`Paper/Flat.lean` & `Rate.lean`, $k = 3..8$)
| $k$ | Edges $N = \binom{k}{2}$ | `#Balanced Sets` | Min Crossing Wires $c_{\min}$ | $\frac{2}{9}k^2$ Bound | Min $\|w_S\|^2$ | $\frac{k^3}{9}$ Bound | Path $P_k$ Min Cut |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 3 | 6 | 2 | `18/9 = 2` | `3` | `27/9 = 3` | 1 |
| 4 | 6 | 6 | 4 | `32/9` | `8` | `64/9` | 1 |
| 5 | 10 | 20 | 6 | `50/9` | `15` | `125/9` | 1 |
| 6 | 15 | 50 | 8 | `72/9 = 8` | `24` | `216/9 = 24` | 1 |
| 7 | 21 | 112 | 12 | `98/9` | `42` | `343/9` | 1 |
| 8 | 28 | 224 | 15 | `128/9` | `60` | `512/9` | 1 |

---

## 3. Verbatim Python Telemetry — Exp 2 (`Q2`: Disappearing Ink, `F_bool`, & Zeta–Möbius `roABP` / `IPS_LIN`)

### 3.1 Disappearing-Ink (`x_i² = x_i`) Autopsy & Zeta–Möbius Rank Immunity
| Graph | $n, m$ | `D = n` Ghost `linearPart` Invariant? | `D = n + 1` `e₀` Ghost Killed / Total | 1-Gate Frobenius `HC²` Bool Agree | `linearPart(HC²)` | `lowDeg≤n(HC²)` | Zeta–Möbius `EvalRk(HC) = EvalRk(HC²) = CoeffRk(HC)` | All Balanced Cuts `HC` Rank | All Balanced Cuts `2F` Rank |
|---|---|---:|---:|---:|---:|---:|---:|:---:|:---:|
| `K_4` | `4, 6` | `True` | `2 / 3` | `64 / 64` | `0` | `0` | **`3 = 3 = 3`** | `[3..3]` | `[3..3]` |
| `K_5` | `5, 10` | `True` | `6 / 12` | `1024 / 1024` | `0` | `0` | **`10 = 10 = 10`** | `[10..12]` | `[10..12]` |
| `Prism_6` | `6, 9` | `True` | `2 / 3` | `512 / 512` | `0` | `0` | **`3 = 3 = 3`** | `[3..3]` | `[3..4]` |
| `Cube_8` | `8, 12` | `True` | `4 / 6` | `4096 / 4096` | `0` | `0` | **`6 = 6 = 6`** | `[5..6]` | `[6..9]` |
| `2×C_4` | `8, 8` | `True` | `0 / 0` | `256 / 256` | `0` | `0` | **`0 = 0 = 0`** | `[0..0]` | `[1..1]` |
| `C_8` | `8, 8` | `True` | `1 / 1` | `256 / 256` | `0` | `0` | **`1 = 1 = 1`** | `[1..1]` | `[1..1]` |

### 3.2 Anthropic `f_{k, 1}` Sub-Linear `F_bool` 1-Hot Collapse & Hadamard Overlap
- **`f_{3,1}` (`12` vars, `64` 1-hot inputs, `2×2` matrix multiplication tensor):** `F_bool` uses **`5` AND gates** (`3` slot-parities + `3` edge equalities combined), matching `f_{3,1}` on **`64 / 64` (`100%`)** 1-hot inputs (`8` ones). Hadamard witness `g · h` has formal degree `6` (`linearPart = 0`) yet matches `f_{3,1}` on **`64 / 64`** 1-hot inputs modulo `⟨x_i² - x_i⟩` (`g` cut-rank `4`, `h` cut-rank `1`, product `4` across every cut).
- **`f_{4,1}` (`32` vars, `4,096` 1-hot inputs):** `F_bool` uses **`9` AND gates**, matching `f_{4,1}` on **`4,096 / 4,096` (`100%`)** 1-hot inputs (`64` ones).

### 3.3 `IPS_LIN` & `roABP` Evaluation-Rank Comparison Over $\mathbb{F}_2$ vs. $\mathbb{F}_{17}$
- **Single `Goldreich4` predicate ($x_0 + x_1 + x_2 x_3$):** `2|2` $\mathbb{F}_2$-evaluation ranks `[2, 3, 3]`.
- **4-Clause 8-Var `Goldreich4` Indicator:** across all `35` balanced `4|4` cuts, $\mathbb{F}_2$-evaluation rank lies in **`[7..12]`** (out of `16`).
- **`Tseitin_K4` over $\mathbb{F}_2$:** sum of the `4` vertex axioms is identically **`{'1': 1}`** (`IPS_LIN` degree `1`, `roABP-IPS_LIN` width `1` — trivially easy control!).
- **`SubsetSum` over $\mathbb{F}_2$ ($n = 4$):** out of all $2^5 = 32$ affine linear polynomials over $\mathbb{F}_2^4$, **EXACTLY `1`** is unsatisfiable on $\{0, 1\}^4$ — the constant `1` (**`0` non-constant unsatisfiable linear axioms!**), confirming total degeneracy of single-axiom FSTW21 `1/f` over $\mathbb{F}_2$.
- **`SubsetSum` over $\mathbb{F}_{17}$ ($n = 4$, $x_0 + 2x_1 + 4x_2 + 8x_3 - 16 = 0$):** FSTW21 functional inverse $1/f \bmod 17$ attains **EXACT FULL RANK `[4, 4, 4]`** across all three `2|2` cuts!
- **Directed $4 \times 4$ `HC_4` vs. `Det_4` (`16` vars):** canonical `2-row | 2-row` cut: `Det = 6, HC = 6`; `2-col | 2-col` cut: `Det = 6, HC = 6`; checkerboard `8|8` cut: `Det = 18, HC = 5` (Zeta–Möbius verified on all `65,536` Boolean points).

---

## 4. Verbatim Python Telemetry — Exp 3 (`Q3`: Semaev `S_3`/`S_4` & Smart `n = p` Loophole)

### 4.1 Exact Symbolic Semaev Weighted Homogeneity
- **$S_3(X_1, X_2, X_3; a, b)$:** `13` monomials over $\mathbb{Z}$, total degree `4`, individual degrees `[2, 2, 2]`, **strictly weighted-homogeneous of weight `W_3 = 4`** under $\mathrm{wt}(X_i) = 1, \mathrm{wt}(a) = 2, \mathrm{wt}(b) = 3$. Vanishing verified on `y² = x³ + 7 (mod 43)`: **`40/40`**.
- **$S_4(X_1, X_2, X_3, X_4; a, b)$:** `540` monomials over $\mathbb{Z}$, total degree `12`, individual degrees `[4, 4, 4, 4]`, **strictly weighted-homogeneous of weight `W_4 = 12`**. Vanishing verified on `y² = x³ + 7 (mod 43)`: **`14/14`**.
- **General Closed Form ($m \ge 2$):** $W_m = (m - 1) 2^{m - 2}$, yielding $S_m(d^2 a, d^3 b; d X_1, \dots, d X_m) = d^{(m-1)2^{m-2}} S_m(a, b; X_1, \dots, X_m)$ over EVERY commutative ring!

### 4.2 Smart $n = p$ Loophole Witness Family 1: `secp256k1`'s OWN Equation $y^2 = x^3 + 7$
| Prime $p$ | Regime | `#E(𝔽_p)` | Anomalous (`#E = p`)? | Pure-Integer Hensel $p$-adic Smart DLOG Verification |
|---:|---|---:|:---:|---|
| `5` | `smooth_weak` | `6 = 2 · 3` | `False` | N/A (Pohlig–Hellman smooth) |
| `43` | `prime_non_anomalous` | `31` (prime) | `False` | Hard prime-order control |
| **`61`** | **`SMART_ANOMALOUS`** | **`61 = p`** | **`True`** | **`60 / 60 PASS`** (lift `A = 61, B = 7 mod 61²`, `φ(G) = 22`) |
| `67` | `prime_non_anomalous` | `79` (prime) | `False` | Hard prime-order control |
| **`127`** | **`SMART_ANOMALOUS_MERSENNE`** ($2^7 - 1$) | **`127 = p`** | **`True`** | **`126 / 126 PASS`** (lift `A = 127, B = 7 mod 127²`, `φ(G) = 19`) |

### 4.3 Smart $n = p$ Loophole Witness Family 2: Same-Prime Quadratic-Twist Pairs (Incl. `P-521` $a = -3$)
| Family / Prime $p$ | Good Curve $E(a, b)$ | `#E` (Prime!) | Twist $d$ | Anomalous Twist $E'(d^2 a, d^3 b)$ | `#E'` (`= p`!) | Hensel Smart DLOG on $E'$ | `S_3` Twist Checks | `S_4` Twist Checks |
|---|---|---:|---:|---|---:|---|---|---|
| `general_p5` (`p = 5`) | `(2, 1)` | **`7`** | `2` | `(3, 3)` | **`5`** | **`4 / 4 PASS`** | `125 / 125` | `256 / 256` |
| `P521_family` (`p = 29, a = -3`) | `(26, 4)` | **`31`** | `2` | `(17, 3)` | **`29`** | **`28 / 28 PASS`** | `125 / 125` | `256 / 256` |
| `P521_family` (`p = 59, a = -3`) | `(56, 9)` | **`61`** | `2` | `(47, 13)` | **`59`** | **`58 / 58 PASS`** | `125 / 125` | `256 / 256` |

### 4.4 Chord-Tangent $O(m)$ `VP` Circuit Upper Bound
- Projective Weierstrass addition uses exact **`14` field multiplications** per addition (`14(m - 1)` total):
  - `y² = x³ + 7 (mod 43)`, $m = 6$: `70` multiplications, exact match with affine sum `(13, 34)`.
  - `y² = x³ + 7 (mod 67)`, $m = 8$: `98` multiplications, exact match with affine sum `(60, 29)`.

---

## 5. Pure-Stdlib Zero-Float Exact Verifier (`verify_exact_witnesses.py`) Verbatim Output

```text
Wrote compact results.json: 29630 bytes (< 500000: True)
=== Wave 38B / Sketch 57: Pure-Stdlib Zero-Float Exact Witness Verifier ===
  PASS  [V1] Directed HC_n vs Perm_n=Det_n row-cut F_2 ranks (n=3..8) & n=4 split
  PASS  [V2] Undirected simple graphs HC vs 2Factor exact monomials & #SAT
  PASS  [V3] Anthropic Nc.Hc 8-vtx 2-XOR gadget: HC_8(F2)!=0 vs Perm_8(F2)=Det_8(F2)=0
  PASS  [V4] Exact integer Flat-Case Euclidean hub-saving bounds (k=3..8) vs Path
  PASS  [V5] Disappearing-ink D=n cliff & 1-gate Frobenius square HC^2 collapse
  PASS  [V6] Anthropic f_{3,1} & f_{4,1} exact F_bool 1-hot sub-linear AND collapse
  PASS  [V7] Exact Zeta-Mobius roABP evaluation-rank immunity to x^2=x ghosts
  PASS  [V8] Exact F_2 IPS_LIN Tseitin=1, SubsetSum F_2 degeneracy vs F_17 rank 4
  PASS  [V9] Exact symbolic Semaev S_3 (wt 4) & S_4 (wt 12) weighted homogeneity
  PASS  [V10] Smart n=p anomalous y^2=x^3+7 (p=61, 127) & P-521 twist identity
ALL 10/10 EXACT CERTIFICATES PASSED (0 floats, 0 true-division, pure stdlib).
AST audit verify_exact_witnesses.py -> floats: [] true_divs: [] imports: ['collections', 'itertools', 'json', 'math', 'os']
```

---

## 6. Native Linux Lean 4.36.0 Build, Axiom Audit & Banned-Token Scan

- **Module:** [`RhoFloor/VpVnpBooleanAndIpsFenceFloor.lean`](../RhoFloor/VpVnpBooleanAndIpsFenceFloor.lean)
- **Size & Structure:** `2,094` lines — `55` public theorems, `17` private helper lemmas, `33` defs/structures/inductives (`292` total Lean declarations checked across the module).
- **Build Command & Verbatim Result:**

```text
$ LEAN_NUM_THREADS=2 taskset -c 0-3 lake build RhoFloor.VpVnpBooleanAndIpsFenceFloor
Build completed successfully (5070 jobs).
```

*(0 errors, 0 warnings.)*

- **Full-Module Axiom & Banned-Token Audit (`lake exe axioms`, `importAll := true`):**

```text
$ LEAN_NUM_THREADS=2 taskset -c 0-3 lake exe axioms RhoFloor.VpVnpBooleanAndIpsFenceFloor
RhoFloor.VpVnpBooleanAndIpsFenceFloor: 292 decls checked, bad=0
TOTAL: 1 modules, 292 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

- **Explicit `#print axioms` Audit on All 32 Headline Theorems (`lake env lean --stdin`):**

```text
'RhoFloor.VpVnpBooleanAndIpsFenceFloor.perm_eq_det_f2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.VpVnpBooleanAndIpsFenceFloor.permPolyF2_eq_detPolyF2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.VpVnpBooleanAndIpsFenceFloor.hcPolyF2_ne_permPolyF2_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.VpVnpBooleanAndIpsFenceFloor.prop_grid_squarefree_vanishes_char2' depends on axioms: [propext, Quot.sound]
'RhoFloor.VpVnpBooleanAndIpsFenceFloor.nc_hc_two_xor_gadget_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.VpVnpBooleanAndIpsFenceFloor.nc_hc_two_xor_gadget_f2_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.VpVnpBooleanAndIpsFenceFloor.setMultilin_mul_disjoint_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.VpVnpBooleanAndIpsFenceFloor.complete_graph_balanced_cut_ge_two_ninths' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.VpVnpBooleanAndIpsFenceFloor.multilinear_top_degree_invariant_mod_boolIdeal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.VpVnpBooleanAndIpsFenceFloor.frobenius_square_boolEquiv_f2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.VpVnpBooleanAndIpsFenceFloor.frobenius_square_computes_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.VpVnpBooleanAndIpsFenceFloor.frobenius_square_kills_multilinear' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.VpVnpBooleanAndIpsFenceFloor.frobenius_iter_kills_positive_low_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.VpVnpBooleanAndIpsFenceFloor.frobenius_square_kills_low_degree_of_homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.VpVnpBooleanAndIpsFenceFloor.ips_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.VpVnpBooleanAndIpsFenceFloor.ipsLin_single_axiom_gives_functional_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.VpVnpBooleanAndIpsFenceFloor.ips_split_system_gives_functional_interpolant' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.VpVnpBooleanAndIpsFenceFloor.ips_f2_single_axiom_degeneracy' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.VpVnpBooleanAndIpsFenceFloor.multilinear_boolEquiv_eq_formal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.VpVnpBooleanAndIpsFenceFloor.semantically_multilinear_functional_lb_transfers' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.VpVnpBooleanAndIpsFenceFloor.boolMobius_mul_boolZeta' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.VpVnpBooleanAndIpsFenceFloor.evalMatrix_rank_immune_to_boolEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.VpVnpBooleanAndIpsFenceFloor.roabp_width_ge_evalMatrix_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.VpVnpBooleanAndIpsFenceFloor.matching_roabp_width_ge_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.VpVnpBooleanAndIpsFenceFloor.tseitin_k4_f2_ipsLin_degree_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.VpVnpBooleanAndIpsFenceFloor.semaevS3_quadratic_twist_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.VpVnpBooleanAndIpsFenceFloor.semaevS4_quadratic_twist_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.VpVnpBooleanAndIpsFenceFloor.semaevS3_cubic_twist_j0_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.VpVnpBooleanAndIpsFenceFloor.semaevS3_circuit_size_twist_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.VpVnpBooleanAndIpsFenceFloor.p5_prime_vs_anomalous_twist_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.VpVnpBooleanAndIpsFenceFloor.secp256k1_eq_anomalous_at_p61_and_p127' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.VpVnpBooleanAndIpsFenceFloor.wave38b_vp_vnp_boolean_ips_and_semaev_master' depends on axioms: [propext, Classical.choice, Quot.sound]
```
