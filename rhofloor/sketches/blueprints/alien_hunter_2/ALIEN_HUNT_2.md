# ALIEN HUNT #2 — Executive Debrief: Stress-Testing $\mathcal{M}_{\mathrm{KW}}(f)$ & Coupling Survivors 6 + 7

> **Branch:** `explore/alien-invariant-hunter-2` (cut off `explore/alien-invariant-hunter-1` `e9a8c3b`, **ZERO `.lean` edits**, zero Lean quota)
>
> **Reproducible Pure-Stdlib Probe:** `taskset -c 7 python3 -W error -B probe_alien2.py` (`~9s`, exit `0`, zero warnings, `32/32` top-level `def`s used)
>
> **Companion Proofs & Counterexample Autopsies:** [`IDEAS_AND_KILLS_2.md`](IDEAS_AND_KILLS_2.md)

---

## 0. Executive Verdict (Brutal Honesty First!)

Alien Hunter #1 left us with a clean, ghost-free algebraic arena — the 2-copy $\mathbb{F}_2$-Karchmer–Wigderson affine space
$$\mathcal{M}_{\mathrm{KW}}(f) := \left\{ (\Psi_0, \dots, \Psi_{n-1}) \in \big(\mathbb{F}_2^{2^n \times 2^n}\big)^n \;\middle|\; \sum_{k=0}^{n-1} (x_k \oplus y_k)\,\Psi_k(x, y) = f(x) \oplus f(y) \;\; \forall x, y \right\}$$
— and asked whether its separated-determinantal size `det_KW(f)` (and its coupling with Candidate 6's $\mathbb{F}_2[\varepsilon]/(\varepsilon^2)$ tangent space) can break the $O(n)$ wall for **general `P/poly` circuits**.

**After executing all three killer probes ruthlessly, Candidate 7 splits cleanly down the middle:**

1. **FOR GENERAL `P/poly` CIRCUITS (`det_KW` & Dual-Number Coupling) — HONEST KILL!**
   - **Probe 1 (The $2n$-Wall — FATAL TO UNCOUPLED `det_KW`):** Dropping the 1-copy fixed-point coupling on $\mathbf{a}(x), \mathbf{b}(y)$ collapses separated-determinantal KW size from $\mathrm{MC}(f) = \Theta(2^{n/2})$ all the way down to **$\Theta(n)$** — **even while preserving strict acyclicity ($M, N$ strictly lower-triangular)!** Specifically, **every** Boolean function $f : \{0,1\}^n \to \{0,1\}$ satisfies $\mathrm{det}_{\mathrm{KW}}^{\mathrm{acyc\text{-}free}}(f) \le 2n$ ($t = 2n - 1$) and $\mathrm{det}_{\mathrm{KW}}^{\mathrm{sep\text{-}free}}(f) \le n + 1$, simply by smuggling a single bit $a_T(x) = f(x), b_T(y) = f(y)$ alongside linear equality bits $1 \oplus x_j, y_j$. Meanwhile, restricting entries to be **affine** in $(x, y)$ (even with arbitrary cycles!) drops the model straight into **$\oplus L/\mathrm{poly}$** (`det_KW^{sep-aff}` even drops strictly *below* $\mathrm{MC}(f)$ on `IP_{2m}`, `AND3+AND3`, and `DET_m`, while shared-core `det_KW^{cyclic-aff}` cannot even match depth-2 `MC = 2` `e_3^(4)`!).
   - **Probe 2 (Uncoupled Non-Rank & GCT Obstructions — KILLED BY THE $2n$-WALL + TWO SUBTLE CHAR-2 DISCOVERIES):** Because the uncoupled separated-determinantal variety $\mathcal{V}_{2n-1}^{\mathrm{acyc\text{-}free}}$ intersects $\mathcal{M}_{\mathrm{KW}}(f)$ for *every* $f$ (and its odd-order symmetrization intersects $\mathcal{M}_{\mathrm{KW}}(f)^G$ in size $O(n|G|)$), **no** uncoupled non-rank invariant (3-tensor rank, Möbius/ANF support, commutators, Plücker ideals, or $G$-equivariant GCT on $\mathcal{V}_t^{\mathrm{acyc\text{-}free}}$) can ever prove $t \ge 2n$ for general circuits. Furthermore, over $\mathbb{F}_2$, even-order symmetries like $S_n$ on `MAJ_n`/`MOD3_n` and $S_4$ on `CLIQUE_3(K_4)` have a non-vanishing group-cohomology obstruction $[\mathcal{M}_{\mathrm{KW}}(f)] \in H^1(G, \mathcal{K}_{\mathrm{KW}})$ forcing **$\mathcal{M}_{\mathrm{KW}}(f)^G = \emptyset$**! And minimizing a *decoupled* non-trivial isotypic block rank collapses to $\le 1$ on all `256/256` $C_5$-invariant 5-bit functions!
   - **Probe 3 (Survivors 6 + 7 Dual-Number Coupling — GORGEOUS UNIFICATION, KILLED AS A `P/poly` LOWER BOUND):** We proved that **Candidate 6 is literally the diagonal ($y = x$) of Candidate 7** ($\Psi_k^{(C)}(x, x) \equiv \frac{\partial C}{\partial x_k}(x)$ and the jump to Hamming-1 neighbor $(x, x \oplus e_k)$ is the exact ghost quotient $Q_k^{(C)}(x)$!), verified Jacobi's adjugate-trace differentiation formula over $\mathbb{F}_2[\varepsilon]/(\varepsilon^2)$ identically, discovered a canonical $(4t+1)$-dimensional gate-gauge Lie algebra, and found a razor-sharp reconvergent fan-out switch (`psi_anom`). **Yet** as a `P/poly` lower bound, it fails twice: (a) the input-ghost deflection $Q_i(x)$ **persists** in 2 copies (`MC3_MAJ5_exact`: `20/20` dual $\mathfrak{gl}(5,2)$ vs **`0/20`** true Boolean $\mathfrak{gl}(5,2)$!), and (b) $\dim(T_C \mathcal{V}_t^{\mathrm{circ}}) \le t^2 + (2n-2)t + n$ saturates identically on fan-out-1 chains and heavy reconvergent DAGs (`31 == 31`, `53 == 53`), completely blind to fan-out!

2. **FOR $\mathrm{NC}^1$ / $\oplus L/\mathrm{poly}$ / FAN-OUT-1 `MC` (`rk_KW` & Coupled Equivariant MinRank) — SURVIVES & UPGRADED!**
   - Unlike `det_KW^{acyc-free}`, matrix rank `rk_KW(f)` (and $\mathrm{AGL}(n,2)$-invariant 3-tensor rank `trk_KW(f)`) has **ZERO relabeling loophole**: our $t = 2n - 1$ cheat has exponential rank ($\ge 2^{n-1}$), and *every* $\Psi \in \mathcal{M}_{\mathrm{KW}}(f)$ of rank $r$ compiles directly into an $\mathbb{F}_2$-Span Program of size $\le 2nr$.
   - **NEW SURVIVOR (#8 — Anti-Natural Zero-Loss $C_p$-Equivariant MinRank):** For any odd prime $p$ and any $C_p$-invariant $f : \{0,1\}^p \to \{0,1\}$ (such as `MAJ_p`, `MOD3_p`, or Frobenius-invariant $\mathrm{Tr}_{\mathbb{F}_{2^p}/\mathbb{F}_2}(x^{-1})$ in a normal basis), the **coupled** isotypic MinRank
     $$\mathrm{rk}_{\mathrm{KW}}^{C_p, \max}(f) := \min_{\bar{\Psi} \in \mathcal{M}_{\mathrm{KW}}(f)^{C_p}} \max\!\Big(\mathrm{rk}_{\mathbb{F}_2}(\bar{\Psi}|_{\mathbf{1}}),\; \mathrm{rk}_{\mathbb{F}_{2^{p-1}}}(\bar{\Psi}|_{V_{p-1}})\Big)$$
     satisfies the **Zero-Loss Sandwich** $\frac{1}{p}\,\mathrm{rk}_{\mathrm{KW}}(f) \le \mathrm{rk}_{\mathrm{KW}}^{C_p, \max}(f) \le \mathrm{rk}_{\mathrm{KW}}(f) \le \mathrm{MC}_{\mathrm{formula}}(f) + 1$, is **100% Anti-Natural** (undefined on random functions with $\mathrm{Aut}(f) = \{1\}$), **100% ghost-free**, and reaches $\Omega(2^{p/2}/p^{5/2})$ on typical $C_p$-invariant functions. It is a clean, formalization-ready target for separating `NP` from `NC^1` / `⊕L/poly` — **while honestly NOT breaking Cauchy–Binet for general `P/poly` circuits**.

---

## 1. Updated Alien Fingerprint Scorecard (Round 1 Survivors + Round 2 Mechanisms)

| # | Mechanism / Probe | Breaks `+1/gate` & $O(n)$? | Penalizes Fan-Out $\ge 2$? | Anti-Natural (Blind to Random)? | Survives Projection / Ghosts? | Key Empirical Signal (`probe_alien2.py`) | Verdict |
| :-: | :--- | :---: | :---: | :---: | :---: | :--- | :---: |
| **P1-A** | Uncoupled `det_KW^{acyc-free}` & `det_KW^{sep-free}` *(Relabeling Loophole)* | **NO** (proved $\le 2n$ & $\le n+1$ for ALL $f$!) | **NO** | **NO** | YES | Exact $t=2n-1, s=n+1$ verified on all $n=4,5,6$; beats typical `MC` by $n=8$ (`9<10`) & $n=10$ (`19<24`) | **KILLED** |
| **P1-B** | Per-$k$ Affine Separated `det_KW^{sep-aff}` *(Cyclic Allowed)* | **YES** ($\equiv \oplus L/\mathrm{poly}$, $\Omega(2^{n/2})$) | **NO** ($\oplus L$, not `P/poly`) | NO (MinDet) | **NO** (beats `MC`!) | `IP_6`: `1 << 4`; `AND3+AND3`: `2 << 5`; `DET_3`: `2 << MC+1` (gen `DET_m`: `m-1 << Omega(m^2)`) | **$\equiv \oplus L/\mathrm{poly}$** *(Not `MC`)* |
| **P1-C** | Shared-Core Affine `det_KW^{cyclic-aff}` | **YES** ($\subseteq \oplus L/\mathrm{poly}$) | **NO** | NO | **NO** (too weak!) | Exhaustively `False` at $t=2$ even on `MC=2` `e_3^(4)` and all `MC=3` $n=4$ fns! | **KILLED** *(Too Weak)* |
| **P1-D** | Cyclic Coupled `det_KW^{cyclic-circ}` | **YES** ($\mathrm{MC}_{\mathrm{cyc}} + 1$) | Exact for cyclic `MC` | N/A | YES (when $\det(I-K)\equiv 1$) | Explicit 3-cycle `MUX_4` `1024/1024` exact; `30,000` cyclic trials never beat deg $t+1$ | **VALID GEN.** *(No Loophole)* |
| **P2-A** | Even-Order $G$-Invariant Slice $\mathcal{M}_{\mathrm{KW}}(f)^G$ ($S_n, S_4$) | **EMPTY ($\emptyset$)!** | N/A | YES | N/A | $H^1(G, \mathcal{K}_{\mathrm{KW}}) \ne 0$: `MAJ5` (`140`), `MOD3_5` (`110`), `CLIQUE3_K4` (`122`) obstructed | **KILLED** *(Char-2 Empty)* |
| **P2-B** | Decoupled Isotypic Rank $\min \mathrm{rk}_{\mathbb{F}_{2^{p-1}}}(\bar{\Psi}|_{V_{p-1}})$ | **NO** (collapses to $\le 2$!) | **NO** | YES | YES | Exhaustive `256/256` $C_5$-invariant 5-bit fns solved at rank $\le 1$ by ONE vector `(1,1,1,1,1,1)`! | **KILLED** |
| **P2-C** | Non-Rank $\mathcal{M}_{\mathrm{KW}}$ Invariants (ANF, Commutators, Uncoupled GCT) | **NO for `P/poly`** ($2n$-Wall!) | **NO** | Partial | **NO** (`ANF_nnz` explodes) | `MC4_reconv_n5` `ANF_nnz=2433 > CHEAT_MAJ5=402`; `MAJ5` `comm_rk=0` is `0/25` nilpotency fluke | **KILLED** *(For `P/poly`)* |
| **P2-D** | **Coupled Zero-Loss Equivariant MinRank $\mathrm{rk}_{\mathrm{KW}}^{C_p, \max}(f)$ + `trk_KW`** | **YES for $\mathrm{NC}^1$/$\oplus L$** ($\Omega(2^{p/2}/p^{5/2})$); **NO for `P/poly`** (Cauchy–Binet) | **YES** (`fo-1 <= t+1`, `fo>=2` explodes) | **YES (100%!)** (undefined on random $f$!) | **YES (100% Ghost-Free!)** | `MC3_MAJ5`: `triv=2, V4=3 <= 4`; `MC4_AND5`: `triv=5, V4=4 <= 5`; `CLIQUE3_K4` ($C_3$): `triv=11, V2=9 <= 11` | **SURVIVOR** *($\mathrm{NC}^1$/$\oplus L$ ONLY)* |
| **P3** | **Coupled Survivors 6 + 7 Over $\mathbb{F}_2[\varepsilon]/(\varepsilon^2)$** *(Jacobi Adjugate Tangent $T_C \mathcal{V}_t^{\mathrm{circ}}$)* | **NO** ($\dim T_2 \le t^2+(2n-2)t+n$, blind to fo!) | **Switch YES (`psi_anom`)**, **Dim NO** | N/A | **NO** (`0/20` true $\mathfrak{gl}(5,2)$ on `MAJ5`!) | Diagonal unification `100%` exact; `psi_anom`: `0` on all fo-1 + `ISA6`, `22/44` & `42/70` on reconv; `T2=31==31`, `53==53` | **KILLED AS LB** *(Exact Diagnostic)* |

---

## 2. Exact Structural Characterization of $\mathcal{M}_{\mathrm{KW}}(f)$ & `det_KW`

### 2.1 Probe 1 — The Complete 6-Model `det_KW` Complexity Lattice

Candidate 7 represents a $t$-AND circuit $C$ by the $(t+1)\times(t+1)$ separated determinant
$$\Psi_k^{(C)}(x, y) = \det_{\mathbb{F}_2}\!\begin{pmatrix} \ell_{0,k} & \boldsymbol{\gamma}^T \\ D_{\mathbf{a}(x)} \boldsymbol{\beta}^{(k)} + D_{\mathbf{b}(y)} \boldsymbol{\alpha}^{(k)} & I - D_{\mathbf{a}(x)} N - D_{\mathbf{b}(y)} M \end{pmatrix}.$$
Relaxing its two structural constraints — **(i) 1-copy fixed-point coupling of $(\mathbf{a}, \mathbf{b})$** and **(ii) strict lower-triangularity (acyclicity) of $(M, N)$** — yields a complete 6-model lattice proved in [`IDEAS_AND_KILLS_2.md`](IDEAS_AND_KILLS_2.md) and verified in `probe_alien2.py` `[1A]–[1D]`:

1. **Unconstrained Relabeling Collapse (`[1A]` — Theorem 1A):** Dropping 1-copy coupling collapses **every** Boolean function $f : \{0,1\}^n \to \{0,1\}$ into linear size, **even while enforcing strict acyclicity**:
   $$\frac{n}{2} - O(\log n) \;\le\; \lceil \log_2 \mathrm{rk}_{\mathrm{KW}}(f)\rceil + 1 \;\le\; \mathrm{det}_{\mathrm{KW}}^{\mathrm{acyc\text{-}free}}(f) \;\le\; 2n, \qquad \frac{n}{4} - O(\log n) \;\le\; \mathrm{det}_{\mathrm{KW}}^{\mathrm{sep\text{-}free}}(f) \;\le\; n + 1.$$
   *Witness:* The telescoping KW solution $\Psi_k(x, y) = (f(x) \oplus f(y))\prod_{j=0}^{k-1}(1 \oplus x_j \oplus y_j)$ compiles identically into a strictly lower-triangular $t = 2n - 1$ diagonal chain (with $a_T(x) = f(x), b_T(y) = f(y)$, $a_{S_j}(x) = 1 \oplus x_j, b_{S_j}(y) = y_j$, $a_{I_k}(x) = 1$) and an $(n+1)\times(n+1)$ acyclic bidiagonal separated matrix. Shannon counting shows typical $\mathrm{MC}(f)$ crosses above $n + 1$ at $n = 8$ (`10 > 9`) and above $2n - 1$ at $n = 10$ (`24 > 19`), growing to `243` vs `31`/`17` at $n = 16$.
   - **Consequence (The $2n$-Wall Meta-Theorem):** *No invariant or algebraic obstruction of the uncoupled separated-determinantal variety $\mathcal{V}_t^{\mathrm{acyc\text{-}free}} \cap \mathcal{M}_{\mathrm{KW}}(f)$ can ever prove $t \ge 2n$ for `P/poly`.*

2. **Per-$k$ Affine-Entry Separated Determinants (`[1B]` — Theorem 1B):** Requiring $A_k(x), B_k(y)$ to have **affine** entries in $x, y$ (with arbitrary cycles allowed) characterizes **$\oplus L / \mathrm{poly}$** exactly up to polynomial factors ($\det_{\mathrm{KW}}^{\mathrm{sep\text{-}aff}}(f) = \Theta_{\mathrm{poly}}(\det_{\mathbb{F}_2}(f)) = \Theta_{\mathrm{poly}}(\mathrm{ABP}_{\mathbb{F}_2}(f)) = \Theta_{\mathrm{poly}}(\mathrm{SP}_{\mathbb{F}_2}(f))$). It is **incomparable** to $\mathrm{MC}(f)$: strictly smaller on `IP_6` (`1 << 4`), `AND3_plus_AND3` (`2 << 5`), and `DET_m` (`m - 1 << \Omega(m^2)`), yet conjectured exponentially larger than $\mathrm{MC}$ if $\mathrm{P}/\mathrm{poly} \ne \oplus L/\mathrm{poly}$.

3. **Shared-Core Diagonal Affine-Entry (`[1C]` — Theorem 1C):** Forcing both $\mathbf{a}(x)$ and $\mathbf{b}(y)$ to be affine in the shared-core matrix $I - D_{\mathbf{a}(x)} N - D_{\mathbf{b}(y)} M$ (even with arbitrary cyclic $M, N$!) forces $f$ to be affine on every coset of $\ker(\mathbf{a})$ and $\ker(\mathbf{b})$ ($t \ge \mathrm{linCodim}(f)$) and traps the model strictly inside $\oplus L/\mathrm{poly}$. Exhaustive search proves it cannot even capture depth-2 `MC = 2` (`MC2_e3_4` fails $t = 2$ for *both* acyclic and cyclic $(M, N)$, because optimal `c_e3_4` has *nonlinear* $b_1(y) = y_2 \oplus w_0(y)$!) nor any `MC = 3` 4-bit benchmark.

4. **Cyclic Coupled Circuits (`[1D]`):** Candidate 7's 2-copy determinant identity generalizes cleanly to cyclic unique-fixed-point $t$-AND circuits satisfying $\det(I - K(x, y)) \equiv 1$ (verified on an explicit 3-cycle `MUX_4` on $n = 5, t = 3$ with `1024/1024` exact checks). One-gate cycles are proved algebraically impossible, and `30,000` random cyclic trials at $(n=4, t=2)$ and $(n=5, t=3)$ never breached the acyclic degree bound $t + 1$.

---

### 2.2 Probe 2 — $\mathrm{Aut}(f)$-Equivariant Geometry & Non-Rank Audits Inside $\mathcal{M}_{\mathrm{KW}}(f)$

The affine space $\mathcal{M}_{\mathrm{KW}}(f)$ has exact dimension $(n - 1) 2^{2n} + 2^n$, with its $n \cdot 2^n$ Hamming-distance-1 coordinates uniquely pinned to $\Psi_k(x, x \oplus e_k) = D_{e_k} f(x)$. Any $g = (A, c) \in \mathrm{Aut}_{\mathrm{AGL}}(f)$ acts linearly on $\mathcal{M}_{\mathrm{KW}}(f)$ via $((A, c) \cdot \Psi)_j(x, y) = \sum_k A_{k, j} \Psi_k(Ax \oplus c, Ay \oplus c)$.

1. **Characteristic-2 Cohomological Obstruction (`[2A]` — Theorem 2A):** Over $\mathbb{F}_2$, $\mathcal{M}_{\mathrm{KW}}(f)^G \ne \emptyset$ **iff** for every pair $(x, y)$ with $f(x) \ne f(y)$, $\mathrm{Stab}_G(x, y)$ has at least one **odd-size orbit** in $\{k : x_k \ne y_k\}$. Consequently, $\mathcal{M}_{\mathrm{KW}}(f)^G = \emptyset$ for $S_5$ on `MAJ5` (`140` obstructed pairs), `MOD3_5` (`110`), `e3_5` (`80`), `e4_5` (`100`), `AND5` (`30`), and for $S_4$ on `CLIQUE3_K4` (`122`), while every **odd-order** subgroup ($C_5$, $C_3$, Frobenius $\mathrm{Gal}(\mathbb{F}_{2^p}/\mathbb{F}_2)$) has `0` obstructions!

2. **Decoupled Isotypic Rank Collapse (`[2C]` — Theorem 2B) vs Coupled Zero-Loss Equivariant MinRank (`[2B]`):**
   - For odd-order $G = C_p$ (with $2$ primitive mod $p$), Maschke's theorem block-diagonalizes every $\bar{\Psi} \in \mathcal{M}_{\mathrm{KW}}(f)^{C_p}$ into a trivial block ($\mathbb{F}_2$) and an irreducible $V_{p-1}$-block ($\mathbb{F}_{2^{p-1}}$): $\mathrm{rk}_{\mathbb{F}_2}(\bar{\Psi}) = \mathrm{triv\_rk} + (p - 1)\cdot V_{p-1}\text{-rk}$.
   - **Kill:** Leaving `triv_rk` free collapses $\min V_{p-1}\text{-rk}$ to $\le 1$ across **all `256 / 256` $C_5$-invariant 5-bit functions** (via the single fixed vector $v = (1, 1, 1, 1, 1, 1)$, including normal-basis `Tr_GF32_inv`!) and to $\le 2$ for every odd prime $p$.
   - **Survivor ($\mathrm{NC}^1 / \oplus L/\mathrm{poly}$):** Coupling *both* blocks yields the **Zero-Loss Sandwich**:
     $$\frac{1}{p}\,\mathrm{rk}_{\mathrm{KW}}(f) \;\le\; \mathrm{rk}_{\mathrm{KW}}^{C_p, \max}(f) := \min_{\bar{\Psi} \in \mathcal{M}_{\mathrm{KW}}(f)^{C_p}} \max\!\Big(\mathrm{triv\_rk}(\bar{\Psi}),\; V_{p-1}\text{-rk}(\bar{\Psi})\Big) \;\le\; \mathrm{rk}_{\mathrm{KW}}(f) \;\le\; \mathrm{MC}_{\mathrm{formula}}(f) + 1,$$
     verified with zero loss on `MC3_MAJ5_exact` (`triv=2, V4=3 <= 4`), `MC4_AND5_fo1` (`triv=5, V4=4 <= 5`), and `CLIQUE3_K4_fo1` under $C_3/\mathbb{F}_4$ (`triv=11, V2=9 <= 11`). Together with $\mathrm{AGL}(n,2)$-invariant 3-tensor rank $\mathrm{trk}_{\mathrm{KW}}(f)$ (which removes Theorem C's factor-$n$ loss), this gives an **Anti-Natural, ghost-free, exponentially non-saturating** lower-bound target for `NC^1` / `⊕L/poly`.

3. **Non-Rank Audits (`[2D]`):** Beyond the $2n$-Wall, 2D Möbius/ANF support explodes *anti-monotonically* on heavy fan-out circuits (`MC4_reconv_n5`: `ANF_deg=7, ANF_nnz=2433` vs `CHEAT_MAJ5`: `ANF_nnz=402`), and commutator rank (`comm_rk=0` on `MC3_MAJ5_exact` solely because all `25/25` products $\Psi_j \Psi_k$ vanish over $\mathbb{F}_2$!) is strictly rank-dominated (`7` on `MC4_reconv_n5`, `12` on `CHEAT_MAJ5`).

---

### 2.3 Probe 3 — Exact Unification & Honest Kill of Dual-Number Coupling (Survivors 6 + 7)

Perturbing Candidate 7's exact 2-copy KW determinant over $\mathbb{F}_2[\varepsilon]/(\varepsilon^2)$ yielded three clean structural theorems — and two definitive kills as a `P/poly` lower bound (`probe_alien2.py` `[3A]–[3C]`):

1. **Theorem 3A (Diagonal Unification of Survivors 6 & 7 — `[3A]`):** Across every circuit and every $(x, k)$,
   $$\Psi_k^{(C)}(x, x) \;\equiv\; \frac{\partial C}{\partial x_k}(x), \qquad \Psi_k^{(C)}(x, x \oplus e_k) \;\equiv\; D_{e_k} f(x), \qquad \Psi_k^{(C)}(x, x) \oplus \Psi_k^{(C)}(x, x \oplus e_k) \;\equiv\; Q_k^{(C)}(x).$$
   Candidate 6 is literally the diagonal of Candidate 7, and the input ghost quotient $Q_k^{(C)}$ is the jump from $(x, x)$ to $(x, x \oplus e_k)$.
2. **Theorem 3B (Jacobi Adjugate-Trace Formula & Reconvergent Fan-Out Switch — `[3C]`):** Over $\mathbb{F}_2[\varepsilon]/(\varepsilon^2)$, every parameter perturbation $p \mapsto p + \varepsilon$ obeys $\delta_p \Psi_k^{(C)} = \operatorname{Tr}(\mathrm{adj}(A_k)\delta_p A_k) = \delta_p \ell_{0,k} + (\delta_p \gamma)^T z_k + u^T(\delta_p v_k) + u^T(\delta_p K) z_k$ and solves $\sum_k (x_k \oplus y_k) \delta_p \Psi_k^{(C)} = \delta_p f_C(x) \oplus \delta_p f_C(y)$ identically. Its dual-vs-flip anomaly `psi_anom` ($\delta_p \Psi^{(C)} \ne \Delta_p \Psi^{(C)}$) is a razor-sharp binary switch for **reconvergent nonlinear fan-out**: `0` on all 5 fan-out-1 circuits AND even on non-reconvergent fan-out-2 `ISA6_MUX4_fo2` (`0/58`), vs `22/44` on `MC3_reconv_fo2` and `42/70` on `MC4_reconv_n5`.
3. **Theorem 3C (2-Copy Euler-Integrability & $(4t+1)$ Gate-Gauge Lie Algebra — `[3B], [3C]`):** Input perturbation $x_i \mapsto x_i + \varepsilon$ satisfies $\sum_k (x_k \oplus y_k)\frac{\partial \Psi_k^{(C)}}{\partial x_i}(x, y) = \Psi_i^{(C)}(x, y) \oplus \Psi_i^{(C)}(x, x)$ identically; parameter perturbation admits $4t + 1$ canonical infinitesimal gate-gauge symmetries (4 per gate: shift $a_j$, shift $b_j$, scale $a_j$, scale $b_j$ with downstream compensation, plus `out_0`), proving the exact ceiling $\dim(T_C \mathcal{V}_t^{\mathrm{circ}}) \le t^2 + (2n-2)t + n$.
4. **Why Probe 3 Dies as a `P/poly` Lower Bound:**
   - **Ghost Deflection Survives in 2 Copies (`[3B]`):** On `MC3_MAJ5_exact`, `20/20` dual $\mathfrak{gl}(5,2)$ derivatives lie in $\Delta(T_C \mathcal{C}_3)$, yet **`0/20` true Boolean $\mathfrak{gl}(5,2)$ derivatives** $x_j D_{e_i} f(x) \oplus y_j D_{e_i} f(y)$ do!
   - **Tangent Dimension & Nilpotency Are Blind to Fan-Out (`[3C]`):** $\dim(T_C \mathcal{V}_t^{\mathrm{circ}})$ hits the exact same ceiling $t^2 + (2n-2)t + n$ on fan-out-1 chains and heavy reconvergent DAGs (`AND4_fo1 = 31 == reconv_fo2 = 31`, `AND5_fo1 = 53 == reconv_n5 = 53`), and nilpotency $\nu(K) \le \mathrm{depth}_{\mathrm{AND}}(C)$ (`3 == 3`, `4 == 4`) is equally blind to fan-out.

---

## 3. Strategic Verdict & Clear Next-Step Direction

Candidate 7 has now been **mapped to its exact bedrock** — we know with 100% mathematical precision what it *can* and *cannot* do:

1. **Worth Formalizing / Pushing for $\mathrm{NC}^1$ & $\oplus L/\mathrm{poly}$ (Zero-Loss Anti-Natural Target):**
   - `rk_KW(f)`, `trk_KW(f)`, and the **Coupled Zero-Loss Equivariant MinRank $\mathrm{rk}_{\mathrm{KW}}^{C_p, \max}(f)$** (for odd-order symmetries like $C_p$ on `MAJ_p`, `MOD3_p`, and Frobenius-invariant $\mathrm{Tr}(x^{-1})$ on $\mathbb{F}_{2^p}$!) are 100% ghost-free, immune to the Relabeling Loophole, 100% Anti-Natural, and exponentially break $O(n)$ up to $\Omega(2^{p/2}/p^{5/2})$.
   - Note that proving super-polynomial lower bounds on $\mathrm{rk}_{\mathrm{KW}}^{C_p, \max}(f)$ for an explicit $C_p$-invariant family would separate `NP` from `NC^1` and `⊕L/poly` (and prove super-linear $\mathrm{MC}_{\mathrm{formula}}$ lower bounds!).

2. **Do NOT Waste Round 3 Pushing Uncoupled `det_KW` or $\mathbb{F}_2[\varepsilon]/(\varepsilon^2)$ Tangents for General `P/poly`:**
   - Uncoupled `det_KW` is dead at the **$2n$-Wall** (Probe 1), uncoupled GCT inside $\mathcal{M}_{\mathrm{KW}}(f)$ dies at the same wall (Probe 2), and first-order dual-number differentiation dies on ghost deflection + $t^2 + O(nt)$ saturation (Probe 3).
   - **If Alien Hunter #3 hunts for a genuine general-`P/poly` breakthrough**, it must either:
     - **(Route A — Self-Consistent Coupled Resolvent):** Attack the **nonlinear recursive 1-copy coupling** directly (where row $j$'s diagonal scalings $(a_j(x), b_j(y))$ are *fixed points* of rows $0, \dots, j - 1$ of $L(x, y)^{-1} v_k(x, y)$ — the *only* constraint our $t = 2n - 1$ cheat violates!), **OR**
     - **(Route B — Fresh Alien Territory Outside $\mathcal{M}_{\mathrm{KW}}$):** Abandon $\mathcal{M}_{\mathrm{KW}}(f)$ for general `P/poly` and hunt in a genuinely **doubly-exponential ambient space** (Path I of the Doubling-Ceiling Meta-Law) or **multi-copy ($k \ge 3$) nonlinear correlation / higher-order Gowers-style / communication-DAG invariants** that cannot smuggle $f(x)$ in $O(n)$ bits.
