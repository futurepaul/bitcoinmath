# IDEAS AND KILLS — Mathematical Autopsy Log (Alien Hunter #1)

> Every dead end below was either disproved algebraically or killed empirically by [`probe_alien1.py`](probe_alien1.py) (`taskset -c 7 python3 -W error -B probe_alien1.py`, `1.57s`, exit `0`). Knowing *precisely* why an alien candidate collapses under ghosts, projection, fan-out, or Natural Proofs is half the battle.

---

## Autopsy 0 (Pre-Code Kill): Naive Multi-Block Nečiporuk Subfunction Counting

### The Idea
In Nečiporuk's $\Omega(n^2/\log n)$ formula lower bound, partitioning variables into blocks $B_1, \dots, B_m$ bounds the subfunction count $N_k(f)$ on $B_k$ by $2^{c_k}$, where $c_k$ is the number of wires entering $B_k$-dependent gates from $\overline{B_k}$-only gates. For a fan-in-2 gate $g(u, v)$, $g$ contributes to $c_k$ iff $k \in S(u) \triangle S(v)$ (symmetric difference of block-dependency sets). Can we penalize simultaneous reuse of the same gate $g$ across many blocks $B_k$?

### Exact Cause of Death — The `ISA` (Indirect Storage Access) Litmus Test
A single fan-in-2 gate with $S(u) = \{1, \dots, m/2\}$ and $S(v) = \{m/2 + 1, \dots, m\}$ legitimately satisfies $k \in S(u) \triangle S(v)$ for **all $m$ blocks simultaneously**. Concrete witness: **Indirect Storage Access (`ISA`)** has $N_k(\mathrm{ISA}) = 2^{\Omega(n/m)}$ on every data block simultaneously (yielding $\Omega(n^2/\log n)$ formula size), **yet** has an $O(n)$-size fan-out circuit (verified on `ISA6_MUX4_fo2` in `probe_alien1.py` with just `t = 3` AND gates!).
- **Lesson:** Any measure that sums independent block subfunction counts without testing *algebraic/multiplexing dependence* across blocks is immediately killed by `ISA`.

---

## Autopsy 1 (Territory 1): Graded Betti Tables & Extra-Syzygy Excess of $I_{\mathrm{hom}}(Z(f))$ and $I_{\mathrm{hom}}(\Gamma_f)$

### The Idea
View a $t$-AND circuit's lifted zero set $\widetilde{Z}_C = \{(1 : x : w(x)) \mid \ell(x, w) = 0\} \subset \mathbb{P}^{n+t}$ as a zero-dimensional reduced complete intersection of $(n + t)$ quadrics and $1$ hyperplane, projecting linearly onto $Z(f) \subset \mathbb{P}^n$. Compute the exact graded Betti table $\beta_{i, i+q}(S / I_{\mathrm{hom}}(Z(f)))$ (and of the graph variety $\Gamma_f \subset \mathbb{P}^{n+1}$) over $\mathbb{F}_2$ and $\mathbb{F}_5$ via Artinian reduction ($\bar{R} = (S/I)/(x_0)$), hoping that:
1. Non-generic extra syzygies ($\mathrm{exc} = \sum \beta_{i,j} - \sum_j |\sum_i (-1)^i \beta_{i,j}|$) vanish on random subsets (Minimal Resolution Conjecture $\implies$ Anti-Natural!) and explode on structured hard functions; and
2. Betti numbers / Castelnuovo–Mumford regularity survive projection $\pi : \widetilde{Z}_C \to Z(f)$.

### Exact Cause of Death (Two Independent Fatalities!)

1. **Fatality 1A — Algebraic-Immunity Saturation (Blinds the Betti Table on Hard Balanced Functions):**
   Whenever $|Z(f)| = \binom{n}{\le d}$ and $f$ achieves maximal algebraic immunity $\mathrm{AI}(f) = d + 1$ (zero degree-$\le d$ annihilators), the Artinian reduction $\bar{R} = (S/I(Z))/(x_0)$ has the exact saturated Hilbert vector $h = [1, \binom{n}{1}, \dots, \binom{n}{d}]$, forcing $\bar{R} \cong K[x_1, \dots, x_n] / (\langle x_i^2 \rangle + \mathfrak{m}^{d+1})$ — **uniquely pinning the entire Betti table with ZERO extra syzygies (`exc = 0`)!**
   - `probe_alien1.py` exact $n = 5$ output (`|Z| = 16 = 1 + 5 + 10`):
     - `MAJ5`: `h = [1, 5, 10]`, `tot2 = 202, reg2 = 2, exc2 = 0` (`tot5 = 202, reg5 = 2, exc5 = 0`).
     - `GF32_inv`: `h = [1, 5, 10]`, `tot2 = 202, reg2 = 2, exc2 = 0` (`tot5 = 202, reg5 = 2, exc5 = 0`).
     - Even `affine_parity` over $\mathbb{F}_5$: `tot5 = 202, reg5 = 2, exc5 = 0`!
   - The same collapse hits the **Graph Variety** $\Gamma_f \subset \mathbb{P}^5$ ($n = 4$, $|\Gamma_f| = 16$ always): `MC2_e3_4`, `MC3_GF16_inv`, `MC3_0x0776`, `rand4_1`, and `rand4_2` ALL have the **identical** profile `h = [1, 5, 9, 1], (tot, reg, exc) = (152, 3, 10)`.
   - *Lone anti-Natural glimmer:* On `MOD3_5` (`|Z| = 21`, not a binomial-sum boundary), $S_5$ symmetry produced `exc2 = 30` vs 10 matched-$|Z|=21$ random subsets (`min = 10, max = 24, mean = 15.0`). However, Fatality 1B kills it as a circuit lower bound anyway.

2. **Fatality 1B — Projection Destroys Both Regularity and Generator Degrees (in Opposite Directions!):**
   In the lifted circuit space $\mathbb{P}^{n+t}$, `probe_alien1.py` verified that $I_{\mathrm{hom}}(\widetilde{Z}_C)$ is generated **purely in degrees 1 and 2** (`gens_by_deg` has zero degree-$\ge 3$ entries on ALL tested circuits!). Yet linearly projecting out $w_1, \dots, w_t$:
   - **Raises regularity & creates higher-degree minimal generators out of thin air:**
     - `MC2_e3_4_ghost` ($t = 2$): Lifted $\mathbb{P}^6$ has `reg = 2`, `gens_by_deg = {1: 1, 2: 9}` $\longrightarrow$ Projected $\mathbb{P}^4$ has **`reg = 3`**, **`gens_by_deg = {2: 4, 3: 3}`**!
     - `MC3_AND4_fo1` ($t = 3$): Lifted $\mathbb{P}^7$ has `gens_by_deg = {1: 1, 2: 15}` $\longrightarrow$ Projected $\mathbb{P}^4$ creates a **quartic generator** `gens_by_deg = {2: 4, 4: 1}`!
   - **Simultaneously collapses total Betti numbers and extra syzygies downward:**
     - `MC2_e3_4_ghost`: `tot: 216 -> 44` (`exc: 32 -> 2`).
     - `MC3_AND4_fo1`: `tot: 428 -> 30` (`exc: 224 -> 2`).
   - Why? Adding $t$ auxiliary coordinates multiplies ambient Koszul binomials by $2^t$ (`tot` inflates exponentially in $t$ in the lifted space!), while elimination creates new higher-degree syzygies in the projection. Neither direction gives a monotone upper bound from $t$ to $\beta_{i,j}(Z(f))$.

---

## Autopsy 2 (Territory 2A): Frustrated Wire-Reuse Sheaves — Exact Čech Cohomology $H^0(\mathcal{U}_d, \mathcal{L})$ & $H^1(\mathcal{U}_d, \mathcal{K}_1)$

### The Idea
Cover $\{0,1\}^n$ by $\mathcal{U}_{\mathrm{aff}, \ge d}(f)$ = all maximal affine subspaces $U$ of dimension $\ge d$ on which $f|_U$ is affine. From the exact sequence of sheaves $0 \to \mathcal{K}_1 \to \underline{\mathrm{Aff}} \to \mathcal{L} \to 0$ (where $\mathcal{K}_1(W) = \{\ell \in \mathrm{Aff}(\mathbb{F}_2^n) : \ell|_W \equiv 0\}$), the connecting homomorphism $\delta : H^0(\mathcal{U}, \mathcal{L}) \to H^1(\mathcal{U}, \mathcal{K}_1)$ measures the exact obstruction to gluing local affine descriptions of $f$ into a global affine form. Does a small fan-out circuit force small $H^1$ while hard functions exhibit high sheaf frustration?

### Exact Cause of Death (Two-Regime Collapse!)

1. **At $d = 2$ (Rigidity Collapse to Constant `1`):**
   A global section $g \in H^0(\mathcal{U}_{\mathrm{aff}, \ge 2}(f), \mathcal{L})$ is a Boolean function whose second-derivative cocycle $D_u D_v g(x)$ vanishes on every additive quadruple $\{x, x+u, x+v, x+u+v\}$ where $D_u D_v f(x) = 0$. Whenever the nonzero-quadruple support graph is connected via 3-cube coboundary identities, $H_g$ is forced to be $0$ or $H_f$, so $g \in \mathrm{Aff}(\mathbb{F}_2^n) \oplus \mathbb{F}_2 f$.
   - `probe_alien1.py` verified **`sec_dim - (n + 1) == 1`** on **100% of tested nonlinear functions** at both $n = 4$ and $n = 5$ (`MC1_x0x1`, `MAJ5`, `MOD3_5`, `AND5`, `GF32_inv`, and all `rand5_k`). Completely blind to complexity past degree $1$!

2. **At $d = 3$ (Anti-Monotone Explosion on 1-AND + Empty Cover on Hard Functions):**
   - `MC1_x0x1` (ONE single `AND` gate!) has 6 huge 4-dimensional affine hyperplanes intersecting in codimension-2 flats with large $\mathcal{K}_1$ stalks, exploding to **`H^1(U_3, K_1) = 10`**.
   - By contrast, `AND5` has **`H^1 = 0`**, `GF32_inv` has **`H^1 = 1`**, and random 5-bit functions have **`H^1 = 1..5`**!
   - Even worse, on hard $n = 4$ functions (`MAJ4`, `MOD3_4`, `IP4`), $\mathcal{U}_{\mathrm{aff}, \ge 3}(f)$ is **completely empty** (no affine 3-flats exist at all).
   - **Ghost mechanism:** Even on a patch $U$ where $f|_U$ is affine, the internal wires $w_j|_U$ of a circuit need *not* be affine — their nonlinear parts simply cancel in the output sum. Thus $\mathcal{U}_{\mathrm{aff}}(f)$ imposes no sheaf compatibility constraint on internal fan-out wires.

---

## Autopsy 3 (Territory 2B): Non-Shannon Inequalities (Zhang–Yeung) & Ingleton Violation on $\mathrm{Unif}(Z(f))$

### The Idea
Every $\mathbb{F}_2$-linear circuit ($\mathrm{MC} = 0$) makes $X \sim \mathrm{Unif}(Z(f))$ an $\mathbb{F}_2$-linearly representable polymatroid, which obeys **Ingleton's inequality** $\mathrm{Ing}(A, B; C, D) := I(A; B \mid C) + I(A; B \mid D) + I(C; D) - I(A; B) \ge 0$ for all 4-tuples of linear maps $(A, B, C, D)$. Could Ingleton violation (or Zhang–Yeung / Matúš non-Shannon polymatroid walls) detect nonlinear fan-out complexity on $\mathrm{Unif}(Z(f))$ or on internal circuit wire vectors $(X, W_1, \dots, W_t)$?

### Exact Cause of Death (Airtight Theorem + Exhaustive Census + 1-AND Witness!)

1. **Proved Ceiling (Conditional-Linearizer Theorem — Trapped in `+1/gate` AND $\le n$):**
   For any $t$-AND circuit computing $f$, let $\alpha = (a_1(X), \dots, a_t(X)) \in \{0,1\}^t$ be the left gate inputs. Conditioned on $\alpha$, every gate $w_j = \alpha_j b_j$ becomes affine, so $Z(f) \cap \{\alpha(x) = c\}$ is an **affine subspace**! Hence $P(X \mid \alpha = c)$ is $\mathbb{F}_2$-linearly representable, so $\mathrm{Ing}(A, B; C, D \mid \alpha) \ge 0$. Since conditioning on $\alpha$ shifts each mutual-information term by at most $H(\alpha) \le t$, we get:
   $$-\mathrm{Ing}(A, B; C, D) \;\le\; \min\big(I(A; B),\; 4 H(\alpha)\big) \;\le\; \min\big(n,\; 4\,\mathrm{MC}(f)\big).$$
   Thus Ingleton violation is **provably trapped in BOTH the `+1 per gate` prison and the $O(n)$ ceiling**.

2. **Empirical Annihilation (Zero on All Hard Balanced Functions, Maximal on 1-AND + XOR!):**
   - `probe_alien1.py` exhaustively tested **all `65,535` nonempty subsets $Z \subseteq \{0,1\}^4$** for $\mathrm{Ing}(x_0, x_1; x_2, x_3) < 0$:
     - Only **`160 / 65,535` (`0.244%`)** violate Ingleton at all (`|Z| in {4: 16, 5: 32, 6: 64, 9: 32, 12: 16}`).
     - **ZERO out of all `12,870` balanced 4-bit functions (`|Z| = 8`)** violate Ingleton!
     - **ZERO (`0.000000`)** across every hard $n = 4, 5, 6$ benchmark (`MAJ5`, `MOD3_5`, `e3_5`, `AND5`, `GF32_inv`, `CLIQUE3_K4`, and random truth tables), even searching all 50 dim-$\le 2$ $\mathbb{F}_2$-linear subspaces on $n = 4$.
   - The **global worst violator** (`Ing = -0.122556`) is the tiny 4-point subset $Z = \{3, 5, 9, 12\} = \{0011, 0101, 1001, 1100\}$, which is literally the graph of the **1-AND-gate** Matúš–Studený wire tuple
     $$x_0 = 1 \oplus x_2 x_3, \qquad x_1 = (1 \oplus x_2 x_3) \oplus x_2 \oplus x_3$$
     over uniform $(x_2, x_3) \in \{0,1\}^2$ (with `MC(1_{not Z}) = 2`, $H(\alpha) = 1.0$, ratio `(-Ing)/H(alpha) = 0.122556`).
   - **Lesson:** Linear entropy inequalities (Shannon or non-Shannon) cannot escape $O(n)$ on $n$-bit inputs, and Ingleton violation fires *anti-monotonically* on tiny unbalanced 1-AND structures while vanishing identically on hard balanced Boolean functions.

---

## Autopsy 4 (Territory 3): Cubical & Affine-Subspace Poset $\mathbb{F}_2$-Homology $\Delta(\mathcal{P}_{\mathrm{aff}}^0(f))$

### The Idea
While the cubical complex $\mathcal{K}_{\mathrm{cube}}(Z(f))$ has only $3^n$ cells (and dies immediately on 0-AND `PARITY_n`, where $\beta_0 = 2^{n-1}$ isolated vertices!), the **affine-subspace zero poset** $\mathcal{P}_{\mathrm{aff}, \ge 2}^0(f)$ (all affine subspaces of dim $\ge 2$ inside $Z(f)$) has $2^{\Theta(n^2)}$ cells, makes every affine function contractible (`[1, 0, 0]`), stays tiny ($O(\log n)$-dimensional) on random functions, and reaches Steinberg homology $2^{\binom{m}{2}}$ on $\mathrm{IP}_{2m}$ (Tits building of $O^+(2m, 2)$). Could affine-poset Betti numbers (or their Equivariant Lefschetz Trace $\Lambda(g; f)$) break $O(n)$?

### Exact Cause of Death — The Phantom-Flat Projection Explosion on `AND_n`!
Take the trivial **fan-out-1 chain `AND_n`** (`MC = n - 1`!). Its zero set $Z(\mathrm{AND}_n) = \{0,1\}^n \setminus \{\mathbf{1}\}$ is the punctured hypercube, whose affine-subspace poset is homotopy equivalent to the projective Tits building of $\mathrm{GL}(n, 2)$ — a bouquet of **$\sim 2^{\binom{n}{2}}$ spheres**!
- `probe_alien1.py` exposed the **exact projection mechanism** creating this homology out of thin air:
  - `MC3_AND4_fo1` ($n = 4, t = 3$): In the lifted circuit space $\widetilde{Z}_C \subset \{0,1\}^7$, there are only `45` 2-flats and `3` 3-flats, with **`Betti = [7, 1]`**. After projecting $\pi : \widetilde{Z}_C \to Z(\mathrm{AND}_4)$, the $2^t$ lifted cells glue seamlessly across their boundaries to fabricate **`72 / 120` (`60.0%`) PHANTOM / GHOST FLATS** (jumping from `3` to `15` 3-flats!), blowing homology up from **`[7, 1]` $\longrightarrow$ `[1, 91]`**!
  - At $n = 5$, **`AND5`** (`MC = 4`!) explodes to **`chi = +2821`** (`1085` 2-flats, `465` 3-flats, `31` 4-flats), while hard **`GF32_inv`** drops **below** random functions (`20` 3-flats vs `rand5_0`: `25`, `rand5_4`: `34`)!
  - Even on `MC2_IP4_fo1` (`6/15 = 40.0%` phantom flats) and `MC2_e3_4_ghost` (`21/39 = 53.8%` phantom flats), projection $\pi_* : \mathcal{P}_{\mathrm{aff}}^0(\widetilde{Z}_C) \to \mathcal{P}_{\mathrm{aff}}^0(Z(f))$ fails to be surjective and creates massive homology.
- **Equivariant Lefschetz Trace (`scratch_exp2.py`):** For cyclic shift $g = (01234)$ on $n = 5$, $\mathbb{F}_2^5$ splits as $1 \oplus 4$, so the only $g$-invariant affine subspaces of dim $\ge 2$ are the even/odd-weight hyperplanes; `MAJ5`, `MOD3_5`, `e4_5` all had `fixed_dims = {}`, `chi = 0`.

---

## Autopsy 5 (Original #1): $\mathrm{AGL}(n, 2)$-Invariant Autocorrelation Metric $(\mathbb{F}_2^n, \widetilde{d}_f)$ & Persistent Homology

### The Idea
To kill both `PARITY` and `AND_n` simultaneously while preserving exact $\mathrm{AGL}(n, 2) \ltimes \mathrm{Aff}$ invariance, endow $\mathbb{F}_2^n$ with the intrinsic projective derivative metric:
$$\widetilde{d}_f(a, b) := \min\!\Big(\Pr_x[f(x \oplus a) \ne f(x \oplus b)],\; \Pr_x[f(x \oplus a) = f(x \oplus b)]\Big) \in [0, 1/2],$$
and compute exact Vietoris–Rips persistent homology $\mathrm{PH}_0, \mathrm{PH}_1$. Every affine function (`PARITY`), every quadratic function (`x0*x1`, `IP_{2m}`), **and `AND_n`** collapse to a point or an **equilateral simplex** (`maxB1 = 0`!). Even better, on $n = 6$, the minimum-distance Cayley graph $G_{\min}(f)$ gave a spectacular **`VR@min = [1, 161]`** on `CLIQUE3_K4` (the triangle-free 7-regular folded cube!) vs **`[32, 0]`** on all random 6-bit functions!

### Exact Cause of Death (Two Ruthless Kills!)

1. **Fatality 5A — Non-Monotonicity & Naturalness of Full $\mathrm{PH}_1$:**
   - On $n = 5$, **`MAJ5` is 100% equilateral** (`d_int[11111] = 0`, and `d_int[v] = 12` for ALL 30 other shifts, because weight-1 and weight-2 shifts both flip `MAJ5` on exactly `12/32` inputs!) $\implies$ **`maxB1(MAJ5) = 0`**!
   - Meanwhile, **`rand5_0` explodes to `maxB1 = 65`** (and `rand5_4` gets `maxB1 = 20`) because sparse intermediate distance levels form random triangle-free Cayley graphs!

2. **Fatality 5B — The `AND_3 + AND_3` Formula Killer on $G_{\min}(f)$:**
   Even restricting strictly to the minimum-sensitivity Cayley graph $G_{\min}(f)$ (where random functions stay `[32, 0]` because $|S_{\min}| = 1$), the trivial **4-AND fan-out-1 formula `AND_3(x0,x1,x2) ^ AND_3(x3,x4,x5)`** produces `hist = {16: 14, 24: 49}` and **`VR@min = [1, 49]`** (and more generally, a sum of disjoint `AND_3`s produces the hypercube $Q_n$ with $\beta_1 = (n/2 - 1)2^n + 1$ in linear formula size!).
   - **Lesson:** Any basis-free autocorrelation/symmetry-orbit Cayley graph is easily fooled by symmetric sums of small fan-out-1 gadgets like `AND_3^{\oplus m}`.

---

## Autopsy 6 & 7 (Honest Failure-Mode Audit of Our Two Survivors!)

Even our two surviving mechanisms have **sharp, explicitly diagnosed boundaries** that Alien Hunter #2 must confront head-on:

1. **Why Survivor #6 (Dual-Number $\mathbb{F}_2[\varepsilon]/(\varepsilon^2)$ Tangent Space $T_C \mathcal{C}_t$) Is Not Yet a Lower Bound:**
   - Although $\dim T_C \mathcal{C}_t \le t^2 + (2n + 2)t + n + 1 \ll 2^n$ breaks the $O(n)$ saturation ceiling AND cleanly diagnoses both reconvergent fan-out (`wire_anom != 0`) and input ghosts (`input_ghost_anom = Q_i`), **the input ghost quotient $Q_i(x)$ hijacks $\frac{\partial C}{\partial x_i} = D_{e_i} f \oplus Q_i$**! Consequently, intrinsic derivatives of $f$ (such as $\mathfrak{agl}(n, 2) \cdot f$) are deflected out of $T_C \mathcal{C}_t$ unless the perturbation acts on a **ghost-free** object (motivating Killer Experiment #3: differentiating Survivor #7's 2-copy KW identity!).

2. **Why Survivor #7 (`rk_KW(f)` vs `det_KW(f)`) Still Faces Two Exact Walls for General Circuits:**
   - **Wall 7A (Cauchy–Binet Collapse Back to the Doubling-Ceiling Law):** For general fan-out circuits, `det_KW(f) <= MC(f) + 1`, while Cauchy–Binet gives $\mathrm{rk}_{\mathrm{KW}}(f) \le 2^{\mathrm{MC}(f)}$. Bounding `det_KW(f)` via $\log_2 \mathrm{rk}_{\mathrm{KW}}(f)$ immediately drops back to $\le O(n)$! General circuit lower bounds $\omega(n)$ require a **direct non-rank obstruction to separated determinantal completion** inside $\mathcal{M}_{\mathrm{KW}}(f)$.
   - **Wall 7B (The Relabeling Loophole):** In $\Psi_k^{(C)}(x, y) = \det_{\mathbb{F}_2}\!\begin{pmatrix} \ell_{0,k} & \boldsymbol{\gamma}^T \\ v_k(x,y) & I - D_{\mathbf{a}(x)} N - D_{\mathbf{b}(y)} M \end{pmatrix}$, forgetting the 1-copy fixed-point equation on $\mathbf{a}(x), \mathbf{b}(y)$ frees $2^{2 t \cdot 2^n}$ relabelings. Whether unconstrained separated determinantal size $\mathrm{det}_{\mathrm{KW}}^{\mathrm{free}}(f)$ already beats $O(n)$ or requires re-coupling the 1-copy fixed-point equation is **Killer Experiment #1 for Alien Hunter #2**.
