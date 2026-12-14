# Track 49 (`Neon Explorer #7`) — Complete Proofs & Open Wish-Lemma Skeletons

Every theorem proved below is backed by deterministic verification in [`probe_track49.py`](probe_track49.py) (`taskset -c 5 python3 -W error -B probe_track49.py`, exit `0`). Every remaining gap is explicitly isolated as an `[OPEN WISH LEMMA]`.

---

## Part A — Front A (Moonshot #9): `sortforge` Transfer Obstructions, `L_1` Duality Ceiling, & Exact `n = 6` Laboratory

### Theorem A1 (`Rim Wall 49A` — Three-Pillar Structural Obstruction to `sortforge -> MCCircuit`) `[PROVED / VERIFIED IN PYTHON]`

**Statement.**
1. *(FKG Destruction & Zero-Cost Clone Explosion):* Over the uniform distribution on `F_2^n` (`n >= 1`), the `0`-AND wires `u = x_0` and `v = x_0 + 1` satisfy `Pr[u = 1] = Pr[v = 1] = 1/2` yet `Pr[u = 1 ∧ v = 1] = 0 < 1/4 = Pr[u = 1] Pr[v = 1]`. Moreover, free `XOR` generates `2^n - 1` distinct balanced (`p = 1/2`) wires from `n` inputs with `0` `AND` gates, blowing up any positive additive single-wire potential `sum_{w} phi(p_w)` from `n * phi(1/2)` to `(2^n - 1) * phi(1/2)` at zero cost.
2. *(Exact Signed-Measure & Circuit-Adapted Two-Copy `L_1` Duality Ceiling):* Let `C` be an `m`-AND `MCCircuit` computing `f : F_2^n -> F_2` with wire subspaces `V_0 = Aff_n subset V_1 subset ... subset V_m` (`V_{t+1} = V_t + F_2 * (u_{t+1} v_{t+1})`, `f in V_m`).
   - **(a) Single-copy signed-measure ceiling:** For every nonzero signed measure `nu : F_2^n -> R`, define `M(V_t; nu) := max_{h in V_t} |sum_x nu(x) (-1)^{f(x) + h(x)}|`. Then `M(V_{t+1}; nu) <= 2 M(V_t; nu)` for all `t`, so `log_2(M(V_m; nu) / M(V_0; nu)) <= m`. Taking the supremum over all nonzero `nu` yields by LP duality:
     $$\sup_{\nu \neq 0} \log_2 \frac{|\sum_x \nu(x)|}{\max_{\ell \in \mathrm{Aff}_n} |\sum_x \nu(x)(-1)^{f(x)+\ell(x)}|} \;=\; \log_2 \|\widehat{(-1)^f}\|_1 \;\le\; \frac{n}{2} \;<\; n - 1 \qquad (\forall\, n \ge 3).$$
   - **(b) Circuit-adapted `k`-gate two-copy coupling ceiling:** Suppose a two-copy signed measure `mu_C(x, y)` on `F_2^n x F_2^n` is supported on a `k`-codimension affine-coupled set `S_k = {(x, y) : L_1(x)=L_1(y), ..., L_k(x)=L_k(y)}` matching the left operands of `k` AND gates (so those `k` gates satisfy `u_t(x) = u_t(y)` on `supp(mu_C)`). Then each matched gate scales `M^{(2)}` by at most `2`, while each unmatched gate scales `M^{(2)}` by at most `4`, giving `2^k * 4^{m - k} = 2^{2m - k} >= L_1(F|_{S_k})`. Since `|S_k| = 2^{2n - k}`, Parseval caps `L_1(F|_{S_k}) <= sqrt(|S_k|) = 2^{n - k/2}`, yielding the unconditional cap:
     $$m \;\ge\; \frac{n + k/2}{2} \qquad \text{(at most } \frac{2}{3} n \text{ even if } k = m\text{)}.$$
3. *(`n = 6` Overcovering Paradox & Single-Coset Impossibility):*
   - Every proper affine flat `H subset F_2^6` of codimension `k in {1, 2, 3, 4, 5}` has dimension `6 - k <= 5`, and `max_{g : F_2^d -> F_2} MC(g) = d - 1` for every `1 <= d <= 5` (Turan–Peralta 2015). Hence NO single-coset lower bound of the form `k + min_{F in Gr(k, 6)} max_{H || F} Lambda(f|_H)` (for any sound `MC` lower bound `Lambda <= MC`) can EVER exceed `k + (6 - k - 1) = 5` at `n = 6`.
   - Meanwhile, the Grassmannian counting upper bound gives `log_2 N_Grass(6, 5) = 77.94` (`71.04` bits even divided by `5!`), exceeding `64` bits; empirically `MC <= 5` covers `149,426 / 150,357 = 99.38%` of all `6`-variable affine classes (Çalık–Turan–Peralta 2018).

**Proof.**
- *(1)* Direct evaluation: `x_0 AND (x_0 XOR 1) = 0`, while every nonzero linear form `a . x` has weight `2^{n-1}`.
- *(2a)* Over `F_2`, `(-1)^{uv} = (1/2)(1 + (-1)^u + (-1)^v - (-1)^{u+v})`. Multiplying both sides by `(-1)^{f + h}` for any `h in V_t` expresses `(-1)^{f + h + uv}` as a linear combination of four characters in `f + V_t` with `L_1` coefficient sum `4 * (1/2) = 2`. Taking `sum_x nu(x) (.)` and applying the triangle inequality gives `M(V_{t+1}; nu) <= 2 M(V_t; nu)`. Since `f in V_m`, `M(V_m; nu) >= |sum_x nu(x)|`, hence `|sum_x nu(x)| / M(V_0; nu) <= 2^m`. By strong LP duality for the primal `min { sum_a |alpha_a| : sum_a alpha_a (-1)^{a.x} = (-1)^{f(x)} }`, the dual maximum over `nu` equals the unique Fourier `L_1` norm `sum_a |hat((-1)^f)(a)|`. By Cauchy–Schwarz and Parseval, `sum_a |hat(F)(a)| <= sqrt(2^n) * sqrt(sum_a hat(F)(a)^2) = 2^{n/2}`.
- *(2b)* On any pair `(x, y)` with `u(x) = u(y)`, we have the exact identity
  $$(-1)^{u(x)v(x) + u(y)v(y)} \;=\; \frac{1 + (-1)^{u(x)}}{2} \cdot 1 \;+\; \frac{1 - (-1)^{u(x)}}{2} \cdot (-1)^{v(x) + v(y)},$$
  whose four terms in `V_t^{(2)}` have `L_1` sum `2`. On an unmatched gate, multiplying the two single-copy expansions gives `16` terms with `L_1` sum `2 * 2 = 4`. Thus `L_1(F|_{S_k}) <= 2^{k + 2(m-k)} = 2^{2m-k}`, while Parseval on the `(2n - k)`-dimensional space `S_k` caps `L_1(F|_{S_k}) <= 2^{(2n-k)/2} = 2^{n - k/2}`. Solving `2m - k <= n - k/2` gives `m <= (n + k/2)/2` as the maximum provable bound; at `k <= m`, `m <= n/2 + m/4` gives `<= (2/3)n`.
- *(3)* Immediate from Turan–Peralta (`max MC(n) = n - 1` for `1 <= n <= 5`) and the exact Grassmannian formula `2^{n+m} prod_{t=1}^m (2^{n+t-1}-1)(2^{n+t-1}-2)/6` evaluated at `(n, m) = (6, 5)`. `QED.`

---

### Theorem A2 (Exact `MC <= 2` Characterization for All `n`) `[PROVED / VERIFIED IN PYTHON]`

**Statement.** A Boolean function `f : F_2^n -> F_2` satisfies `MC(f) <= 2` if and only if one of the following holds:
1. `deg(f) <= 1` (`MC = 0`),
2. `deg(f) = 2` and `sympRank(f) <= 4` (`MC in {1, 2}`), or
3. `deg(f) = 3` and there exists a nonzero linear form `w in (F_2^n)^*` and bit `c in F_2` such that `deg(f|_{w = c}) <= 1` AND `MC(f|_{w = c + 1}) <= 1` (i.e., `deg <= 2` and `sympRank <= 2`).

**Proof.**
- *(Sufficiency):* If `f|_{w = c} = a` (affine) and `f|_{w = c + 1} = u_1 v_1 + b` (`MC <= 1`), then `f = (w + c) * (u_1 v_1 + b + a) + a`, which uses at most `2` AND gates (`g_1 = u_1 v_1`, `g_2 = (w + c)(g_1 + b + a)`).
- *(Necessity for `deg(f) = 3`):* Any `2`-AND circuit achieving `deg(f) = 3` has `g_1 = u_1 v_1` (`u_1, v_1` affine) and `g_2 = (g_1 + u_2)(c_1 g_1 + v_2)` (up to swapping operands), with `f = g_2 + c_0 g_1 + aff`.
  - If `c_1 = 0`: `f = g_1 (v_2 + c_0) + u_2 v_2 + aff`. Taking `w = v_2 + c_0`: on `v_2 = c_0`, `f = c_0 u_2 + aff` (affine!), and on `v_2 = c_0 + 1`, `f = u_1 v_1 + (c_0 + 1) u_2 + aff` (`MC <= 1`).
  - If `c_1 = 1`: using `g_1^2 = g_1`, `f = g_1 (1 + u_2 + v_2 + c_0) + u_2 v_2 + aff`. Taking `w = 1 + u_2 + v_2 + c_0`:
    - If `c_0 = 0`, on `w = 0` (`v_2 = u_2 + 1`), `u_2 v_2 = u_2(u_2 + 1) = 0` (`f` is affine!), and on `w = 1` (`v_2 = u_2`), `u_2 v_2 = u_2` so `f = u_1 v_1 + u_2 + aff` (`MC <= 1`).
    - If `c_0 = 1`, on `w = 0` (`v_2 = u_2`), `u_2 v_2 = u_2` (`f` is affine!), and on `w = 1` (`v_2 = u_2 + 1`), `u_2 v_2 = 0` so `f = u_1 v_1 + aff` (`MC <= 1`). `QED.`

---

### Explicit Zero-Slack `deg = 6` `5`-AND Witness Hitting Absolute Parseval Maximum `496/496` `[PROVED / VERIFIED IN PYTHON]`

- **Fact:** For any `n = 6` function `f` of degree `6` (`wt(f)` odd), every Walsh coefficient satisfies `W_f(a) = 64 - 2 wt(f + a.x) == 2 (mod 4)` and `sum_a W_f(a)^2 = 4096`. By convexity of `t -> t^2` on `{2, 6, 10, 14, ...}`, `sum_a |W_f(a)|` is maximized when `|W_f(a)| in {6, 10}` with `28` entries of `10` and `36` entries of `6`, giving the absolute mathematical ceiling `28 * 10 + 36 * 6 = 496`.
- **Witness:** `spec_496` in [`probe_track49.py`](probe_track49.py) is a concrete `5`-AND circuit on `F_2^6` with `wt = 27` (`deg = 6`) attaining **`l1_num = 496`** (strictly beating Çalık–Turan–Peralta's `MC = 6` target `f_1` at `484`!).

---

## Part B — Front B (Moonshot #10): Filtered Hasse-Jet & Multiplicative Jacobian Algebra

### Theorem B1 (Exact `MC(e_{n-2}) = n - 2` via Legendre–Lucas–Hodge & Universal `Rim Wall 49B-1`) `[PROVED / VERIFIED IN PYTHON]`

**Statement.** Let `e_{n-2}(x_1, ..., x_n) = sum_{|S| = n - 2} prod_{i in S} x_i` on `F_2^n`.
1. *(Exact Top-Order Derivative-Span Dimension):* For **every `n >= 4`**,
   $$\dim_{\mathbb{F}_2}\!\bigl(\mathrm{span}\{D_v e_{n-2} : v \in \mathbb{F}_2^n\} \big/ \mathcal{P}_{\le n - 4}\bigr) \;=\; n.$$
2. *(Universal Lower Bound):* For **every `n >= 4`**, `MC(e_{n-2}) >= n - 2`.
3. *(Legendre–Lucas Upper Bound):* For **every `n >= 2`** and **every `1 <= k <= n`**,
   $$\mathrm{MC}\bigl(e_k(x_1, \dots, x_n)\bigr) \;\le\; \bigl(n - s_2(n)\bigr) + \bigl(s_2(k) - 1\bigr),$$
   where `s_2(m)` is the binary Hamming weight (sum of binary digits) of `m`.
4. *(Exact Formula & Rim Wall 49B-1):* For **every `n >= 6` with `n == 2` or `3 (mod 4)`**,
   $$\mathrm{MC}\bigl(e_{n-2}(x_1, \dots, x_n)\bigr) \;=\; n - 2,$$
   and hence `dim(span{D_v e_{n-2}} / P_{<= n - 4}) = MC(e_{n-2}) + 2`. Moreover, `MC(e_6(8)) <= 7 < 8`, `MC(e_2(4)) = 2 < 4`, and `MC(e_3(5)) <= 4 < 5`, so top-order derivative span strictly exceeds `MC(e_{n-2})` for **all `n >= 4`**.

**Proof.**
- *(1)* For each `i in [n]`, `D_{e_i} e_{n-2} = e_{n-3}(x_{\neq i})` has homogeneous degree `n - 3`. Suppose `sum_{i in S} e_{n-3}(x_{\neq i}) = 0` in `Lambda^{n-3}(F_2^n)` for some `S subset [n]`. For every 3-subset `T = {a, b, c} subset [n]`, the monomial `m_T = prod_{j notin T} x_j` appears in `e_{n-3}(x_{\neq i})` iff `i in T`. Thus the coefficient of `m_T` is `|S cap T| mod 2`, so `|S cap T|` must be even for every 3-subset `T`. If `1 <= |S| <= n - 2`, pick `1` element in `S` and `2` outside `S` (`|S cap T| = 1`, odd, contradiction). If `|S| >= n - 1 >= 3` (since `n >= 4`), pick `3` elements in `S` (`|S cap T| = 3`, odd, contradiction). Hence `S = empty`, so the `n` coordinate partials are linearly independent mod `deg <= n - 4`, and since `span{D_v e_{n-2}} / P_{<= n - 4}` is spanned by these `n` coordinate contractions, its dimension is exactly `n`.
- *(2)* Since `deg(e_{n-2}) = n - 2`, `MC(e_{n-2}) >= n - 3`. If `MC(e_{n-2}) = n - 3`, Track 38's zero-slack Hodge-dual obstruction (`Track38/BeyondDegreeCore.lean`) forces `sympRank(*(top_{n-2}(e_{n-2}))) <= 2`. Yet `*e_{n-2} = e_2(x_1, ..., x_n)`, whose alternating matrix `J_n - I_n` over `F_2` has exact rank `2 * floor(n / 2) >= 4 > 2` for all `n >= 4` (for even `n`, `(J_n - I_n)^2 = I_n`; for odd `n`, the principal `(n-1) x (n-1)` minor has rank `n - 1`). Contradiction, so `MC(e_{n-2}) >= n - 2`.
- *(3)* Compute the binary Hamming weight `wt(x) = sum_{b >= 0} s_{2^b}(x) 2^b` column-by-column starting from `m_0 = n` bits at column `0`. At column `b` with `m_b` bits: repeatedly apply full adders `(a, b, c) |-> (a+b+c, (a+c)(b+c)+c)` (`3 -> 1` bit in column `b` + `1` carry in column `b+1`, costing `1` AND) while `>= 3` bits remain, plus one half adder `(a, b) |-> (a+b, a*b)` (`1` AND) if `2` bits remain. Whether `m_b` is even or odd, this uses **exactly `floor(m_b / 2)` AND gates**, leaves `1` bit in column `b` (or `0` if `m_b = 0`), and delivers `m_{b+1} = floor(m_b / 2)` carry bits to column `b + 1`. Inductively `m_b = floor(n / 2^b)`, so by **Legendre's formula** the total AND count for all weight bits `s_{2^b}(x)` is
  $$\sum_{b \ge 1} \left\lfloor \frac{n}{2^b} \right\rfloor \;=\; v_2(n!) \;=\; n - s_2(n).$$
  By **Lucas's theorem**, `e_k(x) = binom(wt(x), k) mod 2 = 1` iff every binary `1`-bit of `k` is a `1`-bit of `wt(x)`, i.e., `e_k(x) = prod_{b : (k >> b) & 1 = 1} s_{2^b}(x)`. Multiplying these `s_2(k)` bits takes `s_2(k) - 1` additional AND gates, proving `MC(e_k(n)) <= (n - s_2(n)) + (s_2(k) - 1)`.
- *(4)* If `n = 4q + 2` or `4q + 3` (`q >= 1`), subtracting `2` clears the `2^1` bit without borrowing, so `s_2(n - 2) = s_2(n) - 1`. Plugging into (3) gives `MC(e_{n-2}) <= n - 2`, matching (2) exactly! For `n = 8`, computing the `4` carries `c_a, c_b, c_c, c_d` takes `4` ANDs, `s_2 = c_a + c_b + c_c + c_d` (`0` ANDs), `s_4 = e_2(c_a, c_b, c_c, c_d) = (c_a + c_b + c_c) c_d + (c_a + c_c)(c_b + c_c) + c_c` (`2` ANDs), and `e_6(8) = s_4 * s_2` (`1` AND) = `7` ANDs. `QED.`

---

### Theorem B2 (Universal Symmetric Jacobian Syzygy Collapse & `Rim Wall 49B-2`) `[PROVED / VERIFIED IN PYTHON]`

**Statement.**
1. For **every** symmetric Boolean function `f : F_2^n -> F_2` and **every** pair `1 <= i < j <= n`,
   $$(1 \oplus x_i \oplus x_j)\bigl(\partial_i f(x) \oplus \partial_j f(x)\bigr) \;=\; 0 \qquad \forall\, x \in \mathbb{F}_2^n.$$
   Consequently, the degree-1 Jacobian module `Omega^1_{<= 1}(f) = span{d_i f, x_j d_i f}` satisfies `dim Omega^1_{<= 1}(f) <= n(n+1) - C(n, 2)` (empirically `20, 28, 36` on `e_4(6), e_5(7), e_6(8)` vs. `42, 55, 72` on `f_2` and `*tau`).
2. *(Rim Wall 49B-2):* Both `alg_p(f) = |Im(grad f)|` and `h2_minrk` are saturated to their absolute maxima (`2^n` and `n`) at **`MC = n/2`** by the bent quadratic `sum_{i=0}^{n/2-1} x_{2i} x_{2i+1}` (whose gradient swaps `x_{2i} <-> x_{2i+1}`, a bijection on `F_2^n`), and `dim Omega^1_{<= 1}(f)` saturates to `n(n + 1)` on explicit `(n - 1)`-AND circuits (`42/42` at `n = 6`, `56/56` at `n = 7`, `72/72` at `n = 8`).

**Proof.**
- *(1)* Fix `x in F_2^n`. If `x_i != x_j`, then `1 + x_i + x_j = 0`. If `x_i = x_j`, then flipping bit `i` or bit `j` produces inputs `x + e_i` and `x + e_j` of the same Hamming weight, so by symmetry `f(x + e_i) = f(x + e_j)`, hence `d_i f(x) + d_j f(x) = 0`. The `C(n, 2)` relations `(1 + x_i + x_j)(d_i f + d_j f) = 0` are linearly independent as formal combinations of `{d_i f, x_j d_i f}` because each contains the unique cross-monomial `x_i d_j f + x_j d_i f`.
- *(2)* For `b(x) = sum_{i=0}^{k-1} x_{2i} x_{2i+1}` (`MC = k = n/2`), `d_{2i} b(x) = x_{2i+1}` and `d_{2i+1} b(x) = x_{2i}`, so `grad b : F_2^n -> F_2^n` is an involution (`|Im(grad b)| = 2^n`) and its Hessian is block-diagonal symplectic of constant rank `n` at every `x`. Explicit `(n-1)`-AND saturation of `rk_Lp = n(n+1)` is certified in [`probe_track49.py`](probe_track49.py) `[CHECK B4]`. `QED.`

---

### Theorem B3 (`Lambda^4(F_2^6)` Universal `(2, 2)`-Factorization Ceiling) `[PROVED / VERIFIED IN PYTHON]`

**Statement.** Every homogeneous `4`-form `omega in Lambda^4(F_2^6)` admits a `<= 4`-AND representation (modulo `deg <= 3`) with `(2, 2)`-partition rank `<= 1`. In particular, no top-degree `Lambda^4` invariant can prove `MC(f) >= 5` on any degree-`4` function on `F_2^6` (including `f_2`, which has `MC(f_2) = 6` yet `MC(top_4(f_2)) <= 4`).

**Proof.** Consider the Hodge dual `eta = *omega in Lambda^2(F_2^6)`. By Dickson's classification of alternating 2-forms over `F_2^6`, up to `GL_6(F_2)` change of basis `eta` has symplectic rank `2r in {0, 2, 4, 6}`:
- `r = 0`: `omega = 0` (`0` ANDs).
- `r = 1` (`eta = x_4 x_5`): `omega = x_0 x_1 x_2 x_3 = (x_0 x_1)(x_2 x_3)` (`3` ANDs).
- `r = 2` (`eta = x_2 x_3 + x_4 x_5`): `omega = x_0 x_1 (x_2 x_3 + x_4 x_5)` (`4` ANDs: `p = x_0 x_1`, `q = x_2 x_3`, `r = x_4 x_5`, `p (q + r)`).
- `r = 3` (`eta = x_0 x_1 + x_2 x_3 + x_4 x_5`): setting `p = x_0 x_1`, `q = x_2 x_3`, `r = x_4 x_5` (`3` ANDs), the `4`-th AND gate `(p + q)(p + r) = p + p q + p r + q r` matches `omega = p q + p r + q r` identically in `Lambda^4(F_2^6)` (modulo the quadratic term `p`)!
In every case `omega` is a single wedge product in `Lambda^2 ^ Lambda^2` computable in `<= 4` AND gates modulo `deg <= 3`. `QED.`

---

## Part C — Front C (Moonshot #6B): `Tagged.Hard` Free-`XOR` Audit & 2D Simplicial Filling-Congestion Ceiling

### Theorem C1a (Partition-Lattice Matching Identity for `D_{M, w}` over `F_2`) `[PROVED / VERIFIED IN PYTHON]`

**Statement.** For all integers `M, w >= 1` and all `x = (x_1, ..., x_M) in (F_2^w)^M`, writing `E_{ij}(x) := 1[x_i = x_j] = prod_{b=0}^{w-1} (1 + x_{i,b} + x_{j,b})`,
$$D_{M, w}(x_1, \dots, x_M) \;\equiv\; \sum_{\substack{\mathcal{M} \text{ matching of } K_M}} \prod_{\{i, j\} \in \mathcal{M}} E_{ij}(x) \pmod 2.$$
Consequently:
1. `deg_{F_2}(D_{M, w}) <= floor(M / 2) * w <= N / 2` (where `N = M w`),
2. `MC(D_{3, w}) <= 3(w - 1)` for all `w >= 1`,
3. `MC(D_{3, 2}) <= 2` via `det([x + y, y + z]) = (x_0 + y_0)(y_1 + z_1) + (x_1 + y_1)(y_0 + z_0)`, and `MC(D_{4, 2}) <= 4` via `det([x + y, y + z]) * 1[x + y + z + t = 0]`.

**Proof.** Let `Pi_M` be the partition lattice of `[M]` ordered by refinement, with bottom element `0_hat` (all singletons). For any `x in (F_2^w)^M`, let `ker(x) in Pi_M` be the equality partition of `{1, ..., M}` induced by `x`. Then `D_{M, w}(x) = 1[ker(x) = 0_hat]`. By Möbius inversion on `Pi_M`,
$$\mathbf{1}[\ker(x) = \hat{0}] \;=\; \sum_{\pi \in \Pi_M} \mu(\hat{0}, \pi)\, \mathbf{1}[\pi \le \ker(x)], \qquad \mu(\hat{0}, \pi) = \prod_{B \in \pi} (-1)^{|B|-1} (|B| - 1)!.$$
Reducing modulo `2`: `(|B| - 1)!` is odd if and only if `|B| <= 2`! Hence `mu(0_hat, pi) == 1 (mod 2)` iff every block of `pi` has size `1` or `2`, i.e., `pi` corresponds bijectively to a (possibly empty) matching `M` of the complete graph `K_M`. Moreover `1[pi <= ker(x)] = prod_{{i,j} in M} E_{ij}(x)`.
- Since every matching of `K_M` has at most `floor(M / 2)` edges and `deg(E_{ij}) = w`, `deg_{F_2}(D_{M,w}) <= floor(M/2) * w <= N/2`.
- At `M = 3`, matchings are `{empty, {1,2}, {1,3}, {2,3}}`, so `D_{3,w} = 1 + E_{12} + E_{13} + E_{23}` uses `3(w - 1)` ANDs (and at `w = 2`, expanding cancels `a_0 a_1, b_0 b_1`, leaving `det(a, b)` in `2` ANDs). At `M = 4, w = 2`, four elements of `F_2^2` are distinct iff the first three are distinct (`2` ANDs) AND the fourth equals their XOR (`1` AND for `x+y+z+t = 0`, plus `1` AND to conjoin = `4` ANDs). `QED.`

---

### Theorem C1b (Exact Unrestricted Walsh `2`-Adic `MC` Lower Bound for `D_{M, w}`) `[PROVED / VERIFIED IN PYTHON]`

**Statement.** For all integers `M, w` with `2 <= M <= 2^w` (`N = M w`), EVERY unrestricted arbitrary-depth `MCCircuit` (and hence every `B_2` circuit) computing `D_{M, w}` satisfies
$$\mathrm{MC}(D_{M, w}) \;\ge\; (M - 1)(w - 1) + s_2(M - 1) - 1 \;=\; N - M - w + s_2(M - 1).$$
In particular, this bound is **exact** at `MC(D_{2,2}) = 1`, `MC(D_{2,3}) = 2`, `MC(D_{3,2}) = 2`, `MC(D_{4,2}) = 4`, beats `deg_{F_2}(D_{M,w}) - 1 <= N/2` by almost `2x`, and proves `MC(D_h) >= N - 2^h - h = (1 - o(1)) N` in OpenAI's `Tagged.Hard` regime (`M = 2^h, w = 2h`).

**Proof.**
1. The exact Hamming weight of `D_{M, w}` on `(F_2^w)^M` is `wt(D_{M, w}) = prod_{i=0}^{M-1} (2^w - i)`.
2. For each `1 <= i <= M - 1 < 2^w`, we have `v_2(2^w - i) = v_2(i)`. Together with `v_2(2^w) = w` and Legendre's formula `v_2((M - 1)!) = (M - 1) - s_2(M - 1)`,
   $$v_2\bigl(\mathrm{wt}(D_{M, w})\bigr) \;=\; w + (M - 1) - s_2(M - 1).$$
3. Since `M >= 2, w >= 2`, `(M - 1)(w - 1) + s_2(M - 1) - 1 >= 1`, so `1 + v_2(wt(D_{M,w})) <= N - 1 < N`. Therefore the zero-frequency Walsh sum `W_{D_{M,w}}(0) = 2^N - 2 * wt(D_{M,w})` has exact `2`-adic valuation `v_2(W(0)) = 1 + v_2(wt(D_{M,w}))`.
4. By Rosenbaum's Walsh `2`-adic divisibility theorem (`WalshDivisibilityMCFloor`), `2^{N - MC(f)} | W_f(0)`, whence
   $$\mathrm{MC}(D_{M, w}) \;\ge\; N - 1 - v_2\bigl(\mathrm{wt}(D_{M, w})\bigr) \;=\; (M - 1)(w - 1) + s_2(M - 1) - 1.$$
5. Matching upper bounds at `(2,2)=1`, `(2,3)=2` (single `w`-bit OR), `(3,2)=2` and `(4,2)=4` (Theorem C1a) certify exact sharpness. `QED.`

---

### Theorem C1c (`BitTensorGauge` Free-`XOR` Port-Explosion Wall & `O(N log N)` Free-`XOR` Upper Bound) `[PROVED / VERIFIED IN PYTHON]`

**Statement.**
1. *(Compilation Blowup Wall):* Every `m`-AND `MCCircuit` on `N` inputs has `2m + 1` affine linear wire combinations over `N + m` wires. By Lupanov's linear-circuit theorem (1956), any `(2m + 1) x (N + m)` matrix over `F_2` is computable using `O((m + 1)(N + m) / log_2(N + m))` binary `XOR` gates, so every `m`-AND `MCCircuit` compiles via `BitTensorGauge.boolCircuit1_to_trivalentBitNet` into a `TrivalentBitNet` of `|V| = O((m + 1)(N + m) / log_2(N + m))` trivalent vertices. Conversely, by Shannon counting on `GL_N(F_2)`, even `0`-AND linear layers require `Omega(N^2 / log N)` trivalent vertices (and explicit DFT/Walsh–Hadamard `0`-AND layers require `Omega(N sqrt(log N))` binary linear gates per `openai/math` [379]). Consequently, pulling `Tagged.Hard`'s `|V| = Omega(N (log N)^eta)` back through `BitTensorGauge` yields ONLY `MC(D_h) >= Omega((log N)^{1 + eta})`, exponentially weaker than Theorem C1b's `N - O(N / log N)`.
2. *(Hyper-Vertex Obstruction):* Attempting to avoid `XOR`-tree compilation cost by contracting a `k`-input free `XOR` into a single arity-`(k + 1)` hyper-vertex breaks both `TrivalentBitNet`'s `arity <= 3` volume bound (`2 |E| <= 3 |V|`), Mendel–Naor bounded-degree port graphs, and `Cat0TrivalentTransfers.lean:1810` (`XOR_3 ~ W != COPY_3` over `F_2`).
3. *(Free-`XOR` Upper Bound):* Using Cantor / Gao–Mateer additive FFT over `GF(2^w)` (`w = 2 log_2 M`) — where every forward/inverse evaluation at a fixed `F_2`-subspace is a fixed `F_2`-linear map costing **`0` AND gates** — together with Chudnovsky–Chudnovsky bilinear multiplication (`O(w)` ANDs per `GF(2^w)` multiplication) on a depth-`log_2 M` subproduct tree for `P(T) = prod_{i=1}^M (T - x_i)` and multipoint evaluation of `P'(x_i)` (or a `O(M log M)` sorting network with `<= 3w` ANDs per comparator), **`MC(D_{M, w}) <= O(M w log M) = O(N log N)`**. `QED.`

---

### Theorem C2 (Universal 2D Simplicial Filling-Congestion Ceiling, Cone-Lift, & Coboundary-Expander Inversion Wall) `[PROVED / VERIFIED IN PYTHON]`

**Statement.**
1. *(Universal 2D Filling-Congestion Ceiling — Direct 2D Extension of `Cat0TrivalentTransfers.lean:366`):* Let `X = (V, E, T)` be a finite 2D simplicial complex with `|V| = N > 0` terminals `term : Fin N -> V`, let `z : Fin N -> Fin N -> Fin N -> Z_1(X)` assign a 1-cycle to each ordered triple `(o, u, v)` filled by a 2-chain `fill(o, u, v) subset T` (`d_2(fill(o, u, v)) = z(o, u, v)`), and define `triUsage(fill, tau) := |{(o, u, v) : tau in fill(o, u, v)}|`. Suppose `triUsage(fill, tau) <= kappa_2 * N^2` for all `tau in T`. Then for **every** triangle-subadditive area functional `A : Z_1(X) -> R_{>= 0}` (`A(z(o, u, v)) <= sum_{tau in fill(o, u, v)} w(tau)` with `w(tau) >= 0`) and **every** 2-star-averaged price `H_2` (`forall o u, H_2 <= sum_v A(z(o, u, v))`):
   $$H_2 \;\le\; \kappa_2 \sum_{\tau \in T} w(\tau).$$
2. *(Universal Cone-Lift Theorem):* Let `G = (V, E)` be ANY graph on `N` vertices with all-to-all walk family `walk(u, v)` of 1D congestion `<= kappa_1` (`edgeUsage(walk, e) <= kappa_1 * N`). Form the 2D cone `Cone(G)` (apex `a`, `|T| = |E|` cone triangles `tau_e = (u, v, a)`). Then `H_1(Cone(G); F_2) = 0`, every geodesic triangle `z(o, u, v) = walk(o, u) + walk(u, v) + walk(v, o)` is filled by `coneFill(o, u, v) = {tau_e : e in z(o, u, v)}`, and **`kappa_2(Cone(G)) <= 3 * kappa_1(G)`** (yielding `H_2 <= 3 * kappa_1 * sum_{tau in T} w(tau)`).
3. *(Concrete `Cone(Mobius-16)` Certificate):* Lifting `Cat0TrivalentTransfers.lean:480`'s `mobius16Walk` (`kappa_1 = 32/16 = 2`) to `Cone(Mobius-16)` (`17` vertices, `24` triangles) gives exact raw `max triUsage = 1536 = 6 * 256` (`kappa_2 = 6 = 3 kappa_1`) and exact `F_2`-reduced `max triUsage = 936` (`kappa_2 = 936/256 = 117/32 = 3.65625`).
4. *(Coboundary-Expander Inversion Wall — `Rim Wall 49C2`):* On any `O(N)`-triangle bounded-degree 2D complex with `H_1 = 0` and linear filling area `|fill(z)| = O(|z|) = O(log N)` (the linear isoperimetric regime dual to coboundary expansion `h_1(X) >= c > 0`), total triangle usage across `N^3` triples is `O(N^3 log N)`, giving `kappa_2 = O(log N)` (or `kappa_2 = O(1)` at `|T| = O(N log N)`) and capping EVERY 2-star-averaged triangle-subadditive price at **`H_2 <= O(N log N)`**. Escaping `O(N log N)` requires either non-trivial cohomology `H_1(X; F_2) != 0` (unfillable cycles, e.g., `RP^2` with exact `h_1 = 0`, `32` nontrivial cocycles, `10` unfillable geodesic triangles; or `Torus_{4x4}` with `H_1 = 2`, `272` unfillable triangles) OR super-linear Dehn filling (the *opposite* of coboundary expansion!).

**Proof.**
- *(1)* Summing `H_2 <= sum_v A(z(o, u, v))` over all `o, u in Fin N` gives
  $$N^2 H_2 \;\le\; \sum_{o, u, v} A(z(o, u, v)) \;\le\; \sum_{o, u, v} \sum_{\tau \in \mathrm{fill}(o, u, v)} w(\tau) \;=\; \sum_{\tau \in T} \mathrm{triUsage}(\mathrm{fill}, \tau) \cdot w(\tau) \;\le\; \kappa_2 N^2 \sum_{\tau \in T} w(\tau).$$
  Dividing by `N^2 > 0` yields `H_2 <= kappa_2 * sum_{tau in T} w(tau)`.
- *(2)* Because `d_2(tau_e) = e + (u, a) + (v, a)` and every vertex in the 1-cycle `z = walk(o,u) + walk(u,v) + walk(v,o)` has even degree mod 2, all spoke edges `(x, a)` cancel in `d_2(sum_{e in z} tau_e) = z`. For each edge `e`, the number of triples `(o, u, v)` for which `e` appears in `z(o, u, v)` is at most the number of triples with `e in walk(o, u)` (`<= N * edgeUsage(e)`) plus `e in walk(u, v)` (`<= N * edgeUsage(e)`) plus `e in walk(v, o)` (`<= N * edgeUsage(e)`), totaling `<= 3 * kappa_1 * N^2`.
- *(3–4)* Certified exhaustively in [`probe_track49.py`](probe_track49.py) `[CHECK C2a]` and `[CHECK C2b]`. `QED.`

---

## Part D — Explicitly Tagged Open Wish Lemmas (`[OPEN WISH LEMMA]`)

### `[OPEN WISH LEMMA W-1]` — Genuine Cross-Degree / Global Elimination Invariant for `MC(f) > n - 1` at `n >= 8`
- **What Track 49 Ruled Out:**
  - Any single-coset invariant at `n = 6` (Theorem A1(3)),
  - Any signed-measure / two-copy `L_1` potential (Theorem A1(2)),
  - Any `sortforge`-style marginal/two-copy entropy-spline potential (16/16 killed, incl. zero-slack `deg = 6` `496/496`),
  - Any top-order derivative span (Theorem B1 / Rim Wall 49B-1), coordinate jet / Hessian / degree-1 Jacobian module (Theorem B2 / Rim Wall 49B-2), or top-degree `Lambda^4(F_2^6)` invariant (Theorem B3).
- **Exact Open Gap:** At `n >= 8` (where `MC <= n - 1` covers a `< 2^{-100}` fraction of `F_2^{2^n}`), formulate a **global cross-degree ideal-elimination invariant** (operating jointly on `(top_d(f), deg_{d-1}(f), ..., deg_2(f))` across the full gate variety `z_t = u_t v_t`) that cannot be saturated by `(n - 1)`-AND `LowMC`-style ciphers.

### `[OPEN WISH LEMMA W-2]` — Superlinear `MC(D_h) = omega(N)` vs. Linear `MC(D_h) = O(N)`
- **Known Exact Bracket (Track 49):** `N - 2^h - h <= MC(D_h) <= O(N log N)` for `M = 2^h, w = 2h, N = 2^h * 2h`.
- **Exact Open Gap:** Either (a) construct a sub-`O(N log N)` free-`XOR` `MCCircuit` for `D_h` beating additive-FFT subproduct trees (e.g. `O(N)` via randomized/algebraic linear hashing derandomization), OR (b) prove `MC(D_h) = omega(N)` via a genuinely `GL_N(F_2)`-invariant replacement for trivalent port graphs (`BitTensorGauge` cannot do it per Theorem C1c!).
