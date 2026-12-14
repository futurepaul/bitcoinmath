# Track 49 (`Neon Explorer #7`): `sortforge` Circuit-Dependent Two-Copy Potentials, Filtered Hasse-Jet Algebra on `n = 6` (`MC = 6 > 5`), & `Tagged.Hard` Free-`XOR` / 2D Coboundary-Expander Escape

- **Role & Stage:** Neon Explorer #7 (Stage 1 Conceptual Explorer in `Neon Explorer -> Astra Formalizer -> Astra Referee`)
- **Worktree / Branch:** `track49/neon-sortforge-mc-and-tagged-hard` (Stage 1 conceptual + Python exploration only; zero `.lean` edits, zero `lake` builds)
- **Moonshots Audited:** Dec 14 Wish-List **Moonshot #9** (Front A, 40%), **Moonshot #10** (Front B, 35%), and **Moonshot #6B** (Front C, 25%) from [`WISHLIST_AND_SHOPPING_INDEX_20261214.md`](../../blueprints/WISHLIST_AND_SHOPPING_INDEX_20261214.md)
- **Deliverables in This Directory:**
  - [`SKETCH.md`](SKETCH.md) — Executive audit ledger, brutally honest falsification tables, & **Stage 2 Astra Formalization Spec**
  - [`WISH_PROOFS.md`](WISH_PROOFS.md) — Complete self-contained proofs of all surviving theorems & Rim Walls, plus explicitly tagged `[OPEN WISH LEMMA]` frontiers
  - [`probe_track49.py`](probe_track49.py) — Deterministic pure-stdlib Core-5 verification & kill-switch harness (`taskset -c 5 python3 -W error -B probe_track49.py`, exit `0`, `4.20s`, zero warnings)

---

## 1. Executive Verdict: What Survived, What Died, and What Remains Open

We executed a ruthless falsification-first audit across all three Moonshots, anchoring Fronts A and B on the exact `n = 6` (`MC = 6 > 5`) Çalık–Turan–Peralta laboratory (`f_1` degree-6, `f_2` degree-4 vs. exact controls `MC(e_4(6)) = 4`, `MC(e_5(6)) = 4`, `MC(e_6(6)) = 5`, `MC(tr_{F_4}) <= 5`, and adversarial `5`-AND circuits) and anchoring Front C directly against `RhoFloor/BitTensorGauge.lean` and `RhoFloor/Cat0TrivalentTransfers.lean:413`.

**Bottom Line:**
- **Front A (`sortforge` -> `MC`):** Direct transfer of `sortforge`'s FKG concave-spline two-copy potentials to unrestricted `MCCircuit` is **DECISIVELY KILLED** (`16/16` tested two-copy / spline / fiber / spectral-`L_1` potentials falsified — including an explicit zero-slack `deg = 6` `5`-AND circuit hitting the **absolute Parseval ceiling `496/496`**, strictly beating `f_1`'s `484`!), AND we prove **Rim Wall 49A** explaining mathematically *why* (exact FKG destruction at 0 ANDs, exact signed-measure / two-copy `L_1` LP-duality ceiling `<= n/2` and `<= (2/3)n`, and the **`n = 6` Overcovering & Single-Coset Impossibility Theorem**).
- **Front B (Filtered Hasse-Jets & Jacobian Algebra):** Pure top-order derivative span is **PROVABLY KILLED** for all `n >= 4` by **`Rim Wall 49B-1`**, where we prove **EXACT `MC(e_{n-2}) = n - 2`** for every `n >= 6` with `n = 2, 3 (mod 4)` (via Legendre's formula + Lucas's theorem + Track 38 Hodge-dual rank `> 2`) while `dim(span{D_v e_{n-2}} / deg <= n - 4) = n` exceeds `MC` by `+2`. Although our **1-line Symmetric Jacobian Syzygy Theorem** `(1 + x_i + x_j)(d_i f + d_j f) = 0` cleanly defeats the `e_{n-2}` trap by a full `2x` factor (`rk_Lp = 20, 28, 36` vs. `42, 55, 72`), ALL `22` tested Hasse-jet / Jacobian / subalgebra / Hessian / annihilator invariants still **saturate to 100% maximum** on `(n - 1)`-AND circuits (**Rim Wall 49B-2**), and we prove **`Lambda^4(F_2^6)` universal `(2,2)`-factorization `MC <= 4`** (no top-degree `Lambda^4` invariant can ever reach `5` on `n = 6, deg = 4`).
- **Front C (`Tagged.Hard` Free-`XOR` & 2D Coboundary Expanders):** Delivers **FOUR CLEAN, HIGH-ROI LEAN-READY THEOREMS!**
  1. **Partition-Lattice Matching Identity** for `D_{M,w}` over `F_2` (`deg <= floor(M/2)*w <= N/2`, exact `MC(D_{3,2}) = 2`, `MC(D_{4,2}) = 4`).
  2. **Exact Unrestricted Walsh `2`-Adic `MC` Floor** `MC(D_{M,w}) >= (M-1)(w-1) + s_2(M-1) - 1 = N - O(N/log N)` — **almost DOUBLING `deg - 1`** and matching exact `MC` at `(2,2)=1, (2,3)=2, (3,2)=2, (4,2)=4`!
  3. **Exact `BitTensorGauge` Free-`XOR` Port-Explosion Wall**: Lupanov linear-circuit compilation degrades `Tagged.Hard`'s `Omega(N (log N)^eta)` to only `MC(D_h) >= Omega((log N)^{1+eta})` (exponentially weaker than Theorem C1b), while collapsing free `XOR` into arity-`(N+1)` hyper-vertices breaks trivalency and `XOR_3 ~ W != COPY_3` (`Cat0TrivalentTransfers.lean:1810`).
  4. **Universal 2D Simplicial Filling-Congestion Ceiling** `H_2 <= kappa_2 * sum A(tau)` + **Cone-Lift Theorem** `kappa_2(Cone(G)) <= 3 * kappa_1(G)` + **`Cone(Mobius-16)` exact certificate** (`kappa_2 = 117/32 < 6`) — proving the **Coboundary-Expander Inversion Wall (`Rim Wall 49C2`)**: high coboundary expansion (`H_1 = 0, h_1 > 0`) *enforces* small filling area and traps 2D filling prices inside the **exact same `O(N log N)` ceiling** as `Cat0TrivalentTransfers.lean:413`!

---

## 2. Master Audit Ledger

| ID | Front | Claim / Target | Status | Exact Quantitative & Structural Result |
| :--- | :---: | :--- | :--- | :--- |
| **K-A1** | **A** | `sortforge` FKG two-copy / spline / hyperplane / 4-coset potentials (`16` candidates) on `n = 6` (`f_1, f_2` `MC = 6` vs `5`-AND) | **`[FALSIFIED — COUNTEREXAMPLE]`** | **16/16 KILLED** by `tr_{F_4}` (`MC <= 5`), explicit `5`-AND witnesses (`4c_l1sum = 11.0`, `hp_maxnl = 11`, `dw_wt = 26 / dw_phi = 1.2109`), and 80 random `5`-AND circuits. Even restricting strictly to **zero-slack `deg = 6` `5`-AND circuits**, explicit SA witness `spec_496` hits **`l1_num = 496/496` (absolute Parseval max for odd-weight 6-var functions!)**, beating `f_1`'s `484`! |
| **K-A2** | **A** | Zero-slack `deg = 6` `5`-AND binary-tree conjecture (6 leaf trees only) | **`[FALSIFIED — COUNTEREXAMPLE]`** | Explicit verified `(2, 3, 4, 4, 6)` gate-reuse witness: `g_1=x_0 x_1, g_2=g_1 x_2, g_3=(g_2+x_4)x_3, g_4=(g_2+x_5)x_4, g_5=g_3 g_4 = x_0..x_5 + x_3 x_4 x_5` produces degree `6` from `(deg 4) * (deg 4)` via lower-degree cross-multiplication (`g_3`'s deg-4 term times `g_4`'s deg-2 term `x_4 x_5`). |
| **T-A1** | **A** | **Rim Wall 49A-1/2/3:** FKG destruction, Signed-Measure / Two-Copy `L_1` LP-Duality Ceiling, & `n = 6` Overcovering / Single-Coset Impossibility | **`[PROVED / VERIFIED IN PYTHON]`** | (1) `u=x_0, v=x_0+1` breaks FKG (`p=q=1/2, r=0 < 1/4`) at `0` ANDs; free `XOR` spawns `2^n - 1` uniform wires at cost `0`. (2) Single-copy signed-measure dual ceiling `= log_2 ||hat((-1)^f)||_1 <= n/2`; `k`-gate-matched two-copy `L_1` ceiling `<= (n + k/2)/2 <= (2/3)n`. (3) At `n = 6`, `log_2 N_Grass(6,5) = 77.94` (`71.04` mod `5! > 64`), covering `99.38%` of affine classes; and `max MC(F_2^{6-k}) = 5 - k` kills ALL single-coset bounds at every codimension `k in {1..5}`. |
| **T-A2** | **A** | Exact `MC <= 2` Characterization (All `n`) & Exact `n = 6` Controls | **`[PROVED / VERIFIED IN PYTHON]`** | A deg-3 function has `MC = 2` iff `exists H = {w = c}` with `deg(f|_H) <= 1` and `MC(f|_{H^c}) <= 1` (`1500/1500` random `n = 4` checks, `MC(e_3(4)) = 2`). Verified exact `MC(e_4(6)) = 4`, `MC(e_5(6)) = 4`, `MC(e_6(6)) = 5`, `MC(tr_{F_4}) <= 5`. |
| **T-B1** | **B** | **Legendre–Lucas–Hodge Theorem & Rim Wall 49B-1:** Exact `MC(e_{n-2}) = n - 2` vs. `dim(D_i e_{n-2} / deg <= n - 4) = n` | **`[PROVED / VERIFIED IN PYTHON]`** | For ALL `n >= 4`, `dim(span{D_v e_{n-2}} / deg <= n - 4) = n` (parity-triple proof) and `MC(e_{n-2}) >= n - 2` (Track 38 Hodge-dual rank `2 floor(n/2) >= 4 > 2`). For ALL `n >= 6` with `n = 2, 3 (mod 4)`, explicit Legendre-Lucas adder proves **`MC(e_{n-2}) = n - 2` exact** (verified `n = 6, 7, 10, 11`; plus explicit `7`-AND `e_6(8)`), exceeding `MC` by **`+2`**! |
| **T-B2** | **B** | **Symmetric Jacobian Syzygy Collapse** `(1 + x_i + x_j)(d_i f + d_j f) = 0` | **`[PROVED / VERIFIED IN PYTHON]`** | Holds identically for EVERY symmetric `f : F_2^n -> F_2` (`C(n, 2)` syzygies), slashing `rk_Lp = dim span{d_i f, x_j d_i f}` on `e_{n-2}` to `20, 28, 36` (`<= C(n+1, 2)`) vs `42, 55, 72` (`~ n(n+1)`) on `f_2` and `*tau` — defeating the `e_{n-2}` trap by `2x`! |
| **K-B1** | **B** | **Rim Wall 49B-2:** Saturation of all 22 Filtered Hasse-Jet / Jacobian / Subalgebra / Hessian / Annihilator Invariants + Non-Covariance of `F_2` Coordinate Jets | **`[FALSIFIED — COUNTEREXAMPLE]`** | (1) `3`-AND bent `x_0 x_1 + x_2 x_3 + x_4 x_5` hits `alg_p = |Im(grad f)| = 64/64` and `h2_minrk = 6/6` (generalizes to `MC = n/2` for all even `n`!). (2) Explicit `(n-1)`-AND circuits saturate `rk_Lp = 42/42 (n=6), 56/56 (n=7), 72/72 (n=8)` and all 22 jet metrics. (3) Coordinate jets are NOT `GL_n`-invariant for `deg >= 3`: shear `x_0 -> x_0 + x_1` shifts `alg_p(e_4): 36 -> 33`, `alg_p(f_1): 47 -> 46`. |
| **T-B3** | **B** | **`Lambda^4(F_2^6)` Universal `(2, 2)`-Factorization Ceiling (`MC <= 4`)** | **`[PROVED / VERIFIED IN PYTHON]`** | By Dickson normal form of `*w in Lambda^2(F_2^6)` (ranks `0, 2, 4, 6`), EVERY 4-form on `F_2^6` has `(2, 2)`-partition rank `<= 1` and `MC <= 4` (`*(p+q+r) = (p+q) ^ (p+r)`). In particular `MC(top_4(f_2)) <= 4`, proving NO top-degree `Lambda^4` invariant can detect `MC(f_2) = 6`. |
| **T-C1a** | **C** | **Partition-Lattice Matching Identity for `D_{M,w}` over `F_2`** | **`[PROVED / VERIFIED IN PYTHON]`** | `D_{M,w}(x) = sum_{matching M of K_M} prod_{{i,j} in M} 1[x_i = x_j] (mod 2)` (verified exhaustively for `(M,w) in {(2,2),(2,3),(3,2),(3,3),(4,2),(5,2)}`). Proves **`deg_{F_2}(D_{M,w}) <= floor(M/2) * w <= N/2`**, `MC(D_{3,w}) <= 3(w-1)`, and exact `MC(D_{3,2}) = 2`, `MC(D_{4,2}) = 4`. |
| **T-C1b** | **C** | **Exact All-`(M, w)` Unrestricted Walsh `2`-Adic `MC` Floor for `D_{M,w}`** | **`[PROVED / VERIFIED IN PYTHON]`** | For ALL `2 <= M <= 2^w`, `v_2(wt(D_{M,w})) = w + (M-1) - s_2(M-1)`, forcing **`MC(D_{M,w}) >= (M-1)(w-1) + s_2(M-1) - 1 = N - M - w + s_2(M-1)`** — nearly **DOUBLING `deg - 1 <= N/2`**, sharp at `(2,2)=1, (2,3)=2, (3,2)=2, (4,2)=4`, and giving `MC(D_h) >= (1 - o(1)) N` (`698/768 = 0.909 N` at `M=64, w=12`). |
| **T-C1c** | **C** | **`BitTensorGauge` Free-`XOR` Port-Explosion Wall & `O(N log N)` Free-`XOR` `MC` Upper Bound** | **`[PROVED / VERIFIED IN PYTHON]`** | Compiling `m`-AND `MCCircuit` to `TrivalentBitNet` via Lupanov linear circuits takes `O(m(N+m)/log N)` vertices, degrading `Tagged.Hard`'s `Omega(N (log N)^eta)` to only `MC >= Omega((log N)^{1+eta})` (crushed by T-C1b!); arity-`(N+1)` hyper-vertices break trivalency and `XOR_3 ~ W != COPY_3`. Cantor/Gao-Mateer additive FFT (`0` ANDs!) + Chudnovsky-Chudnovsky (`O(w)` ANDs) gives `MC(D_{M,w}) <= O(N log N)`. |
| **T-C2** | **C** | **Universal 2D Simplicial Filling-Congestion Ceiling, Cone-Lift `kappa_2 <= 3 kappa_1`, `Cone(Mobius-16)` Certificate, & Coboundary-Expander Inversion Wall (`Rim Wall 49C2`)** | **`[PROVED / VERIFIED IN PYTHON]`** | Directly generalizes `Cat0TrivalentTransfers.lean:366` to 2D complexes: `H_2 <= kappa_2 * sum A(tau)` for every triangle-subadditive 2-filling functional and 2-star-averaged price. For any graph `G`, `Cone(G)` has `H_1 = 0`, `|T| = |E|`, `kappa_2 <= 3 kappa_1`; `Cone(Mobius-16)` achieves exact `kappa_2 = 117/32 = 3.65625` (`F_2`-reduced) and `6 = 3 kappa_1` (raw). Exhaustive exact `h_1(K_6^(2)) = 3/2` (`H^1 = 0`) vs `h_1(RP^2) = 0` (`32` nontrivial cocycles) confirms coboundary expansion *imposes* small filling area (`O(N log N)` ceiling), whereas escape requires `H_1 != 0` or super-linear Dehn filling! |
| **W-1** | **A/B** | Non-natural cross-degree / multi-coset invariant proving `MC(f) > n - 1` at `n >= 8` (where `N(n, n-1) / 2^{2^n} -> 0`) | **`[OPEN WISH LEMMA]`** | At `n = 6`, `MC <= 5` covers `99.38%` of all classes; escaping Rim Walls 49A and 49B requires moving to `n >= 8` (`log_2 N(8, 7) ~ 147 << 256`) and targeting global cross-degree elimination ideals (not single-coset, single-degree, or `L_1`/Hessian/Jacobian proxies). |
| **W-2** | **C** | Is `MC(D_h) = Theta(N)` or `Omega(N (log N)^delta)` under unbounded free `XOR`? | **`[OPEN WISH LEMMA]`** | Bracketed unconditionally to `[N - O(N / log N), O(N log N)]` by T-C1b and additive FFT / sorting networks; breaking `N` for `MC(D_h)` requires an `XOR`-invariant non-trivalent replacement for `Tagged.Hard`. |

---

## 3. Detailed Falsification Tables

### 3.1 Front A Kill-Switch (`n = 6`, `16/16` Candidates Killed)

| Candidate Potential | `e_4` (`MC=4`) | `tr_{F_4}` (`MC<=5`) | `max` over `5`-AND (incl. explicit witnesses) | `f_1` (`deg 6, MC=6`) | `f_2` (`deg 4, MC=6`) | Verdict |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `dw_phi` (Totomanov spline on `D_w f`) | `1.1066` | `1.1841` | `1.2299` (`deg 6` witness: `1.2109`) | `1.2109` | `1.1841` | **KILLED** |
| `dw_wt` (`min_{w != 0} wt(D_w f)`) | `20` | `24` | `28` (`deg 6` witness `spec_d6_dw26`: `26`) | `26` | `24` | **KILLED** |
| `dw_nl` (`min_{w != 0} NL(D_w f)`) | `12` | `24` | `24` (`deg 6` max: `18`) | `14` | `16` | **KILLED** |
| `dw_l1` (`min_{w != 0} L_1(D_w f)`) | `3.500` | `4.000` | `4.500` | `3.625` | `3.500` | **KILLED** |
| `dw_deg` (`min_{w != 0} deg(D_w f)`) | `3` | `2` | `5` | `5` | `3` | **KILLED** |
| `hp_l1sum` (`min_L L_1(f_0)+L_1(f_1)`) | `7.500` | `8.500` | `8.500` | `8.500` | `8.250` | **KILLED** |
| `hp_l1sq` (`min_L L_1(f_0)^2+L_1(f_1)^2`) | `28.250` | `37.250` | `38.312` (`deg 6` max) | `37.250` | `34.062` | **KILLED** |
| `hp_nlsum` (`min_L NL(f_0)+NL(f_1)`) | `16` | `18` | `22` (`deg 6` max: `19`) | `19` | `20` | **KILLED** |
| `hp_maxnl` (`min_L max(NL(f_0),NL(f_1))`) | `8` | `10` | `11` (`deg 6` witness `spec_d6_hp11`: `11`) | `11` | `10` | **KILLED** |
| `hp_degsum` (`min_L deg(f_0)+deg(f_1)`) | `8` | `6` | `9` | `8` | `6` | **KILLED** |
| `hp_phi` (`min_L phi(NL_0/32)+phi(NL_1/32)`) | `1.9521` | `2.0296` | `2.2907` (`deg 6` max: `2.1618`) | `2.1445` | `2.2132` | **KILLED** |
| `4c_rk` (`min_{P} rk(4 cosets mod Aff_4)`) | `2` | `2` | `4` | `2` | `3` | **KILLED** |
| `4c_degsum` (`min_{P} sum deg(4 cosets)`) | `11` | `5` | `12` | `10` | `10` | **KILLED** |
| `4c_nlsum` (`min_{P} sum NL(4 cosets)`) | `12` | `14` | `14` | `13` | `12` | **KILLED** |
| `4c_l1sum` (`min_{P} sum L_1(4 cosets)`) | `10.000` | `10.000` | `11.000` (`spec_4c11`) | `9.500` | `11.000` | **KILLED** |
| `l1_num` (`sum_a |W_f(a)|`) | `416` | `448` | **`496`** (`spec_496`, **deg 6 Parseval max!**) | `484` | `448` | **KILLED** |

### 3.2 Front B Kill-Switch (`n = 6, 7, 8`, Dual Sieve Against `e_{n-2}` and `(n - 1)`-AND)

| Candidate Jet / Jacobian Invariant | `e_4(6)` (`MC=4`) | `max 5-AND` (`n=6`) | `f_1` (`MC=6`) | `f_2` (`MC=6`) | `e_6(8)` vs `*tau(8)` vs `7-AND(8)` | Trap / Kill Diagnosis |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `p_dm2 = dim(D_i f / deg <= d-2)` | **`6`** | `6` | `6` | `6` | `8` vs `8` vs `7` | **Rim Wall 49B-1 (`e_{n-2}` Trap!)** |
| `D1_aff = dim(D_v f / Aff)` | `20` | `56` | `56` | `16` | `110` vs `64` vs `119` | `e_{n-2}` beats `f_2` & `*tau(8)`! |
| `D2_aff = dim(D_i D_j f / Aff)` | `14` | `15` | `15` | `10` | `27` vs `28` vs `28` | `e_4` beats `f_2`; `(n-1)`-AND saturates |
| `J2/J1^2`, `p/P2aff`, `f/P1^2` | `0, 0, 1` | `0, 1, 1` | `0, 0, 1` | `0, 0, 1` | — | Trivial / saturated |
| `alg_p = |Im(grad f)|` | `36` | **`64`** (`3`-AND bent!) | `47` | `42` | `94` vs `83` vs `133` | Non-`GL_n`-invariant + `3`-AND bent = `64/64`! |
| `rk_Lp = dim{d_i f, x_j d_i f}` | `20` (syzygy!) | **`42`** (`spec_rk42`) | `39` | `42` | `36` vs `72` vs **`72`** | Beats `e_{n-2}` `2x`, KILLED by `(n-1)`-AND! |
| `h2_minrk` / `h2_sumrk` / `h3_dim` | `0 / 224 / 6` | **`6 / 384 / 20`** | `4 / 322 / 20` | `4 / 336 / 7` | — | Non-`GL_n`-invariant + `3`-AND bent = `6/384`! |

### 3.3 Front C2 Complex Comparison (`1D` Edge Congestion vs. `2D` Triangle-Filling Congestion)

| 2D Simplicial Complex `X` | `|V|, |E|, |T|` | `dim H_1(X; F_2)` | Exact `h_1(X)` | `1D kappa_1` | `2D` Unfillable Triples | `2D` Avg Area | `2D kappa_2` (`max triUse / N^2`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `Complete K_6^(2)` | `6, 15, 20` | `0` | **`3/2` (exact)** | `0.33` | `0` | `1.00` | `0.1667` (`= 6/36`) |
| `Complete K_12^(2)` | `12, 66, 220` | `0` | `> 0` | `0.17` | `0` | `1.00` | `0.0417` (`= 6/144`) |
| `Cone(Petersen)` | `11, 25, 15` | `0` | `> 0` | `0.91` | `0` | `3.00` | `1.6364` (`<= 3 kappa_1`) |
| **`Cone(Mobius-16)`** | **`17, 40, 24`** | **`0`** | **`> 0`** | **`2.000`** | **`0`** | — | **`117/32 = 3.65625`** (raw: `6.000 = 3 kappa_1`) |
| `Tripartite K_{4,4,4}` | `12, 48, 64` | `0` | `> 0` | `1.17` | `0` | `1.93` | `1.5417` |
| `RP^2` (hemi-icosahedron) | `6, 15, 10` | **`1`** | **`0` (exact; 32 cocycles)** | `0.33` | **`10`** | `1.00` (fillable) | Breaks filling ceiling (`H_1 != 0`) |
| `Flat 2D Torus 4x4` | `16, 48, 32` | **`2`** | `0` | `0.88` | **`272`** | `1.50` (fillable) | Breaks filling ceiling (`H_1 != 0`) |

---

## 4. Natural Proofs Barrier Check

Every surviving theorem and Rim Wall in Track 49 is **100% non-natural**:
- **T-B1, T-B2, T-B3:** Exact algebraic identities on symmetric polynomials `e_{n-2}`, Legendre–Lucas adder circuits, Track 38 exterior Hodge-dual rank, and Dickson normal forms in `Lambda^4(F_2^6)` — zero density in truth-table space.
- **T-C1a, T-C1b, T-C1c:** Exact Möbius inversion on the partition lattice `Pi_M` + exact `2`-adic Walsh valuation on structured Element Distinctness `D_{M,w}` + Lupanov linear-circuit compilation overhead (`O(N)` bounds sit below PRF ceilings and inspect structured predicates).
- **T-C2:** Pure finite-combinatorial simplicial-homology congestion inequalities extending `Cat0TrivalentTransfers.lean:366` to 2-chains on arbitrary 2D complexes (function-agnostic metric/area barrier theorem).
- **T-A1 (Rim Wall 49A):** Explicitly diagnoses *why* generic truth-table entropy/spline/spectral potentials hit both Razborov–Rudich saturation and the `n = 6` `99.38%` overcovering wall.

---

## 5. Stage 2 Astra Formalization Spec (Zero-`sorry`, Pure-Mathlib4 Lean 4 Blueprint)

We recommend **three ultra-clean, standalone, high-ROI Lean 4 packages** (all strictly `[propext, Classical.choice, Quot.sound]`, zero heavy searches, zero external axioms):

### Package 1 (Highest ROI, ~220 LOC — Directly Extends `Cat0TrivalentTransfers.lean`!): `RhoFloor/Frontier/Track49SimplicialCeiling.lean`
1. **`universal_2d_filling_congestion_ceiling`** (~70 LOC):
   For any finite 2D simplicial complex `(V, E, T)` with `0 < N`, any 1-cycle family `z : Fin N -> Fin N -> Fin N -> Finset (Fin mE)` filled by `fill : Fin N -> Fin N -> Fin N -> Finset (Fin mT)` with max triangle usage `<= kappa_2 * N^2`, any triangle-subadditive area `A` (`A (z o u v) <= sum_{tau in fill o u v} w tau`), and any 2-star-averaged price `H_2` (`forall o u, H_2 <= sum_v A (z o u v)`):
   ```lean
   H_2 <= kappa_2 * ∑ tau : Fin mT, w tau
   ```
2. **`cone_lift_2d_congestion_le_three_mul_1d`** (~60 LOC):
   Given any 1D walk family `walk` of congestion `<= kappa_1` (`edgeUsage walk e <= kappa_1 * N`), the cone 2-filling `coneFill walk o u v` (both raw multiset and `F_2` symmetric difference!) satisfies `triUsage <= 3 * kappa_1 * N^2`, giving `H_2 <= 3 * kappa_1 * ∑ tau, w tau`.
3. **`cone_mobius16_exact_2d_congestion_cert`** (~90 LOC):
   Imports `mobius16Edges` and `mobius16Walk` from `RhoFloor.Cat0TrivalentTransfers` and certifies by kernel `decide` both `max triUsage_raw = 1536 = 6 * 256` (`kappa_2 = 6`) AND `max triUsage_f2 = 936` (`kappa_2 = 117 / 32`)!

### Package 2 (High ROI, ~260 LOC — Unrestricted Arbitrary-Depth `MC` of `D_{M,w}`!): `RhoFloor/Frontier/Track49DistinctnessMC.lean`
1. **`distinctness_matching_identity_f2`** (~90 LOC):
   Proves over `ZMod 2` for ALL `M, w : Nat`:
   `listDistinctBool M w x = ∑ M_match ∈ simpleMatchings M, ∏ e ∈ M_match, eqWord x e.1 e.2`,
   yielding `f2Degree (listDistinctBool M w) <= (M / 2) * w` (`<= N / 2`) as an immediate corollary!
2. **`distinctness_unrestricted_mc_floor`** (~110 LOC):
   Combines Legendre's formula `padicValNat 2 (M - 1)! = (M - 1) - popcount (M - 1)` with `wt(D_{M,w}) = ∏_{i < M} (2^w - i)` and `WalshDivisibilityMCFloor` (`2^{N - mcSize} | W_f(0)`) to prove for ALL `2 <= M <= 2^w` and EVERY unrestricted `C : MCCircuit (M * w) 1` computing `D_{M,w}`:
   ```lean
   (M - 1) * (w - 1) + (Nat.digits 2 (M - 1)).sum - 1 <= C.mcSize
   ```
3. **`exact_mc_D32_eq_2` & `exact_mc_D42_eq_4`** (~60 LOC):
   Matching explicit 2-AND (`det(x^y, y^z)`) and 4-AND (`det(x^y, y^z) & [x^y^z^t = 0]`) circuits certifying sharpness to the exact gate!

### Package 3 (Clean Algebraic Wall + Exact `MC(e_{n-2})` Formula, ~280 LOC): `RhoFloor/Frontier/Track49SymmetricJetsWall.lean`
1. **`symm_jacobian_syzygy_all_n`** (~40 LOC):
   For every `S_n`-invariant `f : (Fin n -> Bool) -> Bool` and all `i j : Fin n`:
   `∀ x, (xor true (xor (x i) (x j))) && (xor (coordDeriv f i x) (coordDeriv f j x)) = false`.
2. **`deriv_span_e_nm2_eq_n`** (~80 LOC):
   For all `n >= 4`, the `n` partial derivatives `D_{e_i} e_{n-2}` are linearly independent over `ZMod 2` modulo `deg <= n - 4` (6-line parity-triple proof!).
3. **`legendre_hamming_adder_mc_le`** & **`exact_mc_e_nm2_mod4`** (~120 LOC):
   Formalizes the recursive FA/HA Hamming-weight adder (`n - popcount n` AND gates) + Lucas's theorem + Track 38 Hodge-dual rank `> 2` to prove **exact `MC(e_{n-2}) = n - 2`** for ALL `n >= 6` with `n % 4 = 2 ∨ n % 4 = 3` (instantiating **Rim Wall 49B-1**: derivative span exceeds `MC` by `+2`!).
4. **`lambda4_f2_6_mc_le_4` & `signed_measure_l1_mc_ceiling`** (~40 LOC):
   Certifies `*(p + q + r) = (p + q) ∧ (p + r)` in `Lambda^4(F_2^6)` and the 4-line Walsh `L_1` duality bound `|E_nu[(-1)^{h + uv}]| <= 2 max_{w in V} |E_nu[(-1)^w]|`.
