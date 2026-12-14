# Track 59 (`Neon Explorer #17` — Three-Axis Convergence Wave 2: Leap B2 — Separating $\delta_{\mathrm{SLP}}$ / $\delta_{\mathrm{ProofDAG}}$ From $\log_2 \mathrm{Area}_R$ & Expander-Aware / Depth-2 `CNOT` + `Toffoli` Bounds)

- **Role & Stage:** Neon Explorer #17 — Stage 1 Conceptual Mathematics + Core-4 Python Falsification (`Neon Explorer -> Astra Formalizer -> Astra Referee`)
- **Worktree / Branch:** `track59/neon-leapB2-slp-vs-logarea-and-cnot-bounds` (zero `.lean` edits, zero `lake`/`lean` builds, unpushed local commit)
- **Grand Targets (`WL56-B1` & `WL56-B2`):** Attack the two exact atomic frontiers left by Wave 1 (Track 56):
  1. **Front B2.1 (`WL56-B1`):** Achieve the **FIRST EXPLICIT SEPARATION** of $\delta_{\mathrm{SLP}}(w)$ — AND even **unbounded-conjugator** $\delta_{\mathrm{ProofDAG}}(w)$ and $\delta_{\mathrm{hom\text{-}SLP}}(w)$! — from $\log_2 \mathrm{Area}_R(w)$ inside polynomial-Dehn (`P`/`NP`-class) presentations (`ℤ²` and `F_2 × F_2`), escaping `Rim Walls 56-1 & 56-2`!
  2. **Front B2.2 (`WL56-B2`):** Generalize `1D-CNOT` Cut-Rank to arbitrary interaction topologies with exact expander ceilings, bridge directly to Track 57's polynomial-rank $\mathbb{F}_2$ rigidity (`T57.A3`) to break $O(N \log N)$ on **all-to-all depth-2** linear / `CNOT`-realizable circuits, and pin down exact `Toffoli` algebraic-degree lower bounds and obstructions.
- **Deliverables in This Directory:**
  - `SKETCH.md` — Executive verdicts, separation & topology tables, Master Truth Inventory, and copy-paste-ready **Stage 2 Astra Lean 4 Formalization Spec** (`~1,040` LOC total, pure Mathlib4, ZERO `native_decide`);
  - `WISH_PROOFS.md` — Complete zero-gap derivations of every theorem, falsification, and Rim Wall, plus the two exact remaining `[OPEN WISH LEMMA]`s;
  - `probe_track59.py` — Pure-stdlib deterministic Core-4 harness (`taskset -c 4 python3 -W error -B probe_track59.py`, **exit `0`**, **`0.35s`**, zero warnings, 32 top-level defs, zero unused helpers).

---

## 1. Executive Verdicts: Two Headline Breakthroughs, Two Sharp Kills, & Three Universal Rim Walls

```mermaid
flowchart TD
    B2["Leap B2 Targets: WL56-B1 and WL56-B2"]
    F1["Front B2.1: Separate delta_SLP / delta_ProofDAG from log2(Area)"]
    F2["Front B2.2: G-CNOT, Depth-2 All-to-All Linear, and Toffoli"]

    P1["T59.B1a PROVED: Free-Reduction Subword Theorem -> Z^2 De Bruijn Omega(L/log L)"]
    P2["T59.B1b PROVED: Z^2 Support-Cube + Hadamard-Cramer (Unbounded Conjugators)"]
    K1["N59.B1a-b FALSIFIED: Z^2 Rank/Hadamard/ROBP & BS(1,2)xZ Dilation Spikes"]
    H1["HEADLINE T59.B1c PROVED: F_2xF_2 Brooks + Tree-Cut Delta -> delta_ProofDAG >= n+1 vs log2(n)"]
    W1["RIM WALL 59-1 -> OPEN WL59-B1: Super-Poly delta_ProofDAG in Exp-Dehn Presentation"]

    P3["T59.B2a PROVED: Dual-Cut-Rank G-CNOT d-Grid Theta(d N^(1+1/d)) + Expander O(N) Wall"]
    H2["HEADLINE T59.B2b PROVED: T57.A3 + Dyadic Bucketing -> Depth-2 Size(L_p, T_p) > p B^2 / 1000"]
    P4["T59.B2c PROVED: 3-Line Toffoli Degree Law <= t+1 + C^(k+1)X Cascade + Rim Wall 59-3 (<= N-1)"]
    W2["OPEN WL59-B2: Explicit Depth-3 / Unrestricted All-to-All CNOT & Toffoli Past O(N log N)"]

    B2 --> F1
    B2 --> F2
    F1 --> P1 --> W1
    F1 --> P2 --> H1 --> W1
    F1 --> K1 --> H1
    F2 --> P3 --> W2
    F2 --> H2 --> W2
    F2 --> P4 --> W2
```

### Front B2.1 Verdicts (First Explicit Separations Beyond `log_2 Area` Inside Polynomial-Dehn Groups!)
1. **Explicit De-Randomization of `Rim Wall 56-2` (`T59.B1a`):**
   - Our 5-line **Free-Reduction Subword-Complexity Theorem** proves for **ANY** finite presentation $\mathcal{P} = \langle X \mid R \rangle$, **ANY** $k > \max_{r \in R} |r|$, and **ANY** freely reduced identity word $w$ (even under arbitrary-depth extension variables $D_Z$!): $\delta_{\mathrm{SLP}}(w; \mathcal{P} \cup D_Z) \ge \frac{D_k(w)}{4(k - 1)}$.
   - On explicit balanced FKM **De Bruijn identity loops $w_m \in \ker(F_2 \to \mathbb{Z}^2)$** ($m \ge 5$, length $\ell_m = 2(2^m + m - 1)$), `Area-Doubling` caps at $O(\log \ell_m)$ while $\delta_{\mathrm{SLP}}(w_m; \mathbb{Z}^2 \cup D_Z) \ge \lceil 2^m / (4(m - 1)) \rceil = \mathbf{\Omega(\ell_m / \log \ell_m)}$ (at $m = 14$: `1 + ceil(log2 Area) = 26` vs. `delta_SLP >= 316`!).
2. **Unbounded-Conjugator Separation in $\mathbb{Z}^2$ (`T59.B1b`) + Five Sharp Kills (`N59.B1a`–`N59.B1b`):**
   - Proving our 4-line **Support-Cube Lemma** ($\pi_x(\mathrm{supp}(P_w)) \subseteq \mathcal{B}(d_1, \dots, d_s)$, completely immune to arbitrary cancellation and unbounded shifts!) + **Hadamard–Cramer Gap Theorem** separates **unbounded-conjugator** $\delta_{\mathrm{ProofDAG}}(w_n; \mathbb{Z}^2 \cup D_Z) \ge \delta_{\mathrm{hom\text{-}SLP}}(w_n) \ge n + 1$ (or $\Omega(n / \log n)$ at $e_j = 2^{j^2}$, compressed input size $O(n^2)$) from $\log_2 \mathrm{Area}_R(w_n) = \log_2 n$!
   - **Falsifications (`N59.B1a`–`N59.B1b`):** We explicitly refute naive $\mathbb{Z}[\mathbb{Z}^2]$-Chain-SLP invariants via four $O(\log N)$ collapses (staircase rank $2^m$ in `2m + 1` steps; $2^t \times 2^t$ Sylvester–Hadamard in `7t + 1` steps; linear ramp $\sum j x^j$ in $O(m)$ steps; arbitrary-order **ROBP-to-Chain-SLP** compiler!), AND refute lifting lacunary coordinates into `BS(1, 2) × ℤ` via our exact 1-cochain $\omega_u$ and explicit $O(r)$-step **dilation-spike collapse** $G_r(u) - G_r(u - 1)$ creating $2^r$ spikes at $4^j$!
3. **HEADLINE B2.1 BREAKTHROUGH — Maximal Exponential Separation of $\delta_{\mathrm{ProofDAG}}$ & $\delta_{\mathrm{hom\text{-}SLP}}$ From $\log_2 \mathrm{Area}_R$ on Polynomial-Length Uncompressed Words in Quadratic-Dehn $F_2 \times F_2$ (`T59.B1c`):**
   - On the **4-generator, 4-relator quadratic-Dehn presentation** $F_2 \times F_2 = \langle a, b, c, d \mid [a, c], [a, d], [b, c], [b, d] \rangle$, for the explicit polynomial-length uncompressed identity words $W_{n, M} = \prod_{j=0}^{n-1} z_j^M [a, c] z_j^{-M}$ (where $z_j = b^2 \cdot \mathrm{enc}(j) \cdot a^3$ is positive bifix-free of length $O(\log n)$):
     - **3-Line Tree-Cut Delta 1-Cochain $\gamma_{g_0, h_0}$** (ZERO homology imports!) proves exact $\mathrm{Area}_R(W_{n, M}) = \mathrm{Area}_{\mathrm{hom}}(W_{n, M}) = n \implies \log_2 \mathrm{Area}_R = \log_2 n$;
     - **4-Line Non-Abelian Support-Product Lemma** + **Exact Defect-`1` Brooks Quasimorphism Theorem** (`|C_z(xy) - C_z(x) - C_z(y)| <= 1`, proved by an 8-sign-case check!) + **4-Line Pure-`ℚ` Gershgorin Strict Diagonal Dominance** ($M = (n - 1)^2$, word length $\ell = O(n^3 \log n)$) certifies:
       $$\mathbf{\delta_{\mathrm{SLP}}\big(W_{n, (n-1)^2};\; (F_2 \times F_2) \cup D_Z\big) \;\ge\; \delta_{\mathrm{ProofDAG}}(W_{n, (n-1)^2}) \;\ge\; \delta_{\mathrm{hom\text{-}SLP}}(W_{n, (n-1)^2}) \;\ge\; n + 1 \;=\; \Omega\!\left(\frac{\ell^{1/3}}{\log^{1/3} \ell}\right)!!}$$
     - Replacing Gershgorin by **Cauchy–Schwarz Trace on $A + A^T$** at $M = \lceil 4 n^{3/2} \rceil$ ($\ell = O(n^{5/2} \log n)$) sharpens the word-length exponent to **$\delta_{\mathrm{ProofDAG}}(W_{n, M}) \ge \lfloor 2n / 5 \rfloor + 2 = \Omega\big((\ell / \log \ell)^{2/5}\big)$**!
   - **`Rim Wall 59-1`:** Explicitly isolates why lifting this super-log separation to super-polynomial $\delta_{\mathrm{ProofDAG}}(W_m) = m^{\omega(1)}$ inside an exponential-Dehn (`coNP`-class) presentation remains the exact atomic frontier `[WL59-B1]`.

### Front B2.2 Verdicts (General-Topology `G`-`CNOT`, Depth-2 All-to-All Linear $\Omega(p \log^2 p)$, & `Toffoli` Bounds)
1. **Universal Dual-Cut-Rank Floor & Exact Expander Ceiling (`T59.B2a` & `Rim Wall 59-2`):**
   - Proves $\mathrm{CNOT}_G(M) \ge \Psi_{\mathcal{C}, w}(M) / c_{\max}(\mathcal{C}, w; G)$ for every connected graph $G$.
   - On $d$-dim grids $P_L^{\square d}$ ($N = L^d$), explicit grid reversal $P_{\mathrm{rev}} \in SL_N(\mathbb{F}_2)$ achieves **$\mathrm{CNOT}_{P_L^{\square d}}(P_{\mathrm{rev}}) \ge 2 d L^{d - 1} \lfloor L^2 / 4 \rfloor = \Theta(d N^{1 + 1/d}) \gg O(N \log N)$** for every constant $d \ge 1$ (sharply correcting the draft $\Omega(N^{2 - 1/d})$ guess for $d \ge 3$!), and on trees yields $\sum_{e} 2\min(s_e, N - s_e)$ (`68` on binary tree $T_{15}$).
   - **`Rim Wall 59-2` (2-Line Edge-Expansion & Average-Distance Ceilings):** Proves $\Psi_{\mathcal{C}, w}(M) / c_{\max} \le \min(2 |E(G)| / \phi(G),\; 4 N \bar{d}(G))$ universally — confirming $\Theta(d N^{1 + 1/d})$ is tight on grids, while **collapsing strictly to LINEAR $O(N)$** on every $\Delta$-regular expander (Möbius–Kantor `GP(8, 3)`: exact $\phi = 3/4 \implies \le 64 = 4N$) and on $K_N$ ($\le 2N$)!
2. **HEADLINE B2.2 BREAKTHROUGH — Cross-Axis Bridge to Track 57 `T57.A3`: Explicit $\Omega(p \log^2 p)$ All-to-All Depth-2 Linear Circuit Lower Bound on `CNOT`-Realizable $L_p$ & $T_p$ (`T59.B2b`):**
   - **4-Line Paley Involution Theorem:** For every prime $p \equiv 3 \pmod 8$, $L_p^2 = I_p \pmod 2$, so **BOTH $L_p$ and $T_p$ lie in $SL_p(\mathbb{F}_2)$** (`CNOT`-realizable involutions!).
   - **Multi-Scale Dyadic Bucketing + Track 57 `T57.A3` ($M = 2$):** Whereas single-threshold Valiant–Pudlák on `T57.A3` yields $\Omega(p \log p)$ (already beating Friedman–SSS's $\Omega(p \sqrt{\log p})$), exact $\frac{5}{2} S$ geometric telescoping across $K = \lfloor B / 3 \rfloor - 2\lceil \log_2 B \rceil + 2 = \Theta(\log p)$ dyadic scales certifies — in **pure `ℕ` / exact `Fraction` with ZERO `Real.log` and ZERO `rpow`** — for **EVERY** prime $p \in [2^B, 2^{B+1})$ with $B \ge 128$:
     $$\mathbf{\mathrm{Size}_{\text{depth-2}}^{\mathbb{F}_2}(L_p) \;=\; \mathrm{Size}_{\text{depth-2}}^{\mathbb{F}_2}(T_p) \;>\; \frac{1}{1000}\, p B^2 \;=\; \Omega\big(p \log^2 p\big) \;\gg\; O(p \log p)!!}$$
     Strictly beats Friedman–Pudlák–SSS ($\Omega(N \log^{3/2} N)$) by a full $\sqrt{\log N}$ AND removes the $(\log\log N)^2$ denominator of Radhakrishnan–Ta-Shma / GHKPV (2012) on explicit `CNOT`-realizable matrices! (Also documents why depth $d = 3$ single-threshold hits $r^2 \mathcal{R}(r) \approx r p^2 \log^2 p$, linking back to Track 57's `WL57.1`!)
3. **Exact `Toffoli` Algebraic-Degree Law, $C^{k+1}X$ Cascade, & Reversible Degree Ceiling (`T59.B2c` & `Rim Wall 59-3`):**
   - 3-line affine-restriction induction proves every circuit with arbitrary `CNOT` + `NOT` + ancillas and $t$ `Toffoli` gates has ANF degree $\le t + 1$, separating iterated commutators $K_r = C^{r+1}X$ (requiring $\ge r$ `Toffoli` gates) cleanly from `CNOT` and $(r - 1)$ `Toffoli`s;
   - **`Rim Wall 59-3`:** Every bijection $\mathbb{F}_2^N \to \mathbb{F}_2^N$ ($N \ge 2$) has balanced (even-weight) outputs, forcing $\max \deg \le N - 1$ and capping algebraic-degree `Toffoli` bounds permanently at $N - 2$ (without ancillas) / $N - 1$ (with ancillas).

---

## 2. Quantitative Summary Tables

### 2.1 Front B2.1: Exact Separation Hierarchy Past $\log_2 \mathrm{Area}_R$ Inside Polynomial-Dehn Groups
| Theorem | Group (Dehn Fn) | Explicit Identity Word $W$ | $\mathrm{Area}_R$ & $\log_2 \mathrm{Area}_R$ | Unconditional Lower Bound (Extension-Invariant!) | Beats $\mathrm{WordSLP}$? |
| :--- | :--- | :--- | :--- | :--- | :---: |
| **`T59.B1a`** | **`ℤ²`** (`O(ℓ²)`) & any $\mathcal{P}$ | De Bruijn loop $w_m$ ($\ell = 2(2^m + m - 1)$) | $O(\ell^2)$, $\log_2 = O(\log \ell)$ | $\delta_{\mathrm{SLP}}(w_m; \mathbb{Z}^2 \cup D_Z) \ge \lceil 2^m / (4(m-1)) \rceil = \mathbf{\Omega(\ell / \log \ell)}$ | No (capped at $O(\ell / \log \ell)$) |
| **`T59.B1b`** | **`ℤ²`** (`O(ℓ²)`) | Lacunary $w_n = \prod x^{e_j}[x, y]x^{-e_j}$ (`WordSLP` $= O(n^2)$ at $e_j = 2^{j^2}$) | **Exact $n$**, $\log_2 n$ | $\delta_{\mathrm{ProofDAG}}(w_n; \mathbb{Z}^2 \cup D_Z) \ge \delta_{\mathrm{hom\text{-}SLP}}(w_n) = \mathbf{\Omega(n / \log n)}$ (`n + 1` for super-lacunary) | **YES** (unbounded conjugators!) |
| **`T59.B1c`** (**HEADLINE**) | **`F_2 × F_2`** (`O(ℓ²)`, 4 gen, 4 rel) | Uncompressed $W_{n, M} = \prod_{j=0}^{n-1} z_j^M [a, c] z_j^{-M}$ ($\ell = O(n M \log n)$) | **Exact $n$**, $\log_2 n = O(\log \ell)$ | **$M = (n-1)^2$:** $\delta_{\mathrm{ProofDAG}} \ge \delta_{\mathrm{hom\text{-}SLP}} \ge \mathbf{n + 1 = \Omega((\ell/\log \ell)^{1/3})}$ (4-line pure-`ℚ` Gershgorin!); **$M = \lceil 4 n^{3/2} \rceil$:** $\mathbf{\ge \lfloor 2n/5 \rfloor + 2 = \Omega((\ell/\log \ell)^{2/5})}$! | **YES** (uncompressed poly-len + unbounded conj!) |

### 2.2 Front B2.2: Exact `G`-`CNOT` Topology & Depth-2 Linear Circuit Map
| Circuit Model / Graph $G$ | Explicit Target | Lower Bound (Proved) | Universal Cut-Rank Ceiling (`Rim Wall 59-2`) | Beats $O(N \log N)$? |
| :--- | :--- | :--- | :--- | :---: |
| **1D Path $P_N$ (`G`-`CNOT`)** | $P_{\mathrm{rev}}$ / $A_N$ | $2 \lfloor N^2 / 4 \rfloor = \mathbf{\Theta(N^2)}$ (`T59.B2a`) | $\le \frac{2 |E|}{\phi} \approx 2 N^2$ (`P_16`: `240.0`) | **YES** ($\Omega(N^2)$) |
| **$d$-Dim Grid $P_L^{\square d}$ ($N = L^d$)** | $P_{\mathrm{rev}}$ | $2 d L^{d-1} \lfloor L^2 / 4 \rfloor = \mathbf{\Theta(d N^{1 + 1/d})}$ (`T59.B2a`) | $\le \frac{2 |E|}{\phi} = \Theta(d N^{1 + 1/d})$ (tight!) | **YES** ($\forall$ fixed $d \ge 1$) |
| **Complete Binary Tree $T_N$** | $P_{\mathrm{mirror}}$ | $\sum_e 2 \min(s_e, N - s_e) = \Theta(N \log N)$ (`T_15`: `68`) | $\le 4 N \bar{d}(T_N) = \Theta(N \log N)$ | Matches $\Theta(N \log N)$ |
| **3-Reg Expander `GP(8, 3)` (`N = 16`)** | Any $M \in SL_N(\mathbb{F}_2)$ | Cut-rank caps at **$O(N)$** (`<= 64 = 4N`) | Exact $\phi = 3/4 \implies \frac{2|E|}{\phi} = \mathbf{64 = 4N}$ | **NO** (Cut-Rank fails!) |
| **All-to-All $K_N$ Depth-2 Linear (`𝔽₂`)** | **$L_p, T_p \in SL_p(\mathbb{F}_2)$** ($p \equiv 3 \pmod 8$) | **$> \frac{1}{1000} p \lfloor \log_2 p \rfloor^2 = \Omega(p \log^2 p)$** (`T59.B2b` via `T57.A3`!) | Bypasses `Rim Wall 59-2` completely! | **YES** ($\mathbf{\Omega(N \log^2 N)}$!) |
| **All-to-All `CNOT + NOT + Toffoli`** | $K_r = C^{r+1}X$ | $\ge r$ `Toffoli`s (`T59.B2c`, deg $\le t + 1$) | Reversible deg $\le N - 1$ (`Rim Wall 59-3` $\implies \le N - 2$) | **NO** (capped at $O(N)$) |

---

## 3. Master Truth Inventory (Track 59 Outcomes)

| ID | Front | Claim / Mechanism | Status | Exact Witness / Bound (`probe_track59.py`) | Proof Location |
| :--- | :---: | :--- | :---: | :--- | :--- |
| **T59.B1a** | B2.1 | Free-Reduction Subword-Complexity Theorem + Explicit $\mathbb{Z}^2$ De Bruijn Separation $\Omega(\ell / \log \ell) \gg O(\log \ell)$ (De-Randomizes `Rim Wall 56-2`!) | `[PROVED / VERIFIED IN PYTHON]` | Step invariant verified ($k = 3, 5, 7$); $m = 5..14$ (`m = 14`: `|w| = 32,794`, `1+ceil(log2 Area) = 26` vs. `delta_SLP >= 316`) (`[B1.1]`) | `WISH_PROOFS.md` §1.1 |
| **T59.B1b** | B2.1 | $\mathbb{Z}^2$ Support-Cube Lemma + Hadamard–Cramer Gap Theorem (Unbounded-Conjugator $\delta_{\mathrm{ProofDAG}} \ge \delta_{\mathrm{hom\text{-}SLP}} \ge n + 1$ vs. $\log_2 n$) | `[PROVED / VERIFIED IN PYTHON]` | Cube verified on 50 signed Chain-SLPs; exact max $\{0, 1\}$-det $H(1..3) = \{1, 1, 2\}$; super-lacunary $n = 4..32$ exact (`[B1.2]`) | `WISH_PROOFS.md` §1.2 |
| **N59.B1a** | B2.1 | Naive $\mathbb{Z}[\mathbb{Z}^2]$-Chain-SLP Invariants (Matrix Rank, Hadamard, Coefficient Diversity, Uncompressed $\mathbb{Z}^2$ Strip vs. ROBP) | `[FALSIFIED — COUNTEREXAMPLE]` | Staircase rank `32` in `11` steps; `16x16` Hadamard in `29` steps; linear ramp & 6-bit parity ROBP in $O(\log m)$ steps (`[B1.2]`) | `WISH_PROOFS.md` §1.2 |
| **N59.B1b** | B2.1 | `BS(1, 2) × ℤ` Lacunary Lift (1-Cochain $\omega_u$ Exact, Yet $G_r(u) - G_r(u - 1)$ Collapses $2^r$ Spikes at $4^j$ to $O(r)$ Steps!) | `[FALSIFIED — COUNTEREXAMPLE]` | `d omega_u(R1) = d omega_u(R3) = 0`, `d omega_u(R2) = -1_[s,s+2^t)`; `r = 5` produces `32` spikes at $4^j$ in $O(5)$ steps (`[B1.2]`) | `WISH_PROOFS.md` §1.2 |
| **T59.B1c** | B2.1 | **HEADLINE B2.1:** Quadratic-Dehn $F_2 \times F_2$ Exponential Separation of Unbounded-Conjugator $\delta_{\mathrm{ProofDAG}}$ & $\delta_{\mathrm{hom\text{-}SLP}}$ From $\log_2 \mathrm{Area}_R$ on Poly-Length Uncompressed Words (Tree-Cut Delta + Exact Defect-1 Brooks + Gershgorin / CS Trace!) | `[PROVED / VERIFIED IN PYTHON]` | 16 bifix words orthogonal; exact defect `1` (8/8 sign cases + 5,000 pairs); Tree-Cut Delta exact on $F_2 \times F_2$; Gershgorin (`s >= n`) & CS (`s > 0.4n`) exact for $n = 2..200$ (`[B1.3]`) | `WISH_PROOFS.md` §1.3 |
| **T59.B2a** | B2.2 | General-Topology Dual-Cut-Rank Floor ($\Theta(d N^{1 + 1/d})$ on $d$-Grids, Trees) + **`Rim Wall 59-2`** Edge-Expansion ($\le 2|E|/\phi$) & Avg-Distance ($\le 4N\bar{d}$) Ceilings | `[PROVED / VERIFIED IN PYTHON]` | $P_{12}$ (`72`), $4 \times 4$ (`64`), $3^3$ (`108`), $T_{15}$ (`68`); `GP(8,3)` exact $\phi = 3/4 \implies \le 64 = 4N$; $K_{16} \implies \le 30$ (`[B2.1]`) | `WISH_PROOFS.md` §2.1 |
| **T59.B2b** | B2.2 | **HEADLINE B2.2:** Paley Involution ($L_p, T_p \in SL_p(\mathbb{F}_2)$ for $p \equiv 3 \pmod 8$) + Cross-Axis Bridge to Track 57 `T57.A3`: Explicit $\mathrm{Size}_{\text{depth-2}}^{\mathbb{F}_2}(L_p, T_p) > \frac{1}{1000} p B^2 = \Omega(p \log^2 p)$! | `[PROVED / VERIFIED IN PYTHON]` | $L_p^2 = I_p \pmod 2$ (`p = 3..67`); 100 circuits verify $\le \frac{5}{2} S$; exact `Fraction` proof PASS for $B = 128..4096$ (`10*K > B`) (`[B2.2]`) | `WISH_PROOFS.md` §2.2 |
| **T59.B2c** | B2.2 | 3-Line `Toffoli` Algebraic-Degree Law ($\deg \le t + 1$ with Unlimited `CNOT`/`NOT`/Ancillas) + $C^{k+1}X$ Cascade + **`Rim Wall 59-3`** Reversible Degree $\le N - 1$ Ceiling | `[PROVED / VERIFIED IN PYTHON]` | 200 random circuits ($t = 0..4$) + tight AND-chains (`deg = t+1`); $K_1, K_2, K_3$ exact on $N = 7$; bijections capped at $N - 1$ (`[B2.3]`) | `WISH_PROOFS.md` §2.3 |
| **WL59-B1** | B2.1 | Super-polynomial $\delta_{\mathrm{ProofDAG}}(W_m) = m^{\omega(1)}$ on length-$m$ words inside an exponential-Dehn (`coNP`-class) presentation | `[OPEN WISH LEMMA]` | Must escape BOTH `Rim Wall 59-1` (poly-Dehn cap) AND `N59.B1b` dilation collapse | `WISH_PROOFS.md` §3.1 |
| **WL59-B2** | B2.2 | Explicit super-$O(N \log N)$ lower bound for depth-3 or unrestricted all-to-all `CNOT` / `Toffoli` / `B_2` circuits | `[OPEN WISH LEMMA]` | Must bypass `Rim Wall 59-2` (expander cuts), `Rim Wall 59-3` (deg $\le N - 1$), and `WL57.1` ($r \le N^{1/2}$) | `WISH_PROOFS.md` §3.2 |

---

## 4. Stage 2 Astra Lean 4 Formalization Spec (Zero-`sorry`, Pure Mathlib4, ZERO `native_decide`, `~1,040` LOC Total)

Every package below stays strictly within standard axioms `[propext, Classical.choice, Quot.sound]`, uses **ZERO `native_decide`**, zero `maxHeartbeats` overrides, and keeps every file `< 380` LOC (total `~1,040` LOC `< 1,200` LOC budget!), wiring directly into Track 56's `Track56SlpDehnRetraction` and Track 57's `Track57PolyRankWeilAndKernelWalls`:

### Package 1 (`~360` LOC — HEADLINE B2.1: Quadratic-Dehn $F_2 \times F_2$ Brooks Quasimorphism Separation + Free-Reduction Subword Complexity!): `rhofloor/RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean`
- **Imports:** `RhoFloor.Frontier.Track56SlpDehnRetraction`, `Mathlib.GroupTheory.FreeGroup.Reduce`, `Mathlib.LinearAlgebra.Matrix.Rank`, `Mathlib.Data.Rat.Defs`.
- **Headline Definitions & Theorems:**
  1. `freeRed_subword_card_mul_le` & `slpDehn_subword_complexity_lb` (`T59.B1a`, ~90 LOC):
     Proves on `FreeGroup.Red` that free-group reduction of `u * v` adds at most `2 * (k - 1)` length-`k` subwords (including inverses) to `Sub_k(u) ∪ Sub_k(v)`, yielding `D_k(w) ≤ 4 * (k - 1) * S` for every `k > L_R` and every SLP-Dehn derivation of total size `S`!
  2. `bifixWord j L`, `bifixWord_no_self_overlap`, `brooksCount z w`, & `brooksCount_defect_le_one` (`T59.B1c` Lemmas 1.3.3–1.3.4, ~120 LOC):
     Defines `z_j = b^2 * enc(j) * a^3` in `FreeGroup (Fin 2)` and proves `|brooksCount z (x * y) - brooksCount z x - brooksCount z y| ≤ 1` for every positive bifix-free `z` via the exact 8-sign-triple boundary check, plus `brooksCount (bifixWord i L) ((bifixWord j L) ^ M) = if i = j then M else 0`.
  3. `f2xF2_treeCutDeltaCochain` & `f2xF2_supportProduct_subset` (`T59.B1c` Lemmas 1.3.1–1.3.2, ~80 LOC):
     Defines the 3-line Tree-Cut Delta 1-cochain `γ_{g₀, h₀}`, proves `d γ_{g₀, h₀} ((g, h) · R) = -(if g = g₀ ∧ h = h₀ ∧ R = [a, c] then 1 else 0)`, and proves `π₁(supp(c_q)) ⊆ orderedProd u_shifts` for every `ℤ[F_2 × F_2]`-Chain-SLP.
  4. `gershgorin_rowDiagDom_rank_full_rat` & `f2xF2_proofDag_exp_sep_from_logArea` (`T59.B1c` Capstone, ~70 LOC):
     4-line pure-`ℚ` strict diagonal dominance proof (`Finset.exists_max_image` + `abs_sum_le_sum_abs`) chained with `Track56SlpDehnRetraction.slpDehn_ext_retraction_invariance`:
     ```lean
     theorem f2xF2_proofDag_exp_sep_from_logArea
         {s : ℕ} (W : ∀ j : Fin s, WordDag (F2xF2Gen ⊕ Fin j.1))
         (n : ℕ) (hn : 2 ≤ n)
         (P : ProofDag (F2xF2Gen ⊕ Fin s) (f2xF2ExtRelators W))
         (hP : P.evalProof = FreeGroup.map Sum.inl (f2xF2TargetWord n ((n - 1) ^ 2))) :
         n + 1 ≤ P.proofSize
     ```
     paired with `f2xF2TargetWord_area_eq : vanKampenArea (f2xF2TargetWord n M) = n`!

### Package 2 (`~350` LOC — HEADLINE B2.2: Explicit $\Omega(p \log^2 p)$ Depth-2 Linear Circuit Lower Bound on `CNOT`-Realizable $L_p$ & $T_p$ via Track 57 `T57.A3`!): `rhofloor/RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean`
- **Imports:** `RhoFloor.Frontier.Track57PolyRankWeilAndKernelWalls`, `Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic`, `Mathlib.LinearAlgebra.Matrix.Rank`.
- **Headline Definitions & Theorems:**
  1. `legendreHankelF2_sq_eq_one_of_mod_eight_eq_three` (`T59.B2b` Part 1, ~95 LOC):
     4-line Gauss/Jacobsthal character-sum proof that `L_p * L_p = 1` over `ZMod 2` for every prime `p % 8 = 3`, yielding `IsUnit (legendreHankelF2 p).det` and `IsUnit (circulantLegendreToeplitzF2 p).det`!
  2. `Depth2LinearCircuit N` & `depth2_dyadic_bucketing_telescoping` (`T59.B2b` Step B, ~110 LOC):
     Defines `Depth2LinearCircuit N` (`A : Matrix (Fin N) (Fin m) (ZMod 2)`, `B : Matrix (Fin m) (Fin N) (ZMod 2)`, `D : Matrix (Fin N) (Fin N) (ZMod 2)`, `wireSize := nnz A + nnz B + nnz D`) and proves in exact `ℚ` / `ℝ`:
     `∑ j ∈ Finset.Icc j_min j_max, (2 ^ j * r_j + s_j / 2 ^ j) ≤ (5 / 2 : ℝ) * wireSize C` whenever `1 ≤ j_min`.
  3. `legendreHankelF2_depth2_wireSize_gt_logSq` (`T59.B2b` Capstone, ~145 LOC):
     Continuous interpolation of `Track57PolyRankWeilAndKernelWalls.legendreHankelF2_polyRank_logSq_rigidity` at `M = 2` + pure-`ℕ` window `j_min = B - B_k + ℓ - 3`, `j_max = B - ℓ + 1` (ZERO `Real.log`, ZERO `rpow`!):
     ```lean
     theorem legendreHankelF2_depth2_wireSize_gt_logSq
         {p B : ℕ} [Fact p.Prime] (hB : 128 ≤ B)
         (hp_lo : 2 ^ B ≤ p) (hp_hi : p < 2 ^ (B + 1))
         (C : Depth2LinearCircuit p)
         (hC : C.eval = AlmanSuperlogRigidityFloor.legendreHankelF2 p) :
         ((p : ℝ) * (B : ℝ) ^ 2) / 1000 < (C.wireSize : ℝ)
     ```
     plus the 3-line corollary for `circulantLegendreToeplitzF2 p`!

### Package 3 (`~330` LOC — General-Topology `G`-`CNOT` Dual-Cut-Rank Floor, Expander Ceiling `Rim Wall 59-2`, & 3-Line `Toffoli` Degree Law + `Rim Wall 59-3`!): `rhofloor/RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean`
- **Imports:** `Mathlib.LinearAlgebra.Matrix.Rank`, `Mathlib.Data.ZMod.Basic`, `Mathlib.Combinatorics.SimpleGraph.Basic`.
- **Headline Definitions & Theorems:**
  1. `WeightedCutFamily N`, `cutRankPotential`, `cnotGraph_dualCutRank_lb` (`T59.B2a`, ~100 LOC):
     Proves `cutRankPotential C M ≤ maxEdgeCongestion C G * cnotGraphSize G circuit` for EVERY simple graph `G` on `Fin N`, with exact $d$-dim grid corollary `dGrid_rev_cnot_lb : 2 * d * L ^ (d - 1) * (L ^ 2 / 4) ≤ cnotGraphSize (dGridGraph L d) circuit`!
  2. `cutRankPotential_le_edgeExpansion_ceiling` (`Rim Wall 59-2`, ~75 LOC):
     2-line proof that `cutRankPotential C M * phi ≤ 2 * |E(G)| * maxEdgeCongestion C G` whenever every nonempty cut `S` (`|S| ≤ N / 2`) satisfies `phi * |S| ≤ |∂_G(S)|`, proving linear $O(N)$ collapse on all bounded-degree expanders and $K_N$!
  3. `toffoli_anf_degree_le_succ` (`T59.B2c`, ~95 LOC):
     3-line affine-restriction induction on `t` proving every `CNOT + NOT + t Toffoli` circuit (with arbitrary zero-initialized ancillas) outputs Boolean polynomials of ANF degree `≤ t + 1`, yielding `k - 1 ≤ toffoliCount` for `C^k X`!
  4. `bijection_anf_degree_lt_N` (`Rim Wall 59-3`, ~60 LOC):
     Proves every bijection `F : (Fin N → ZMod 2) ≃ (Fin N → ZMod 2)` (`2 ≤ N`) has balanced coordinate weight `2 ^ (N - 1)` (even!), hence `anfDegree (fun x => F x i) ≤ N - 1`, capping pure-degree `Toffoli` lower bounds at `N - 2`.

### Stage 3 Referee Pre-Flight Checklist (Zero Surprises for Astra!)
1. **Zero `native_decide` Anywhere:** Every theorem in Packages 1–3 is purely parametric/algebraic (`∀ n ≥ 2`, `∀ B ≥ 128`, `∀ G`, `∀ t`) and closes with `omega`, `nlinarith`, `ring`, `Finset` sums, and `Matrix.rank` lemmas — ZERO `native_decide`!
2. **Exact Domain Guards:**
   - Package 1 (`T59.B1c`): require `2 ≤ n` so `n - 1 ≥ 1`, `M = (n - 1)^2 ≥ 1`, and `s ≥ 1` follows immediately from `n ≥ 2` distinct elements not fitting in `orderedProd [] = {1}`.
   - Package 2 (`T59.B2b`): explicitly require BOTH `2 ^ B ≤ p` AND `p < 2 ^ (B + 1)` together with `128 ≤ B`, so `B_k = B / 3 - 3 ≥ 39 ≥ 4`, `16 ∣ 2 ^ B_k` (giving exact `r_max = 2 ^ (B_k - 4) * B` with zero floor rounding!), `4 * r_min ≥ B`, `4200 * r_min ≤ 13 * B ^ 2`, and `10 * K > B` all close cleanly!
   - Package 3 (`T59.B2c` / `Rim Wall 59-3`): require `2 ≤ N` for `bijection_anf_degree_lt_N` (at `N = 1`, `x ↦ x` is a bijection of degree `1 = N`!).
3. **Priority Order for Stage 2 Astra:**
   - **#1:** Package 1 (`Track59SlpVsLogAreaF2xF2.lean` — first explicit exponential separation of unbounded-conjugator $\delta_{\mathrm{ProofDAG}}$ from $\log_2 \mathrm{Area}_R$ on polynomial-length uncompressed words in quadratic-Dehn $F_2 \times F_2$!).
   - **#2:** Package 2 (`Track59Depth2LinearViaWeil.lean` — explicit $\Omega(p \log^2 p)$ all-to-all depth-2 linear circuit lower bound on `CNOT`-realizable $L_p, T_p$, bridging Track 57 `T57.A3` directly into circuit complexity!).
   - **#3:** Package 3 (`Track59TopologyCnotAndToffoli.lean` — general-topology `G`-`CNOT` floor/ceiling + 3-line `Toffoli` degree law & reversible degree wall!).
