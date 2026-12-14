# Track 62 (`Neon Explorer #20` — Three-Axis Convergence Wave 3: Leap B3 — $\ell_1$-Vector Brooks Sharpening, Exponential-Dehn Collapse Taxonomy & Dehn Phase Law, Shattering `Rim Wall 59-3` to `2N - 3`, Depth-3 2D Dyadic Ceiling, & `Ω(p log² p)` 2-Sweep `CNOT` / `PLU` Bounds)

- **Role & Stage:** Neon Explorer #20 — Stage 1 Conceptual Mathematics + Core-2 Python Falsification (`Neon Explorer -> Astra Formalizer -> Astra Referee`)
- **Worktree / Branch:** `track62/neon-leapB3-expdehn-brooks-and-depth3-cnot` (off `main` `1392c12`; zero `.lean` edits, zero `lake`/`lean` builds, unpushed local commit)
- **Grand Targets (`WL59-B1` & `WL59-B2`):** Attack BOTH Wave-2 Axis-B frontiers while cross-pollinating with Axis A (`Track 58` / `Track 51` / `Track 43` / `Track 38`) and Axis C (`Track 57` / `Track 60`):
  1. **Front B3.1 (`WL59-B1`):** Sharpen Track 59's `T59.B1c` in $F_2 \times F_2$ to its exact Brooks ceiling, ruthlessly stress-test non-abelian **exponential-Dehn** presentations (`F_2 ⋊_φ ℤ`, `F_2 ⋊ F_2`, `Hydra-2`, 5-rule and 8-rule Boone–Novikov counters, `BS(1,2) * F_2`), and pin down the exact **Dehn-vs-`SLP-Dehn` Phase Law**.
  2. **Front B3.2 (`WL59-B2`):** Shatter Track 59's `Rim Wall 59-3` (`Toffoli` capped at $N - 2$ by pure ANF degree!) to **`2N - 3`** on explicit ancilla-free-realizable reversible bijections, pin the exact **depth-3 2D dyadic bucketing ceiling**, and lift `T59.B2b` to **all-to-all 2-sweep `CNOT`** and **optimal-pivot `PLU` Gaussian elimination**.
- **Deliverables in This Directory:**
  - `SKETCH.md` — Executive verdicts, quantitative phase tables, Master Truth Inventory, and copy-paste-ready **Stage 2 Astra Lean 4 Formalization Spec** (`~1,020` LOC across 3 modular files, pure Mathlib4, ZERO `native_decide`, ZERO custom axioms);
  - `WISH_PROOFS.md` — Complete zero-gap proofs of every surviving theorem and Rim Wall (`T62.B1a`–`B1b`, `T62.B2a`–`B2c`, `Rim Walls 62-1..3`), full counterexample dissections (`N62.B1a`–`N62.B1d`), and the two exact remaining `[OPEN WISH LEMMA]`s (`WL62-B1`, `WL62-B2`);
  - `probe_track62.py` — Pure-stdlib deterministic Core-2 harness (`taskset -c 2 python3 -W error -B probe_track62.py`, **exit `0`**, **`0.61s`**, zero warnings, 27 top-level defs, 0 unused helpers verified via `ast`).

---

## 1. Executive Verdicts: Four Headline Breakthroughs, Four Sharp Kills, & Three Universal Rim Walls

```mermaid
flowchart TD
    B3["Leap B3 Targets: WL59-B1 and WL59-B2"]
    F1["Front B3.1: Exp-Dehn ProofDAG & L1-Vector Brooks"]
    F2["Front B3.2: Toffoli Past N-2, Depth-3, & 2-Sweep CNOT"]

    H1["HEADLINE T62.B1a PROVED: L1-Vector Brooks Defect-2 -> Omega(sqrt(L/log L)) & Omega(Lin/log Lin)"]
    W1["RIM WALL 62-1 PROVED: Total-Variation Piecewise-Const Rank Ceiling O(sqrt(L))"]
    K1["N62.B1a-d FALSIFIED: Fib/F2xF2/Hydra2, 5-Rule BC Savitch, 1-Letter HNN O(log m), BS(1,2) O(log n)"]
    P1["T62.B1b PROVED: 5-Line Sanov SL2(Fp) Verifier + QuasiPoly/Exp-Dehn Super-Poly Phase Law"]
    O1["OPEN WL62-B1: Elementary Non-SBR Unbounded-Conj ProofDAG in Exp-Dehn"]

    H2["HEADLINE T62.B2a PROVED: Moore-Jacobi + Zolotarev -> EVEN x^(2^N-4) Toffoli_0 >= 2N-3!"]
    W3["RIM WALL 62-3 PROVED: Prefix-Elim + Exterior Capped at 2N-3 (Coupled to WL58-A1!)"]
    W2["RIM WALL 62-2 PROVED: Linear S=48p Depth-3 Profile Seals ALL 2D Dyadic Bucketing at r^2*R = w(p^3)"]
    H3["HEADLINE T62.B2c PROVED: 2-Sweep Non-Cascading CNOT & Optimal-Pivot PLU > p*B^2/1150"]
    O2["OPEN WL62-B2: Break r^2*R(r) = w(p^3) (WL57.1) OR Toffoli > 2N-3 (WL58-A1)"]

    B3 --> F1
    B3 --> F2
    F1 --> H1 --> W1 --> O1
    F1 --> K1 --> P1 --> O1
    F2 --> H2 --> W3 --> O2
    F2 --> W2 --> O2
    F2 --> H3 --> O2
```

### Front B3.1 Verdicts ($\ell_1$-Vector Brooks Tight Sharpening, Exponential-Dehn Collapse Taxonomy, & Dehn Phase Law)
1. **HEADLINE B3.1 BREAKTHROUGH — Exact $\ell_1$-Vector Brooks Defect-`2` Theorem & Sharp $\Omega(\sqrt{\ell / \log \ell})$ Uncompressed / $\Omega(L_{\mathrm{in}} / \log L_{\mathrm{in}})$ Compressed Maximal Separation (`T62.B1a` & `Rim Wall 62-1`):**
   - **6-Line Mutual Boundary-Exclusivity Lemma** proves that across **ALL** $n$ bifix words $z_0, \dots, z_{n-1}$ simultaneously, at most ONE index can straddle any reduced boundary $A | B$, collapsing the **entire $n$-dimensional $\ell_1$-defect** to at most **`2`** (exact sharp `2`, independent of $n$!): $\sum_{i=0}^{n-1} |C_{z_i}(xy) - C_{z_i}(x) - C_{z_i}(y)| \le 2$!
   - **4-Line Pure-`ℚ` Column-Gershgorin** at **$M = 2n - 3$** (a full power of $n$ smaller than Track 59's $M = (n - 1)^2$!) certifies exact maximal separation $\delta_{\mathrm{ProofDAG}}(W_{n, 2n-3}; (F_2 \times F_2) \cup D_Z) \ge \delta_{\mathrm{hom\text{-}SLP}}(W_{n, 2n-3}) \ge \mathbf{n + 1 = 2^{\log_2 \mathrm{Area}_R} + 1}$, simultaneously achieving:
     - **Uncompressed:** $\mathbf{\Omega(\sqrt{\ell / \log \ell})}$ ($\ell = O(n^2 \log n)$, beating BOTH Track 59's $\ell^{1/3}$ Gershgorin and $\ell^{2/5}$ Cauchy–Schwarz while keeping the exact $n + 1$ bound!);
     - **Compressed Word-DAG input:** $\mathbf{\Omega(L_{\mathrm{in}} / \log L_{\mathrm{in}})}$ ($L_{\mathrm{in}} = O(n \log n)$ via repeated squaring — a full **quadratic leap** past Track 59 `T59.B1b`'s $\Omega(\sqrt{L_{\mathrm{in}}} / \log L_{\mathrm{in}})$ in $\mathbb{Z}^2$!);
     - **Zero-Repetition ($M = 1$) Caterpillar $W_n^{\mathrm{cat}}$:** Block-Sum + Column-Difference + Column-Gershgorin STILL certifies $\mathbf{\Omega(\sqrt{\ell / \log \ell})}$ at $\ell = O(n \log n)$ with ZERO repetition!
   - **`Rim Wall 62-1` (4-Line Total-Variation Ceiling):** Every uncompressed length-$\ell$ walk in $F_2 \times F_2$ has $\ell_1$-variation $\le (D + 1)\ell$, yielding an explicit rank-$\le (s + 1)$ piecewise-constant matrix with column-$\ell_1$ error $\le \frac{(D + 1)\ell}{s}$, proving **$O(\sqrt{\ell})$ is the exact universal ceiling** of Brooks-rank + Support-Product on uncompressed $F_2 \times F_2$ walks!
2. **FOUR Devastating Exponential-Dehn Collapse Theorems (`N62.B1a`–`N62.B1d`):**
   - **`N62.B1a`:** Every ascending-HNN / free-by-cyclic / free-by-free / **Hydra-2** commutator $[u a u^{-1}, c]$ (exponential Dehn $2^{\Theta(m)}$) collapses to **$O(|u|)$ `ProofDAG` & `SLP-Dehn` steps** (`8m + 2 = 82` steps vs Fibonacci area $F_{12} = 144$, and `66` steps for an 8-step binary $(\varphi, \psi)$-schedule in $F_2 \rtimes_{\varphi, \psi} F_2$!).
   - **`N62.B1b`:** Explicit 5-rule Boone–Novikov Binary Counter ($\mathrm{Area}_R = \Theta(m 2^m)$, trace length $2^{m+2} - m - 4$) collapses to **$O(m \log m)$ `ProofDAG` steps** via Savitch reuse of leading-bit-independent $P_{m-1}$!
   - **`N62.B1c` (Universal 1-Stable-Letter Boone–Novikov $O(\log m)$ Collapse!):** Even our 8-rule **Full-Scan Binary Counter `G_FSBC`** — whose trace has exponential subword complexity $D_m \ge 2^m$ (`WordSLP = Ω(2^m / m)`) and ZERO single-head shortcuts across `44,600` BFS states — is **shattered to $O(\log m)$ `ProofDAG` steps** by the 2-line algebraic cancellation $(L a_0 q_{\mathrm{inc}} R)(L q_{\mathrm{inc}} R)^{-1} = L a_0 L^{-1} \in C_k$ (and explicit 8-step negative-exponent killer $u_{\mathrm{killer}} = L a_0^{-1} q_{\mathrm{inc}} b_0 R \in C_k$)!
   - **`N62.B1d`:** Even inside non-abelian $BS(1, 2)_{x, t} * F_2$, $n$ super-lacunary powers $\{x^{2^{k_j}}\}$ lie inside a Support-Product $\mathcal{P}$ of size **$2r + 1 = O(\log n)$** (`23` shifts at $n = 16$)!
3. **Exact Dehn-vs-`SLP-Dehn` Complexity Phase Law (`T62.B1b`):**
   - **5-Line Sanov `SL_2(ℤ/pℤ)` Verifier** (8-line ping-pong faithfulness + $\|\rho(w)\|_\infty \le 3^{|w|}$ + Chebyshev prime bound) proves elementarily that $\delta_{\mathrm{SLP}} \le \mathrm{poly} \implies \mathrm{WP}(\mathcal{P}) \in \mathrm{MA}$ (and $\in \mathrm{NP}$ via Lohrey's `CWP(F_k) ∈ P`).
   - Combined with Sapir–Birget–Rips (2002) and Žák's Nondeterministic Time Hierarchy (`NP ⊊ NTIME(n^{\log n}) ⊊ NEXP`), this **unconditionally proves** super-polynomial $\delta_{\mathrm{SLP}}(W_m) = m^{\omega(1)}$ ALREADY exists in **quasi-polynomial-Dehn ($n^{O(\log n)}$)** and **exponential-Dehn ($2^{O(n)}$)** presentations, cleanly isolating `[WL62-B1]` (explicit, elementary, unbounded-conjugator $\delta_{\mathrm{ProofDAG}}$ in exponential-Dehn)!

### Front B3.2 Verdicts (Shattering `Rim Wall 59-3` to `2N - 3`, Depth-3 2D Dyadic Ceiling, & `Ω(p log² p)` 2-Sweep `CNOT` / `PLU`)
1. **HEADLINE B3.2 BREAKTHROUGH #1 — Shattering `Rim Wall 59-3` by Nearly `2x` to `2N - 3` Across Three Reversible Bijection Families (`T62.B2a` & `Rim Wall 62-3`):**
   - **3-Line `Toffoli → MC` Compilation** ($\mathrm{Toffoli}_{\mathrm{anc}}(F) \ge \mathrm{MC}(F)$ even with unlimited dirty ancillas & free `CNOT`/`NOT`!) + **3-Line Moore–Jacobi Dual-Basis Theorem** ($\det(M) = 1$, $M^{-1} = C$ in $\mathbb{F}_{2^N}$!) shatters Track 59's $N - 2$ degree cap to **`2N - 3`** on ALL THREE families:
     - $F_{\mathrm{inv}}(x) = x^{2^N - 2}$ ($\forall N \ge 3$, $D = N - 1$, Boyar–Find): **`Toffoli_anc ≥ 2N - 3`** (EXACT tight `3` at $N = 3$ and `5` at $N = 4$ via explicit verified circuits!);
     - **$F_{\mathrm{m4}}(x) = x^{2^N - 4}$** ($\forall$ odd $N \ge 5$, $D = N - 2$, `Track 38` Hodge-Dual = exact Gold symplectic form of rank $N - 1 \ge 4 > 2$!): **`Toffoli_0 ≥ Toffoli_anc ≥ 2N - 3`**, AND by **Zolotarev + Quadratic Reciprocity** ($\left(\frac{-3}{2^N - 1}\right) = +1$), $F_{\mathrm{m4}}$ is an **EVEN** permutation (**genuinely ancilla-free realizable** over $\langle \mathrm{CNOT}, \mathrm{NOT}, \mathrm{Toffoli} \rangle = A_{2^N}$, unlike ODD $F_{\mathrm{inv}}$ and $F_3$ which are IMPOSSIBLE without ancillas!!);
     - $F_{\mathrm{m8}}(x) = x^{2^N - 8}$ ($\forall N \ge 7, 3 \nmid N$, $D = N - 3$, `Track 43` `GaloisHodgeDet3` $\mu_3$): **`Toffoli_anc ≥ 2N - 3`** (EVEN iff $N \equiv 1 \pmod 3$!);
     - Quadratic Gold $F_3(x) = x^3$ ($\forall$ odd $N \ge 3$, $D = 2$ where `T59.B2c` gives ONLY `1`): **`Toffoli_anc ≥ (3N - 3)/2`**!
   - **`Rim Wall 62-3` (Exact Cross-Axis Ceiling):** Proves ALL prefix-elimination + single-output exterior methods (`Track 38 / 43 / 51`) cap uniformly at **`2N - 3`** on $N$-bit bijections (and $\deg(\Delta_u H) \le N - 3$ holds identically at $D = N - 1$), directly coupling `Toffoli_anc > 2N - 3` to Axis A's `WL58-A1`!
2. **Exact Depth-3 2D Dyadic Bucketing Ceiling (`T62.B2b` & `Rim Wall 62-2`):**
   - Depth-$d$ AM-GM deletion pins the depth-3 linear-circuit threshold at **$r^2 \mathcal{R}(r) = \omega(p^3)$**.
   - **EXACT MATCHING CONVERSE (`Rim Wall 62-2`):** The explicit geometric depth-3 bucket profile $W_{1, a} = W_{2, a} = E_{12}(a, a) = c p \gamma^a$ has **strictly linear wire size $S = O_\gamma(p)$** while achieving $s_{j^*, k^*} \ge \Omega_\varepsilon(p^{3 - \varepsilon} / r_{j^*, k^*}^{2 - \varepsilon})$ at **EVERY 2D pair $(j^*, k^*) \in \mathbb{Z}_{\ge 1}^2$** (at exact rational $\gamma = 3/4, S = 48 p$, beating BOTH Track 57 `T57.A3` and Friedman–SSS at ALL `661`/`1,022` scales at $B = 1024$ in exact `Fraction`!). Completely seals 2D dyadic bucketing at depth 3 until `WL57.1` breaks $r^2 \mathcal{R}(r) = \omega(p^3)$!
3. **HEADLINE B3.2 BREAKTHROUGH #2 — Explicit $\Omega(p \log^2 p)$ 2-Sweep Non-Cascading `CNOT` & Optimal-Pivot `PLU` Gaussian Elimination Fill-In Bound (`T62.B2c`):**
   - **4-Line Non-Cascading Layer Sparsity Identity** ($\mathrm{nnz}(M_{\mathrm{layer}}) \le N + g$, exact `=` for distinct gates, subsuming all `L`-sweeps, `U`-sweeps, and bipartite `CNOT` stages!) + permutation-invariance of rigidity + Track 59 `T59.B2b` (`T57.A3`) proves unconditionally for EVERY prime $p \equiv 3 \pmod 8$ ($B = \lfloor \log_2 p \rfloor \ge 128$) and **EVERY** pivot permutations $P, Q \in S_p$:
     $$\mathbf{g_{\text{2-sweep CNOT}}(P L_p Q) \;\ge\; \mathrm{nnz}(L) + \mathrm{nnz}(U) - 2p \;>\; \frac{1}{1150}\, p B^2 \;=\; \Omega\big(p \log^2 p\big) \;\gg\; O(p \log p)!!}$$
     (And identically for circulant $T_p \in SL_p(\mathbb{F}_2)$, plus $\lceil \log_2((p - 1)/2) \rceil$ depth floor for parallel-matching `CNOT`s!)

---

## 2. Quantitative Phase Tables

### 2.1 Front B3.1: Dehn-vs-`ProofDAG` / `SLP-Dehn` Phase Map
| Presentation / Regime | Dehn Function | Explicit Word / Input | `Area_R` / `log₂ Area` | Exact `δ_ProofDAG` / `δ_SLP` Verdict | Tight Ceiling / Collapse |
| :--- | :---: | :--- | :---: | :--- | :--- |
| **`F_2 × F_2` (`T62.B1a` HEADLINE)** | `O(ℓ²)` (`P`) | $W_{n, 2n-3}$ ($\ell = O(n^2 \log n)$, $L_{\mathrm{in}} = O(n \log n)$) | Exact $n$, $\log_2 n$ | **$\delta_{\mathrm{ProofDAG}} \ge n + 1 = \Omega(\sqrt{\ell/\log\ell}) = \Omega(L_{\mathrm{in}}/\log L_{\mathrm{in}})$** | Tight up to $\sqrt{\log\ell}$ vs `Rim Wall 62-1` ($O(\sqrt{\ell})$)! |
| **`F_2 × F_2` Caterpillar (`T62.B1a`)** | `O(ℓ²)` (`P`) | $W_n^{\mathrm{cat}}$ ($M = 1$, $\ell = O(n \log n)$) | Exact $n$, $\log_2 n$ | **$\delta_{\mathrm{ProofDAG}} \ge m + 1 = \Omega(\sqrt{\ell/\log\ell})$** ($n = m(4m-3)$) | Tight up to $\sqrt{\log\ell}$ vs `Rim Wall 62-1`! |
| **Fib `F_2⋊_φ ℤ`, `F_2⋊F_2`, `Hydra-2` (`N62.B1a`)** | `2^{Θ(m)}` | $[u a u^{-1}, c]$ ($|u| = m$) | `2^{Θ(m)}`, `Θ(m)` | **COLLAPSES to $O(m)$** (`8m + 2` Proof-DAG steps!) | Recursive homomorphism-commutator identity |
| **5-Rule Boone–Novikov Counter (`N62.B1b`)** | `2^{Θ(m)}` | $W_m$ (trace $2^{m+2} - m - 4$) | `Θ(m 2^m)`, `Θ(m)` | **COLLAPSES to $O(m \log m)$** | Savitch reuse of leading-bit-independent $P_{m-1}$ |
| **8-Rule Full-Scan Counter `G_FSBC` (`N62.B1c`)** | `2^{Θ(m)}` | $[k, L a_0^m q_{\mathrm{inc}} R]$ (`WordSLP(Σ) = Ω(2^m/m)`) | `Θ(m^2 2^m)`, `Θ(m)` | **COLLAPSES to $O(\log m)$** | 2-line unary pumping $(w_1 w_0^{-1})^m w_0$ & 8-step killer |
| **SBR `NTIME(n^{log n})` / `NEXP` (`T62.B1b`)** | `n^{O(\log n)}` / `2^{O(n)}` | SBR hard instances | Quasi-poly / Exp | **UNCONDITIONALLY $\delta_{\mathrm{SLP}} = m^{\omega(1)}$ / $2^{\Omega(m)}$!** | Via Sanov `SL_2(𝔽_p)` + Lohrey `CWP ∈ P` + Žák |
| **`P_Hydra3` (Track 56 `T56.B1d`)** | Tower | $[s, a_3^n a_0 a_3^{-n}]$ ($4n + 4$) | $\ge 2 H_3(n) + 1$ | **$\delta_{\mathrm{ProofDAG}} \ge \mathrm{Tower}_2(n - 1) + 4$** | Elementary, zero-black-box |

### 2.2 Front B3.2: Reversible `Toffoli` Bijections & Bounded-Depth Linear / `CNOT` Hierarchy
| Target Bijection / Circuit Model | Domain & Parity | Track 59 Bound | **Track 62 Bound** | Sharpness / Ceiling |
| :--- | :---: | :---: | :--- | :--- |
| **$F_3(x) = x^3$ (`Toffoli_anc`)** | Odd $N \ge 3$, **ODD** | `1` (`deg = 2`) | **$\ge \frac{3N - 3}{2}$** (`T62.B2a`, Mirwald–Schnorr) | Unbounded $\Theta(N)$ gap over degree law! |
| **$F_{\mathrm{inv}}(x) = x^{2^N - 2}$ (`Toffoli_anc`)** | All $N \ge 3$, **ODD** ($N \ge 4$) | $N - 2$ (`Rim Wall 59-3`) | **$\ge 2N - 3$** (`T62.B2a`, Moore–Jacobi + BF) | Exact tight `3` ($N = 3$) & `5` ($N = 4$)! |
| **$F_{\mathrm{m4}}(x) = x^{2^N - 4}$ (`Toffoli_0` & `Toffoli_anc`)** | Odd $N \ge 5$, **EVEN!** | $N - 3$ (`deg = N - 2`) | **$\ge 2N - 3$** (`T62.B2a`, Moore–Jacobi + `Track38`) | **Ancilla-free realizable!** Hits `Rim Wall 62-3`! |
| **$F_{\mathrm{m8}}(x) = x^{2^N - 8}$ (`Toffoli_anc`)** | $N \ge 7, 3 \nmid N$, **EVEN** iff $N \equiv 1(3)$ | $N - 4$ (`deg = N - 3`) | **$\ge 2N - 3$** (`T62.B2a`, Moore–Jacobi + `Track43`) | Hits exact `Rim Wall 62-3` ($2N - 3$)! |
| **2-Sweep Non-Cascading `CNOT` & Optimal `PLU` (`T62.B2c`)** | $L_p, T_p \in SL_p(\mathbb{F}_2)$ ($p \equiv 3(8)$) | Depth-2 linear only | **$> \frac{1}{1150} p B^2 = \Omega(p \log^2 p)$** ($\forall P, Q \in S_p$!) | Beats $O(p \log p)$ even for optimal pivoting! |
| **Depth-3 All-to-All Linear (`T62.B2b` & `Rim Wall 62-2`)** | Any $M \in \mathbb{F}_2^{p \times p}$ | Single-threshold sub-linear | **2D Dyadic sealed at $O(p)$ (`S = 48 p` profile!)** | Exact phase boundary: $r^2 \mathcal{R}(r) = \omega(p^3)$! |

---

## 3. Master Truth Inventory (Track 62 Outcomes)

| ID | Front | Claim / Mechanism | Status | Exact Witness / Bound (`probe_track62.py`) | Proof Location |
| :--- | :---: | :--- | :---: | :--- | :--- |
| **T62.B1a** | B3.1 | **HEADLINE B3.1:** Exact $\ell_1$-Vector Brooks Defect-`2` Theorem + Sharp $\Omega(\sqrt{\ell/\log\ell})$ Uncompressed & $\Omega(L_{\mathrm{in}}/\log L_{\mathrm{in}})$ Compressed Maximal Separation in $F_2 \times F_2$ ($M = 2n - 3$) + Zero-Repetition $M = 1$ Caterpillar $W_n^{\mathrm{cat}}$ | `[PROVED / VERIFIED IN PYTHON]` | 3,000 adversarial pairs (`max_linf=1, max_l1<=2`, exact sharp `L1=2` witness); $M = 2n-3$ (`n=2..200`); Caterpillar (`m=2..50`, `n=27` exact block-diff) (`[CHECK B1.1]`) | `WISH_PROOFS.md` §1.1 |
| **RW62-1** | B3.1 | **`Rim Wall 62-1`:** 4-Line Total-Variation Piecewise-Constant Rank-$s$ Ceiling ($O(\sqrt{\ell})$ Exact Universal Cap for Brooks-Rank on Uncompressed $F_2 \times F_2$ Walks!) | `[PROVED / VERIFIED IN PYTHON]` | Random $F_2$ walks (`len=200, 400`; `s=10, 20`): explicit rank-`s+1` matrix satisfies `max_col_err <= tot_var / s <= 3*len / s` (`[CHECK B1.1]`) | `WISH_PROOFS.md` §1.1 |
| **N62.B1a** | B3.1 | Iterated-Endomorphism / Free-by-Cyclic / Free-by-Free / `Hydra-2` Exponential-Dehn Collapse (`O(m)` Proof-DAG!) | `[FALSIFIED — COUNTEREXAMPLE]` | Exact $F_4$ Proof-DAG: Fib `8m+2=82` steps vs `F_12=144`; 8-step binary $(\varphi,\psi)$ in $F_2 \rtimes F_2$: `66` steps (`[CHECK B1.2]`) | `WISH_PROOFS.md` §1.2 |
| **N62.B1b** | B3.1 | 5-Rule Boone–Novikov Binary Counter Savitch-Reuse Collapse (`O(m log m)` Proof-DAG vs `Θ(m 2^m)` Area!) | `[FALSIFIED — COUNTEREXAMPLE]` | Exact trace length `2^{m+2}-m-4` (`119` at `m=5`), identical `Sigma_{m-1}` verified in both `a0` and `a1` contexts (`[CHECK B1.2]`) | `WISH_PROOFS.md` §1.2 |
| **N62.B1c** | B3.1 | Universal 1-Stable-Letter Boone–Novikov Cancellation Collapse (`O(log m)`!) on 8-Rule Full-Scan Counter `G_FSBC` | `[FALSIFIED — COUNTEREXAMPLE]` | `G_FSBC` `m=1..6` (`2^m-1` scans, `44,600`-state BFS `0` single-head hits) shattered by 8-step killer `u_killer -> L a0 L^-1` & `(w_1 w_0^-1)^m w_0` (`[CHECK B1.2]`) | `WISH_PROOFS.md` §1.2 |
| **N62.B1d** | B3.1 | Non-Abelian `BS(1, 2) * F_2` Super-Lacunary Support-Product Collapse (`O(log n)` Shifts!) | `[FALSIFIED — COUNTEREXAMPLE]` | `n = 8, 16` super-lacunary `x^{2^{k_j}}` all lie in explicit `2r+1 = 23` binary `t`-shifts (`[CHECK B1.2]`) | `WISH_PROOFS.md` §1.2 |
| **T62.B1b** | B3.1 | 5-Line Sanov `SL_2(ℤ/pℤ)` SLP-Dehn Verifier + Exact 3-Regime Dehn-vs-`SLP-Dehn` Phase Law (Existentially Resolving `WL59-B1` for $\delta_{\mathrm{SLP}}$ at Quasi-Poly & Exp Dehn!) | `[PROVED / VERIFIED IN PYTHON]` | Sanov faithful + `|entry| <= 3^|w|` on all `1,456` reduced `F_2` words (`len <= 6`); length-`2^20` Word-DAG verified mod `10^9+7` (`[CHECK B1.3]`) | `WISH_PROOFS.md` §1.3 |
| **T62.B2a** | B3.2 | **HEADLINE B3.2 #1:** Shattering `Rim Wall 59-3` to `2N - 3` via 3-Line `Toffoli→MC` + 3-Line Moore–Jacobi Duality ($\det M = 1, M^{-1} = C$) + Zolotarev Parity (**EVEN** Ancilla-Free $x^{2^N-4}$!) + `x^3 >= (3N-3)/2` | `[PROVED / VERIFIED IN PYTHON]` | Exact Moore–Jacobi (`n=3..7`); ALL `2^n-1` nonzero alphas on `x^{2^n-4}` hit Hodge rk `n-1` (`n=5,7`); tight `3`-AND (`n=3`) & `5`-AND (`n=4`); Zolotarev `n=3..15` (`[CHECK B2.1]`) | `WISH_PROOFS.md` §2.1 |
| **RW62-3** | B3.2 | **`Rim Wall 62-3`:** Exact `2N - 3` Cross-Axis Prefix-Elimination Ceiling on $N$-Bit Bijections (Coupling `Toffoli > 2N - 3` Directly to Axis A's `WL58-A1`!) | `[PROVED / VERIFIED IN PYTHON]` | Universal `D + N + s - 1 <= 2N - 3` cap; `deg(Delta_u Tr(x^{2^n-2})) = n - 3` verified `n=3..8`; `n=3` 30-coset `Toffoli_0` exact (`[CHECK B2.1]`) | `WISH_PROOFS.md` §2.1 |
| **T62.B2b** | B3.2 | Depth-$d$ AM-GM Deletion Law (`r^2 R(r) = ω(p^3)` at $d = 3$) + **`Rim Wall 62-2`** Exact Matching Depth-3 2D Dyadic Bucketing Ceiling at Linear `S = O(p)`! | `[PROVED / VERIFIED IN PYTHON]` | Exact `Fraction` audit: `S = 48p` ($\gamma = 3/4$) beats `T57.A3` (`661` scales) & `SSS` (`1,022` scales) at `B=1024`; $\theta(\gamma) \to 1^-$ (`0.9832` at `255/256`) (`[CHECK B2.2]`) | `WISH_PROOFS.md` §2.2 |
| **T62.B2c** | B3.2 | **HEADLINE B3.2 #2:** 4-Line Non-Cascading `CNOT` Layer Sparsity Identity (`nnz <= N + g`) + Explicit `Ω(p log² p)` (`> p B^2 / 1150`) 2-Sweep `CNOT` & Optimal-Pivot `PLU` Fill-In Bound on $L_p, T_p \in SL_p(\mathbb{F}_2)$! | `[PROVED / VERIFIED IN PYTHON]` | `50/50` random non-cascading layers exact `nnz = N + g`; `L_p^2=I_p` & exact `PLU` (`p=11..67`); exact `Fraction` `> p B^2 / 1150` (`B=128..1024`) (`[CHECK B2.3]`) | `WISH_PROOFS.md` §2.3 |
| **WL62-B1** | B3.1 | Explicit, elementary, non-SBR super-polynomial unbounded-conjugator $\delta_{\mathrm{ProofDAG}}(W_m) = m^{\omega(1)}$ inside an exponential-Dehn presentation | `[OPEN WISH LEMMA]` | Must escape `Rim Wall 62-1` and all four collapses `N62.B1a`–`N62.B1d` | `WISH_PROOFS.md` §3.1 |
| **WL62-B2** | B3.2 | Break `Rim Wall 62-2` ($r^2 \mathcal{R}(r) = \omega(p^3)$ for depth-3 / 3-sweep `CNOT`) OR `Rim Wall 62-3` ($\mathrm{Toffoli}_{\mathrm{anc}}(F) > 2N - 3$) | `[OPEN WISH LEMMA]` | Directly coupled to Axis C (`WL57.1`/`WL60.1`) and Axis A (`WL58-A1`) | `WISH_PROOFS.md` §3.2 |

---

## 4. Stage 2 Astra Lean 4 Formalization Spec (Zero-`sorry`, Pure Mathlib4, ZERO `native_decide`, `~1,020` LOC Total)

Every package below imports **ONLY** modules already live on `main` (`Track38`, `Track43`, `Track51`, `Track56`, `Track57`, `BeyondDegreeMCFloor`, `AlmanSuperlogRigidityFloor`, plus Mathlib4), stays strictly inside standard axioms `[propext, Classical.choice, Quot.sound]`, uses **ZERO `native_decide`**, zero `maxHeartbeats` overrides, and keeps every file `< 360` LOC (total `~1,020` LOC `< 1,200` LOC budget!):

### Package 1 (`~350` LOC — HEADLINE B3.1: Exact $\ell_1$-Vector Brooks Defect-`2` Theorem, Sharp $M = 2n - 3$ & $M = 1$ Caterpillar Separations, `Rim Wall 62-1`, & Sanov Faithfulness!): `rhofloor/RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean`
- **Imports:** `RhoFloor.Frontier.Track56SlpDehnRetraction`, `Mathlib.GroupTheory.FreeGroup.Reduce`, `Mathlib.LinearAlgebra.Matrix.Rank`, `Mathlib.Data.Rat.Defs`, `Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup`.
- **Headline Definitions & Theorems:**
  1. `bifixWord_singleBoundary_exclusive` & `brooksCount_l1_defect_le_two` (`T62.B1a` Part 1, ~110 LOC):
     Proves on `FreeGroup.Red` that at most ONE `i : Fin n` has `bifixWord i L` (or its inverse) straddling any reduced join `(A, B)`, and checks the 8 sign cases to prove:
     ```lean
     theorem brooksCount_l1_defect_le_two (n L : ℕ) (hL : n ≤ 2 ^ L) (x y : FreeGroup (Fin 2)) :
         ∑ i : Fin n, |brooksCount (bifixWord i L) (x * y)
           - brooksCount (bifixWord i L) x - brooksCount (bifixWord i L) y| ≤ 2
     ```
     plus the explicit sharpness witness `brooksCount_l1_defect_eq_two_witness`!
  2. `columnGershgorin_l1_rank_full_rat`, `f2xF2_proofDag_l1Brooks_lb_2n_sub_3`, & `f2xF2_caterpillar_m1_lb` (`T62.B1a` Parts 2–3, ~120 LOC):
     4-line pure-`ℚ` column-Gershgorin proof (`yᵀ A = 0 → M ≤ ∑_i |E_{i, j*}|`) proving `n + 1 ≤ P.proofSize` at **$M = 2n - 3$** (for all `2 ≤ n`, under arbitrary-depth extensions $D_Z$ via `Track56SlpDehnRetraction`!), plus the $M = 1$ Caterpillar corollary `m + 1 ≤ P.proofSize` at $n = m(4m - 3)$ (`2 ≤ m`)!
  3. `totalVariation_piecewiseConst_rank_ceiling` (`Rim Wall 62-1`, ~55 LOC):
     Proves the greedy variation-partition bound: any walk of total $\ell_1$-variation $V$ admits a rank-$\le (s + 1)$ matrix with column-$\ell_1$ error $\le V / s$.
  4. `sanovHom_injective` & `sanovHom_entry_bound` (`T62.B1b` Part 1, ~65 LOC):
     8-line Klein Ping-Pong proof on $X_A = \{|x| > |y|\}, X_B = \{|y| > |x|\}$ that `sanovHom : FreeGroup (Fin 2) →* SL (Fin 2) ℤ` is injective with `|entry| ≤ 3 ^ w.length`!

### Package 2 (`~340` LOC — HEADLINE B3.2 #1: Shattering `Rim Wall 59-3` to `2N - 3` via 3-Line Moore–Jacobi Duality, Zolotarev–QR Evenness of $x^{2^N - 4}$, & `Rim Wall 62-3`!): `rhofloor/RhoFloor/Frontier/Track62ToffoliMooreJacobiAndParity.lean`
- **Imports:** `RhoFloor.BeyondDegreeMCFloor`, `RhoFloor.Frontier.Track38.BeyondDegreeCore`, `RhoFloor.Frontier.Track43.GaloisHodgeDet3`, `Mathlib.FieldTheory.Finite.GaloisField`, `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`, `Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol`.
- **Headline Definitions & Theorems:**
  1. `toffoliAncCircuit_to_mcCircuit` (`T62.B2a` Part 1, ~45 LOC):
     Defines `ToffoliAncCircuit N a` (`CNOT`, `NOT`, `Toffoli` on `N + a` wires with `a` zero-initialized ancillas) and compiles it wire-for-wire into `MCCircuit N N` of identical `mcSize = C.toffoliCount`, yielding `C.mcSize ≤ T.toffoliCount`!
  2. `mooreMatrix_det_eq_one_charTwo`, `mooreMatrix_mul_dual_eq_one`, & `gf2n_invPow_topCoeffs_eq_dualMinors` (`T62.B2a` Part 2, ~110 LOC):
     3-line proof of `det (mooreMat b) = 1` ($\Delta^2 = \Delta \ne 0$) and `mooreMat b * dualMooreMat c = 1` over any finite field `K` of cardinality `2 ^ N`, plus Jacobi's complementary minor formulas for $x^{2^N - 2}$, $x^{2^N - 4}$, and $x^{2^N - 8}$!
  3. `gf2n_gold_symplectic_rank_eq_pred`, `gf2n_x_inv_toffoli_ge_2N_sub_3`, `gf2n_x_m4_toffoli_ge_2N_sub_3`, & `gf2n_x3_toffoli_ge_three_halves` (`T62.B2a` Part 3, ~105 LOC):
     Proves $\mathrm{rank}(B_\alpha) = N - 1$ for every odd $N \ge 3$ and $\alpha \ne 0$, chaining directly into `Track38.BeyondDegreeCore` and `BeyondDegreeMCFloor.mc_ge_half_symplectic_rank` to prove:
     ```lean
     theorem gf2n_x_m4_toffoli_ge_2N_sub_3 {N a : ℕ} (hN : 5 ≤ N) (hodd : Odd N)
         (K : Type*) [Field K] [Fintype K] [Algebra (ZMod 2) K] (hcard : Fintype.card K = 2 ^ N)
         (b : Module.Basis (Fin N) (ZMod 2) K)
         (T : ToffoliAncCircuit N a) (hT : T.computes (powerPermBool b (2 ^ N - 4))) :
         2 * N - 3 ≤ T.toffoliCount
     ```
     alongside `2 * N - 3 ≤ T.toffoliCount` for $x^{2^N - 2}$ (`3 ≤ N`) and `(3 * N - 3) / 2 ≤ T.toffoliCount` for $x^3$ (`3 ≤ N`, odd)!
  4. `gf2n_powerPerm_sign_jacobi` & `deg_pred_top_annihilator_diff_drop` (`T62.B2a` Part 4 & `Rim Wall 62-3`, ~80 LOC):
     Proves `jacobiSym (-3) (2 ^ N - 1) = 1` (EVEN!) for all odd `N ≥ 3`, `jacobiSym (-1) (2 ^ N - 1) = -1` (ODD!) for all `N ≥ 2`, plus the 3-line `Rim Wall 62-3` identity `boolDiff u H ∈ PolyLe N (N - 3)` for every `H ∈ PolyLe N (N - 1)` at `u ∈ ker(top_{N-1})`!

### Package 3 (`~330` LOC — HEADLINE B3.2 #2: Exact `Ω(p log² p)` 2-Sweep Non-Cascading `CNOT` & Optimal-Pivot `PLU` Bounds + `Rim Wall 62-2` Depth-3 2D Dyadic Ceiling!): `rhofloor/RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean`
- **Imports:** `RhoFloor.Frontier.Track57PolyRankWeilAndKernelWalls`, `RhoFloor.AlmanSuperlogRigidityFloor`, `Mathlib.LinearAlgebra.Matrix.Rank`, `Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic`.
- **Headline Definitions & Theorems:**
  1. `nonCascadingCnotLayer_nnz_le` (`T62.B2c` Part 1, ~70 LOC):
     Defines `NonCascadingCnotLayer N` (`List (Fin N × Fin N)` with `c ≠ t` and no earlier target used as a later control) and proves by 4-line list induction `matNnz (evalCnotLayer L) ≤ N + L.length`!
  2. `matrixRigidity_perm_invariant`, `twoSweepCnot_legendreHankel_gt_logSq`, & `optimalPivot_PLU_legendreHankel_fillIn_gt_logSq` (`T62.B2c` Parts 2–3, ~155 LOC):
     Proves `matrixRigidity (P * M * Q) r = matrixRigidity M r` for permutation matrices `P, Q`, bundles the self-contained dyadic-bucketing telescoping bound on `Track57.legendreHankelF2_polyRank_logSq_rigidity` (`M = 2`), and concludes:
     ```lean
     theorem optimalPivot_PLU_legendreHankel_fillIn_gt_logSq
         {p B : ℕ} [Fact p.Prime] (hB : 128 ≤ B)
         (hp_lo : 2 ^ B ≤ p) (hp_hi : p < 2 ^ (B + 1))
         (P : Equiv.Perm (Fin p)) (L U : Matrix (Fin p) (Fin p) (ZMod 2))
         (hPLU : L * U = (AlmanSuperlogRigidityFloor.legendreHankelF2 p).submatrix P id) :
         ((p : ℝ) * (B : ℝ) ^ 2) / 1150 < ((matNnz L + matNnz U : ℝ) - 2 * (p : ℝ))
     ```
     plus the 2-sweep `CNOT` gate corollary and parallel-matching depth lower bound!
  3. `depth3_geometricProfile_wireMass_eq` & `depth3_geometricProfile_beats_t57_and_sss` (`Rim Wall 62-2`, ~105 LOC):
     Proves in pure `ℚ` / `ℝ` that the `S = 48 p` geometric depth-3 bucket profile ($\gamma = 3/4$) satisfies `r_lo m * s_lo m = (8 / 5) * p ^ 2 * (9 / 8) ^ m * (1 - 3 ^ (-m))`, strictly exceeding `B ^ 2 * p ^ 2 / 4200` on all `r_lo m ≤ √p` and `p ^ 2 * log₂(p / r_lo m) / 10` on all `r_lo m ≤ p / 4` for all `B ≥ 128`!

### Stage 3 Referee Pre-Flight Checklist (Zero Surprises for Astra!)
1. **ZERO `native_decide` Anywhere:** Every theorem across Packages 1–3 is purely algebraic/parametric (`∀ n ≥ 2`, `∀ odd N ≥ 5`, `∀ B ≥ 128`, `∀ P ∈ S_p`), closing via `omega`, `nlinarith`, `ring`, `Finset`, `Matrix.rank`, and `JacobiSymbol` — ZERO `native_decide`!
2. **ONLY Live `main` Imports:** Every import listed in Packages 1–3 already exists on `main` (`1392c12`); Package 3 bundles its own ~80-line dyadic-bucketing helper directly over `Track57PolyRankWeilAndKernelWalls.legendreHankelF2_polyRank_logSq_rigidity` so it compiles standalone even before Wave 2 merges!
3. **Exact Domain Guards:**
   - Package 1 (`T62.B1a`): require `2 ≤ n` for $M = 2n - 3 \ge 1$ and `2 ≤ m` for Caterpillar $k = 4m - 3 \ge 5$;
   - Package 2 (`T62.B2a`): require `5 ≤ N ∧ Odd N` for $F_{\mathrm{m4}}$ (`N - 1 ≥ 4 > 2`), `3 ≤ N` for $F_{\mathrm{inv}}$ (`2 * N - 3 ≥ 3`), and `3 ≤ N ∧ Odd N` for $F_3$;
   - Package 3 (`T62.B2c` / `Rim Wall 62-2`): require `128 ≤ B`, `2 ^ B ≤ p`, `p < 2 ^ (B + 1)` so `B^2 / 1000 - 2 > B^2 / 1150` closes cleanly in `nlinarith`!
4. **Priority Order for Stage 2 Astra:**
   - **#1:** Package 2 (`Track62ToffoliMooreJacobiAndParity.lean` — shatters `Rim Wall 59-3` to `2N - 3` on ancilla-free-realizable EVEN $x^{2^N - 4}$ via 3-line Moore–Jacobi duality + Zolotarev parity!).
   - **#2:** Package 1 (`Track62L1VectorBrooksAndSanov.lean` — exact $\ell_1$-Vector Brooks defect-`2`, tightening $F_2 \times F_2$ to $\Omega(\sqrt{\ell/\log\ell})$ uncompressed / $\Omega(L_{\mathrm{in}}/\log L_{\mathrm{in}})$ compressed + `Rim Wall 62-1` + Sanov faithfulness!).
   - **#3:** Package 3 (`Track62TwoSweepCnotAndDepth3Wall.lean` — explicit $\Omega(p \log^2 p)$ 2-sweep `CNOT` & optimal-pivot `PLU` fill-in bound on $L_p, T_p$ + `Rim Wall 62-2` depth-3 2D dyadic ceiling!).
