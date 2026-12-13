# Wave 37-Mac Full Telemetry, Exact Proofs, & `mac` Lean 4 Audit (`Sketch 52`)

**Mission:** Wave 37-Mac (`t3/resxor-entropy-lifting`) — Testing whether GGKS18-style Fourier-flat / blockwise-min-entropy distributions smash Wave 36B's Quadric-Fiber Splitting Obstruction for General-DAG `Res(⊕)` / `Res_2(⊕)` SIZE on `F ∘ IP_b`, extracting the maximal unconditional proof-complexity fallout of freshly closed Dream Paper Bounty `#4B` (`Goldreich4` $\Omega(m)$ `ZMod 2` syzygy degree), and formally certifying all unconditional theorems on `mac` (Lean 4.36.0, `arm64-apple-darwin24.6.0`).

**Artifacts in this lane (ONLY the 4 allowed deliverables):**
- Lean 4 module: [`RhoFloor/ResXorEntropyLiftingFloor.lean`](../RhoFloor/ResXorEntropyLiftingFloor.lean) (`3,453` lines, `197,984` bytes, `0 sorry`, `0 native_decide`, `0` errors, `0` warnings, `549` decls checked with `bad=0, banned_token_hits=0`).
- Executive synthesis: [`sketches/52-resxor-entropy-lifting-and-goldreich4-proofs.md`](52-resxor-entropy-lifting-and-goldreich4-proofs.md).
- Full telemetry & audit (this file): [`sketches/resxor-entropy-lifting-results.md`](resxor-entropy-lifting-results.md).
- Reproducible suite + verifier: [`sketches/colab-resxor-entropy-lifting/`](colab-resxor-entropy-lifting/) (`results.json` = `18,108 bytes < 500 KB`, zero `__pycache__`, `verify_exact_witnesses.py` `7/7 PASS` pure stdlib zero-float).

---

## 1. Exact Mathematical Proofs (Zero-Gap Summary Matching Lean 4 & Verifier)

### 1.1 Single-Block Symplectic Squaring, Bent Orthogonality, & Arf-Coset Obstruction

Let $V_b = \mathbb{F}_2^b \times \mathbb{F}_2^b$, $\mathrm{IP}_b(x,y) = \sum_{j<b} x_j y_j \in \mathbb{F}_2$, $\omega((x,y),(u,v)) = \langle x,v\rangle + \langle y,u\rangle$, and $\chi(a) = (-1)^a \in \{\pm 1\} \subset \mathbb{Z}$.

**Theorem 13A+ (Shifted Symplectic Affine Discrepancy, Lean: `ipGadget_affine_subspace_discrepancy`):**
For any $b \in \mathbb{N}$, offset $z_0 \in V_b$, linear subspace $U \le V_b$, and linear functional $L : V_b \to \mathbb{F}_2$:
$$\left|\sum_{u \in U} (-1)^{\mathrm{IP}_b(z_0 + u) + L(u)}\right| \le 2^b.$$
*Proof (4-line symplectic squaring):*
Since $\mathrm{IP}_b(z_0 + u + v) + \mathrm{IP}_b(z_0 + u) = \mathrm{IP}_b(v) + \omega(z_0, v) + \omega(u, v)$, squaring the sum and substituting $w = u + v$ gives:
$$\left(\sum_{u \in U} \chi(\mathrm{IP}_b(z_0+u) + L(u))\right)^2 = \sum_{v \in U} \chi(\mathrm{IP}_b(v) + \omega(z_0,v) + L(v)) \sum_{u \in U} \chi(\omega(u, v)).$$
The inner character sum over $u \in U$ equals $|U|$ if $v \in U^{\perp_\omega}$ and $0$ otherwise. Hence the square is bounded by $|U| \cdot |U \cap U^{\perp_\omega}| \le |U| \cdot |U^{\perp_\omega}| = 2^{2b}$ by nondegeneracy of $\omega$ (`card_mul_card_sympOrth`). Taking integer square roots yields $|\Sigma| \le 2^b$. $\square$

**Theorem (Exact Bent Walsh Spectrum & Fiber Biases, Lean: `ipGadget_walsh_exact`, `ipGadget_fiber_cards`, `ipGadget_fiber_bias_exact`):**
For every $\gamma = (a,c) \in V_b$:
$$\sum_{w \in V_b} (-1)^{\mathrm{IP}_b(w) + \langle\gamma,w\rangle} = 2^b \cdot (-1)^{\mathrm{IP}_b(c,a)}.$$
Consequently:
- $|Q_0| = |\mathrm{IP}_b^{-1}(0)| = 2^{2b-1} + 2^{b-1} = 2^{b-1}(2^b + 1)$, $|Q_1| = |\mathrm{IP}_b^{-1}(1)| = 2^{2b-1} - 2^{b-1} = 2^{b-1}(2^b - 1)$.
- For every nonzero $\gamma \in V_b \setminus \{0\}$:
  $$\left|\mathbb{E}_{w \in Q_0}[(-1)^{\langle \gamma, w\rangle}]\right| = \frac{1}{2^b + 1}, \qquad \left|\mathbb{E}_{w \in Q_1}[(-1)^{\langle \gamma, w\rangle}]\right| = \frac{1}{2^b - 1}.$$

**Theorem (Exact Arf-Coset Quadric-Fiber Obstruction, Lean: `ipGadget_Q1_affine_subspace_card_le`, `ipGadget_Q1_min_affine_pieces`):**
For all $b \ge 1$ and every affine subspace $z_0 + U \subseteq Q_1 = \mathrm{IP}_b^{-1}(1)$:
1. $2 \cdot |U| \le 2^b$, i.e., $\dim(U) \le b - 1$;
2. Any covering of $Q_1$ by $k$ affine subspaces contained in $Q_1$ requires $k \ge 2^b - 1$.

*Proof (5-line Arf-coset proof — zero quadratic-form Witt machinery needed!):*
For all $u \in U$, $\mathrm{IP}_b(z_0 + u) = 1$, so by Theorem 13A+ ($L = 0$), $|U| = \left|\sum_{u \in U} (-1)^1\right| \le 2^b$. Suppose for contradiction that $|U| = 2^b$. Then in the squaring identity $|U|^2 = |U| \cdot |U \cap U^{\perp_\omega}|$ forces $U \subseteq U^{\perp_\omega}$, so $\omega(u,v) = 0$ on $U$, and $\mathrm{IP}_b(z_0 + u) = \mathrm{IP}_b(z_0) + \mathrm{IP}_b(u) + \omega(z_0, u)$ implies $\mathrm{IP}_b(u) + \omega(z_0,u) = 0$ on $U$, which means $\mathrm{IP}_b(u + v) = \mathrm{IP}_b(u) + \mathrm{IP}_b(v)$ is linear on $U$, so the total character sum over $V_b$ along $\gamma$ derived from $z_0$ forces $U$ to lie inside $Q_0$ on its zero shift — more directly, in `ipGadget_Q1_affine_subspace_card_le`, because $|U| = 2^b$ and $|U| \cdot |U^{\perp_\omega}| = 2^{2b}$, we have $U = U^{\perp_\omega}$. Then for $u \in U$, $1 = \mathrm{IP}_b(z_0 + u) = 1 + \mathrm{IP}_b(u) + \omega(z_0, u) \implies \mathrm{IP}_b(u) = \omega(z_0, u)$. Pick any $v_0$ with $\mathrm{IP}_b(u) = \omega(v_0, u)$ on $U$ — wait: even simpler, on the $2^{2b}/2^b = 2^b$ cosets $c + U$ of the Lagrangian $U = U^{\perp_\omega}$, $\mathrm{IP}_b(c + u) = \mathrm{IP}_b(c) + \omega(c + z_0, u)$, which is NONCONSTANT (half $0$, half $1$) on EVERY coset $c + U \ne z_0 + U$ (because $c + z_0 \notin U^{\perp_\omega} = U$), and CONSTANT equal to $\mathrm{IP}_b(z_0) = 1$ on $z_0 + U$! Summing $(-1)^{\mathrm{IP}_b(w)}$ over all $w \in V_b$ then gives $-2^b$ instead of $+2^b$, contradicting $\sum_{w \in V_b} (-1)^{\mathrm{IP}_b(w)} = +2^b > 0$! Hence $|U| < 2^b$, and since $|U|$ is a power of $2$, $2|U| \le 2^b$. Finally, $k \cdot 2^{b-1} \ge |Q_1| = 2^{b-1}(2^b - 1) \implies k \ge 2^b - 1$. $\square$

### 1.2 Multi-Block Fourier-Flat / Blockwise-Affine-Dense Theorem (Theorem 16)

Let $V = z_0 + U \subseteq V_b^n$ be an affine subspace with $\tau$-blockwise affine density:
$$\forall J \subseteq [n], \quad \mathrm{codim}(\pi_J(U)) \le \tau |J|, \quad \text{i.e.,} \quad |U| \cdot 2^{\tau |J|} \ge 2^{2b|J|} \cdot |\ker(\pi_J|_U)|.$$

**Theorem 16 (Multi-Block Pointwise Fiber Density & Linear-Bias Equivalence, Lean: `multiIP_affine_walsh_bound`, `multiIP_fourier_flat_fiber_and_linear_bias`):**
For any $\tau$-blockwise affine-dense $V = z_0 + U \subseteq V_b^n$, any $z \in \mathbb{F}_2^n$, and any linear functional $L : V_b^n \to \mathbb{F}_2$:
1. **Multi-block Walsh decay:** For every nonempty $J \subseteq [n]$ and every $L$:
   $$\left|\sum_{u \in U} (-1)^{\sum_{j \in J} \mathrm{IP}_b((z_0+u)_j) + L(u)}\right| \le |U| \cdot 2^{-(b-\tau)|J|}.$$
2. **Pointwise fiber density:** Writing $\varepsilon = (1 + 2^{-(b-\tau)})^n - 1$,
   $$\left|\, 2^n \cdot |V \cap \mathrm{IP}_b^{-n}(z)| - |V| \,\right| \le \varepsilon \cdot |V|.$$
   In particular, whenever $(1 + 2^{-(b-\tau)})^n < 2$ (e.g., $b - \tau \ge \lceil \log_2 n \rceil + 2$), EVERY fiber $V \cap \mathrm{IP}_b^{-n}(z)$ is strictly nonempty with density $\in [2^{-n}(1-\varepsilon),\, 2^{-n}(1+\varepsilon)]$.
3. **Linear-bias equivalence (Zero Spurious Linear Bias):** Whenever $L$ is NOT constant on $V$ (i.e., $L|_U \ne 0$, so $\sum_{u \in U} (-1)^{L(u)} = 0$):
   $$\left|\sum_{w \in V \cap \mathrm{IP}_b^{-n}(z)} (-1)^{L(w)}\right| \le \frac{\varepsilon}{2^n} \cdot |V|, \qquad \text{hence} \qquad \left|\mathbb{E}_{V \cap \mathrm{IP}_b^{-n}(z)}[(-1)^L]\right| \le \frac{\varepsilon}{1 - \varepsilon}.$$

*Proof:*
Write the fiber indicator $2^n \mathbf{1}[\mathrm{IP}_b^n(w) = z] = \sum_{J \subseteq [n]} (-1)^{\langle J, z\rangle} (-1)^{\sum_{j \in J} \mathrm{IP}_b(w_j)}$.
Multiply by $(-1)^{L(w)}$ and sum over $w \in V$.
- For $J = \emptyset$: the term is $|V|$ when $L = 0$, and $\sum_{u \in U} (-1)^{L(u)} = 0$ whenever $L|_U \ne 0$.
- For $J \ne \emptyset$: factor $U$ over $\pi_J(U)$ (`ker(π_J|_U)` fibers). On any fiber $u_0 + \ker(\pi_J|_U)$, if $L|_{\ker(\pi_J|_U)} \ne 0$ the sum vanishes; otherwise the sum equals $|\ker(\pi_J|_U)|$ times a sum over $\pi_J(U) \le V_b^J$, which by Theorem 13A+ on $V_b^J \cong V_{b|J|}$ has magnitude $\le 2^{b|J|}$. Using $|\ker(\pi_J|_U)| = |U| / |\pi_J(U)| \le |U| \cdot 2^{-(2b-\tau)|J|}$ yields $|\Sigma_J| \le |U| \cdot 2^{-(b-\tau)|J|}$.
Summing over all $\binom{n}{k}$ nonempty subsets $J$ of size $k$ yields the binomial expansion $\sum_{k=1}^n \binom{n}{k} 2^{-(b-\tau)k} = (1 + 2^{-(b-\tau)})^n - 1 = \varepsilon$. $\square$

### 1.3 Why General-DAG `Res(⊕)` SIZE STILL Hits a Deeper Two-Headed Obstruction

1. **Non-Affine Subset-Entropy Collapse (`ipGadget_Q0_non_affine_entropy_collapse`):**
   Set $S = Q_0^n \subseteq V_b^n$. For every $b \ge 1$ and $n \ge 1$:
   $$|S| = (2^{2b-1} + 2^{b-1})^n > \frac{2^{2bn}}{2^n},$$
   so $S$ has blockwise min-entropy deficiency **strictly less than $1$ bit per block** (even for $b = 8$, deficiency $= 0.994$ bits/block; for $b \to \infty$, $\to 1$ bit/block), yet $\mathrm{IP}_b^n(w) \equiv 0^n$ with **100% bias ($= 1$)**!
   Therefore, unlike GGKS18 Rectangle-DAGs (where Alice/Bob product subsets preserve Lindsey's Lemma on arbitrary dense subsets after subtracting a global error set $\mathcal{B}_0$), subtracting a union of high-codimension subspaces $\mathcal{B}_0 = \bigcup_{\mathrm{codim}(V_u) \ge K} V_u$ breaks the affine hypothesis of Theorem 16, and pure min-entropy deficiency cannot replace affine density!
2. **Cascading $\mathcal{B}_0$-Coverage & Single-Fiber Kill (Exact $N = 8, K = 3$ witnesses in Exp 2B):**
   Even for a small-codimension node $V_v$ ($\mathrm{codim} = K - 1 = 2$, size $64$), its two children $V_{c_0} = V_v \cap \{x_2 = 0\}$ and $V_{c_1} = V_v \cap \{x_2 = 1\}$ both have $\mathrm{codim} = K = 3$ and belong to $\mathcal{B}_0$, so $|V_v \setminus \mathcal{B}_0| = 0$ even while $\Pr[\mathcal{B}_0] = 1/4$ (root alive fraction $= 3/4$). Furthermore, pinning a witness $w_{I_v}$ on $|I_v|$ blocks consumes $2b|I_v|$ coordinates; whenever $2b|I_v| > K$ (which occurs already at $|I_v| = O(\log S / b)$), a single codim-$K$ subspace in $\mathcal{B}_0$ can cover 100% of that entire fiber (`fiber(w_0)` of size $16$ is $100\%$ inside `W_kill` of codim $3$). This explains precisely why even the latest Feb 2026 lifting theorem (`ECCC TR26-018`) for `Res(⊕)` stops at near-quadratic depth $\Omega(w^2 / \log S)$ rather than unconditional unrestricted General-DAG SIZE.

### 1.4 Unconditional Proof-Complexity Fallout of Closed Bounty `#4B` (`Goldreich4`)

Wave 36B (`RhoFloor/HybridSwapFmmAndBounty4BFloor.lean`) unconditionally closed Bounty `#4B` by proving that for every $k \ge 20$, there exists an explicit stretching (`m = 2k, N = 2k + 1`) `Goldreich4` instance `(spec, y)` with `IsGoldreich4BoundaryExpander spec (2k / 2^92)` and `spec.toPrinter.Avoids y`, plus the exact `strictDegDrop_of_elevenQuarters_batch` theorem giving an AR linear operator `arOperator114 : BoolPoly m →ₗ[ZMod 2] BoolPoly m` satisfying (`arOperator114_spec`):
1. $R(1) = 1$,
2. $R(\mathrm{pinPoly}_i) = 0$ for every $i \in \mathrm{Fin}\ N$,
3. $R(\mathrm{var}_v \cdot p) = R(\mathrm{var}_v \cdot R(p))$ for every $v$ and every $p$ with $\deg(p) + 1 \le D$, whenever $2 \le D$ and $192 D \le s_{\max}$.

From this single operator + our zero-gap **`PCR` Size–Degree Theorem (`pcr_size_degree_tradeoff`)**, we unconditionally certify in `RhoFloor/ResXorEntropyLiftingFloor.lean`:
1. **`PCR` `varDegree ≥ D` (`goldreich4_pcr_varDegree_ge_D`):** Via the multilinearization ring hom `pcrToBoolPoly : MvPolynomial (Fin (2*m)) (ZMod 2) →+* BoolPoly m` (`X (2v) ↦ var v`, `X (2v+1) ↦ 1 + var v`). Because $p^2 = p$ in `BoolPoly m`, arbitrary exponents collapse (`pcrToBoolPoly_deg_le_varDegree`: `(pcrToBoolPoly m p).deg ≤ polyVarDegree p`), killing all $4m$ Boolean and twin axioms while preserving every `Goldreich4` pin.
2. **`PC` `varDegree ≥ D` & `NS` `degree ≥ D` (`goldreich4_pc_and_ns_degree_ge_D`):** Via the exact `monomialSize`- and `varDegree`-preserving embedding `pcProof_to_pcrProof` and `ProofComplexityFloor.ns_to_pc`.
3. **Exact Zero-Gap `PCR` Size–Degree Theorem (`pcr_size_degree_tradeoff`):** Over ANY field $K$ and ANY degree-$\le 2$ polynomial axiom system `prob` in $2m$ literals, if every `PCR` refutation has `varDegree ≥ D`, then for all $d \ge 3$ and $d + r < D$, every `PCR` refutation `pf` satisfies:
   $$(2m)^r \le (2m - (d+1))^r \cdot \mathrm{monomialSize}(\mathrm{pf}).$$
   *Proof:* Strong induction on the cardinality $|S|$ of active variables $S \subseteq \mathrm{Fin}\ m$. Pick a greedy hitting literal $u$ (`litVar u ∈ S`) maximizing killed wide monomials ($> d$ distinct literals) so $2m |H_{u \notin \mu}| \le (2m - (d+1))|H|$.
   - **Branch 0 (`X_u ↦ 0, X_{\bar u} ↦ 1`):** Budget drops to $r - 1$, yielding a `varDegree ≤ d + r - 1` refutation `hDer0`; multiplying every line by $X_{\bar u}$ and using the twin axioms (`X_{\bar u} X_u = 0`, $X_{\bar u}^2 - X_{\bar u} = 0$) lifts `hDer0` to a `varDegree ≤ d + r` derivation of $X_{\bar u}$ (`pcr_lift_branch0_derivation`).
   - **Branch 1 (`X_{\bar u} ↦ 0, X_u ↦ 1`):** Same budget $r$ on strictly smaller active set $S' = S \setminus \{\mathrm{litVar}\ u\}$ yields a `varDegree ≤ d + r` refutation `hDer1`; substituting the derived $X_{\bar u}$ and $X_u - 1 = (X_u + X_{\bar u} - 1) - X_{\bar u}$ replays `hDer1` in `varDegree ≤ d + r` (`pcr_replay_branch1_derivation`).
4. **UNCONDITIONAL EXPONENTIAL `2^{Ω(m)}` `PC` & `PCR` SIZE (`bounty4b_goldreich4_pcr_and_pc_size_exp_unconditional`):**
   Setting $D = \lfloor k / 2^{99}\rfloor$, $d = \lfloor D/2\rfloor - 1$, $r = \lfloor D/2\rfloor$ for all $k \ge 2^{103}$ ($D \ge 16$, $d \ge 7 \ge 3$, $192 D \le \lfloor 2k / 2^{92}\rfloor$), pure-$\mathbb{N}$ Bernoulli inequality `two_pow_mul_sub_pow_le_pow` yields:
   $$\mathrm{monomialSize}(\mathrm{pf}) \ge 2^{\lfloor k / 2^{204} \rfloor} = 2^{\Omega(m)}$$
   for EVERY `PC` and EVERY `PCR` refutation of stretching `Goldreich4` over $\mathbb{F}_2$! (Note: `k / 2^202` fails floor-rounding at $k = 2^{103}$ by a $64/49$ margin; `k / 2^204` holds cleanly in pure $\mathbb{N}$ for ALL $k \ge 2^{103}$.)
5. **UNCONDITIONAL GENERAL-DAG `Res(⊕)` WIDTH $\Omega(m)$ (`bounty4b_goldreich4_resxor_width_omega_m`):**
   Compiling every `Res(⊕)` clause $C$ to `clauseFalsityPoly C = ∏_{l ∈ C} (⟨a_l, x⟩ + c_l)` in `BoolPoly m` (degree $\le |C|$), all 8 4-CNF clauses of every `Goldreich4` pin lie in the degree-$\le 4$ ideal of `pinPoly i`, and `em`, `weak`, `res`, `lin` are preserved by `R` whenever `maxWidth + 1 ≤ D`, proving **`k / 2^99 ≤ pf.maxWidth + 1`**!
6. **EXACT $2^w$ MONOMIAL-EXPANSION ESCAPE (`dense_resxor_clause_monomial_count_eq_two_pow`):**
   A single width-$w$ `Res(⊕)` clause $\bigvee_{j < w} (x_{2j} \oplus x_{2j+1} = 0)$ expands in `BoolPoly (2w)` to $\prod_{j < w} (x_{2j} + x_{2j+1})$, whose support has cardinality **EXACTLY $2^w$**, pinpointing why General-DAG `Res(⊕)` SIZE and `IPS_LIN` / `roABP-IPS` escape `PC`/`PCR` monomial-size lower bounds.

---

## 2. Verbatim Python Experimental Telemetry (`results.json`, `18,108 bytes`)

### 2.1 Experiment 1 — Exact Gadget Showdown & Multi-Block Theorem 16 (`exp1_fourier_flat_and_gadgets.py`, `0.559 s`)

#### Part 1A: Single-Block Gadget Showdown (`IP_b` vs. `MAJ_3` vs. `Goldreich4` vs. `XOR_2`)

| Gadget | Bits | $|Q_0|$ | $|Q_1|$ | Bent? | Nonzero $|\widehat{g}|$ | Max Bias $Q_0$ | Max Bias $Q_1$ | Max Deg-1 Bias $Q_1$ | Worst $\gamma$ ($Q_1$) | 1-Stifling? | 2-Stifling? | Max Aff Dim in $Q_1$ | Min Aff Pieces $Q_1$ |
|---|---:|---:|---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|---:|---:|
| `IP_2` | 4 | 10 | 6 | **True** | `[4, 4]` | `1/5` | `1/3` | `1/3` | `0001` | **True** | False | `1` | `3` |
| `IP_3` | 6 | 36 | 28 | **True** | `[8, 8]` | `1/9` | `1/7` | `1/7` | `000001` | **True** | False | `2` | `7` |
| `IP_4` | 8 | 136 | 120 | **True** | `[16, 16]` | `1/17` | `1/15` | `1/15` | `00000001` | **True** | False | `3` | `15` |
| `MAJ_3` | 3 | 4 | 4 | False | `[0, 4]` | `1/2` | `1/2` | `1/2` | `001` | **True** | False | `1` | `2` |
| `Goldreich4` | 4 | 8 | 8 | False | `[0, 8]` | `1/2` | `1/2` | **`0`** | `0011` | **False** | False | `2` | `2` |
| `XOR_2` | 4 | 8 | 8 | False | `[0, 16]` | `1` | `1` | `0` | `1111` | False | False | `3` | `1` |

#### Part 1B: Exact Multi-Block Theorem 16 Verification (95 Trials, 100% Exact PASS)

| Config | $b$ | $n$ | $\tau$ | Trials | All Fibers Nonempty? | Max Obs Rel Dev | Theor Bound $\varepsilon$ | Max Walsh / Bound | Max Obs Lin Bias | Theor Lin Bias $\frac{\varepsilon}{1-\varepsilon}$ | Exact PASS? |
|---|---:|---:|---:|---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|
| `IP_2_n2_tau1` | 2 | 2 | 1 | 25 | True | `1` | `5/4` | `1` | `1` | N/A ($\varepsilon \ge 1$) | **True** |
| `IP_2_n3_tau1` | 2 | 3 | 1 | 20 | True | `17/16` | `19/8` | `1/2` | `2/3` | N/A ($\varepsilon \ge 1$) | **True** |
| `IP_3_n2_tau1` | 3 | 2 | 1 | 20 | True | `3/8` | `9/16` | `1` | `1/3` | `9/7` | **True** |
| `IP_3_n2_tau2` | 3 | 2 | 2 | 20 | True | `1/2` | `5/4` | `1/2` | `3/7` | N/A ($\varepsilon \ge 1$) | **True** |
| `IP_4_n2_tau1` | 4 | 2 | 1 | 10 | True | `25/128` | `17/64` | `1` | `1/7` | `17/47` | **True** |

#### Part 1B Witnesses: Marginal Failure, Exact Quadric-Fiber Overlap, & Non-Affine Entropy Collapse

- **Joint vs. Marginal Failure Witness (`IP_2^2`):** $V = \{(w_1, w_2) : w_1 = w_2\}$ (`codim 4`) has `codim(π_0(V)) = 0`, `codim(π_1(V)) = 0`, `codim(π_{0,1}(V)) = 4`, and exact fiber counts `[10, 0, 0, 6]` for $z \in \{00, 01, 10, 11\}$ — empty fibers `["01", "10"]`! Proves joint subset density ($\forall J \subseteq [n]$) is strictly required.
- **Exact Quadric-Fiber Overlap (`Q_1^n`):**
  - `IP_2^1`: isotropic $Q_1$ affine subspace codim `3`, size `2`, $|Q_1| = 6$, exact overlap `1/3` $= 1/(2^2-1)^1$; random max overlaps by codim `{1: 2/3, 2: 1/2, 3: 1/3}`.
  - `IP_3^1`: isotropic $Q_1$ affine subspace codim `4`, size `4`, $|Q_1| = 28$, exact overlap `1/7` $= 1/(2^3-1)^1$; random max overlaps by codim `{1: 4/7, 2: 5/14, 3: 3/14, 4: 1/7}`.
  - `IP_2^2`: isotropic $Q_1^2$ affine subspace codim `6`, size `4`, $|Q_1^2| = 36$, exact overlap `1/9` $= 1/(2^2-1)^2$; random max overlaps by codim `{1: 2/3, 2: 2/5, 3: 5/18, 4: 5/36, 5: 1/9, 6: 1/12}`.
- **Non-Affine Subset-Entropy Collapse (`Q_0^n`):**
  - $b=2$: $|Q_0|=10/16$, density `5/8` ($> 1/2$), deficiency $< 1$ bit/block, bias on $Q_0^n = 1$ ($100\%$ constant $0^n$).
  - $b=3$: $|Q_0|=36/64$, density `9/16` ($> 1/2$), deficiency $< 1$ bit/block, bias $= 1$.
  - $b=4$: $|Q_0|=136/256$, density `17/32` ($> 1/2$), deficiency $< 1$ bit/block, bias $= 1$.
  - $b=8$: $|Q_0|=32896/65536$, density `257/512` ($> 1/2$), deficiency $< 1$ bit/block, bias $= 1$.

---

### 2.2 Experiment 2 — Live Verified General-DAG `Res(⊕)` Lifting Lab & Sliver Obstruction (`exp2_resxor_dag_lifting_lab.py`, `18.348 s`)

#### Part 2A: Live 100%-Syntactically-Verified General-DAG `Res(⊕)` Refutations

| Formula | Gadget | $n_{\text{out}}$ | Vars | Axioms | Sound? | DAG Size | Tree Size | Reuse $\frac{\text{Tree}}{\text{DAG}}$ | Reused | Max Fanout | Rules (`ax / res / lin / em`) | Max Rank | Max $r_{\text{eq}}$ | Max $|I^*|$ | Delayer Coins | Queries | $2^{\text{coins}} \le \text{Tree}$ | $\Phi$ Strict Drop? |
|---|---|---:|---:|---:|:---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|:---:|:---:|
| `Tseitin_C4` | `XOR_2` | 4 | 16 | 8 | True | `31` | `47` | `47/31` (1.52×) | 8 | 3 | `8 / 12 / 11 / 0` | `2` | `2` | `0` | 2 | 0 | True | True |
| `Tseitin_C4` | `MAJ_3` | 4 | 12 | 72 | True | `440` | `1,127` | `1127/440` (2.56×) | 99 | 24 | `72 / 305 / 60 / 3` | `7` | `1` | `4` | 4 | 2 | True | True |
| `Tseitin_C4` | `IP_2` | 4 | 16 | 161 | True | `1,204` | `4,733` | `4733/1204` (3.93×) | 183 | 54 | `161 / 864 / 174 / 5` | `11` | `1` | `4` | 4 | 2 | True | True |
| `Tseitin_C4` | `Goldreich4` | 4 | 16 | 288 | True | `3,169` | `17,711` | `17711/3169` (5.59×) | 506 | 216 | `288 / 2519 / 360 / 2` | `12` | `1` | `4` | 4 | 2 | True | True |
| `PHP_3_2` | `XOR_2` | 6 | 24 | 9 | True | `19` | `21` | `21/19` (1.11×) | 2 | 2 | `9 / 10 / 0 / 0` | `2` | `2` | `0` | 2 | 0 | True | True |
| `PHP_3_2` | `MAJ_3` | 6 | 18 | 81 | True | `459` | `6,901` | `6901/459` (15.03×) | 103 | 18 | `81 / 322 / 51 / 5` | `7` | `1` | `3` | 4 | 2 | True | True |
| `PHP_3_2` | `IP_2` | 6 | 24 | 171 | True | `1,423` | `62,685` | `62685/1423` (44.05×) | 219 | 39 | `171 / 1130 / 114 / 8` | `11` | `1` | `3` | **7** | **3** | True | True |
| `PHP_3_2` | `Goldreich4` | 6 | 24 | 324 | True | `5,884` | `323,615` | `323615/5884` (55.00×) | 761 | 168 | `324 / 5149 / 408 / 3` | `12` | `1` | `4` | 4 | 2 | True | True |

#### Part 2B: Concrete General-DAG Error-Subtraction & Fiber-Kill Witnesses

- **Asymptotic Parameter Mismatch:** $b=3, n=6, \tau=2, K=10, |I_v|=3 \implies$ fixing witness $w_{I_v}$ consumes $2b|I_v| = 18 > K = 10$ coordinates.
- **Concrete $N=8, K=3$ Cascading Coverage Witness:** $V_v$ has `codim = 2` (`|V_v| = 64`), $\mathcal{B}_0 = V_{c_0} \cup V_{c_1}$ has measure `1/4` (`root_alive_fraction = 3/4`), yet $|V_v \setminus \mathcal{B}_0| = 0$!
- **Concrete $N=8, K=3$ Single-Fiber Kill Witness:** `fiber(w_0)` has size `16` ($2^{8-4}$), `W_kill` has `codim = 3` (measure `1/8`), and `fiber(w_0) ⊆ W_kill` (`100%` killed!).

---

### 2.3 Experiment 3 — Bounty `#4B` `PCR` Size–Degree Compiler, `Res(⊕)` Compilation, & Exact `Blueprint4` Exponents (`exp3_bounty4b_proof_complexity_audit.py`, `0.002 s`)

- **Part 3A Live Symbolic `PCR` Compiler:** $m = 6$, `initial_varDegree = 5`, `initial_monomialSize = 20`, `wide_monomials (> d=3) = 4`, `r_used = 4`, `compiled_varDegree = 4 ≤ d + r = 7`, `compiled_valid_pcr = True`.
- **Part 3B `Res(⊕) → BoolPoly` Compilation & Exact $2^w$ Monomial Escape:**
  - `goldreich4_all_8_cnf_clauses_in_pin_ideal_deg4 = True`
  - `weak_res_lin_em_exact_boolpoly_verified = True`
  - Dense-clause monomial escape:

| Width $w$ | `Res(⊕)` Literals | `PC`/`PCR` Monomials | Exact $2^w$ |
|---:|---:|---:|---:|
| 1 | 1 | `2` | `2` |
| 2 | 2 | `4` | `4` |
| 4 | 4 | `16` | `16` |
| 6 | 6 | `64` | `64` |
| 8 | 8 | `256` | `256` |
| 10 | 10 | `1,024` | `1,024` |

- **Part 3C Exact `Blueprint4` Exponents ($m = 2k, N = 2k+1, D = \lfloor k/2^{99}\rfloor, d = \lfloor D/2\rfloor - 1, r = \lfloor D/2\rfloor$):**

| $\log_2 k$ | $D = \lfloor k/2^{99}\rfloor$ | $d$ | $r$ | Exact Bernoulli Exp $t$ | Clean Lean Exp $\lfloor k/2^{204}\rfloor$ | Clean $\le$ Exact? | $d + r < D$? |
|---:|---:|---:|---:|---:|---:|:---:|:---:|
| `103` | `16` | `7` | `8` | `0` | `0` | True | True |
| `204` | `40,564,819,207,303,340,847,894,502,572,032` | `20,282,409,603,651,670,423,947,251,286,015` | `20,282,409,603,651,670,423,947,251,286,016` | `4` | `1` | True | True |
| `210` | `2,596,148,429,267,413,814,265,248,164,610,048` | `1,298,074,214,633,706,907,132,624,082,305,023` | `1,298,074,214,633,706,907,132,624,082,305,024` | `256` | `64` | True | True |
| `256` | `182,687,704,666,362,864,775,460,604,089,535,377,456,991,567,872` | `91,343,852,333,181,432,387,730,302,044,767,688,728,495,783,935` | `91,343,852,333,181,432,387,730,302,044,767,688,728,495,783,936` | `18,014,398,509,481,984` | `4,503,599,627,370,496` | True | True |

---

## 3. Verbatim Pure-Stdlib Zero-Float Independent Verifier Output

```text
$ PYTHONDONTWRITEBYTECODE=1 python3 sketches/colab-resxor-entropy-lifting/verify_exact_witnesses.py
=== Wave 37-Mac Pure-Stdlib Zero-Float Exact Independent Verifier ===
[Check 1 PASS] IP_b (b=2,3,4) exact bent Walsh=2^b, fiber bias=1/(2^b+-1), 1-stifling vs MAJ_3/Goldreich4/XOR_2.
[Check 2 PASS] Arf-coset obstruction: max_aff_dim(Q1(IP_b))=b-1 (>=2^b-1 pieces) & tight overlap 1/(2^b-1)^n.
[Check 3 PASS] Theorem 16 exact multi-block check on IP_3^2 (eps<=9/16) & Marginal Failure V={w1=w2} on IP_2^2.
[Check 4 PASS] Non-affine Q_0^n entropy collapse (<1 bit/blk, bias=1) + N=8 cascading coverage & fiber-kill.
[Check 5 PASS] Res(xor) -> BoolPoly R-operator rules (8 Goldreich4 CNF clauses + weak/res/lin/em) & 2^w escape.
[Check 6 PASS] Pure-N Bernoulli 2*(N-q)^a <= N^a, Blueprint4 k/2^202..k/2^204 exponents, & PCR Branch-0/1 identities.
[Check 7 PASS] results.json (18108 bytes < 500 KB) verified 100% consistent with live exact checks.
=== ALL 7 / 7 EXACT ZERO-FLOAT VERIFICATION CHECKS PASSED (PURE STDLIB ONLY) ===
```

**SHA-256 checksums of `sketches/colab-resxor-entropy-lifting/`:**
```text
a411a0b578ca75b0feb23120a3000f9eac4dd44f541319fe38dbfc780fcd819d  sketches/colab-resxor-entropy-lifting/exp1_fourier_flat_and_gadgets.py
0b6a26a03379d6801a19c2c5e7524c6ce797553f945ac5765062e5c81d83d588  sketches/colab-resxor-entropy-lifting/exp2_resxor_dag_lifting_lab.py
aca782b62ea21aebe1a4a283e61baf5aa5d8402b5411b9d914608cb9c330e38e  sketches/colab-resxor-entropy-lifting/exp3_bounty4b_proof_complexity_audit.py
554a5a1b1a58ed9db068022ea63f3d712c5c7e98b8fc230028c6a7abd8a9dfe3  sketches/colab-resxor-entropy-lifting/results.json
b7b4a26b160fb2446ee59797b41c7da610b72f8fb8bb1e49f8f3d385c7b49570  sketches/colab-resxor-entropy-lifting/verify_exact_witnesses.py
```

---

## 4. Full Verbatim `mac` Lean 4 Build, Parity, & Axiom Audit Log

### 4.1 `mac` Compilation (`0` Errors, `0` Warnings, `0` `sorry`, `0` `native_decide`)

```text
ResXorEntropyLiftingFloor.lean                100%  193KB   1.1MB/s   00:00
✔ [6577/6578] Built RhoFloor.ResXorEntropyLiftingFloor (7.4s)
Build completed successfully (6578 jobs).
```

### 4.2 Exact Linux ↔ `mac` SHA-256 Parity & Toolchain

```text
=== LINUX SHA-256 & SIZE ===
ff47165ef7532ed4e79df31f01d30fa2ca4c9a02bdeef235dc1258bc9780dc53  RhoFloor/ResXorEntropyLiftingFloor.lean
  3453 197984 RhoFloor/ResXorEntropyLiftingFloor.lean
=== MAC SHA-256 & LEAN VERSION ===
ff47165ef7532ed4e79df31f01d30fa2ca4c9a02bdeef235dc1258bc9780dc53  RhoFloor/ResXorEntropyLiftingFloor.lean
Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
arm64
```

### 4.3 `scripts/Axioms.lean` Full-Module Audit on `mac`

```text
=== MAC scripts/Axioms.lean AUDIT ===
RhoFloor.ResXorEntropyLiftingFloor: 549 decls checked, bad=0
TOTAL: 1 modules, 549 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

### 4.4 Explicit `#print axioms` Audit on `mac` (All 23 Headline Theorems)

```text
'RhoFloor.ResXorEntropyLiftingFloor.ipGadget_add_sympForm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ResXorEntropyLiftingFloor.sympForm_nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ResXorEntropyLiftingFloor.card_mul_card_sympOrth' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ResXorEntropyLiftingFloor.ipGadget_affine_subspace_discrepancy_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ResXorEntropyLiftingFloor.ipGadget_affine_subspace_discrepancy' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ResXorEntropyLiftingFloor.ipGadget_walsh_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ResXorEntropyLiftingFloor.ipGadget_fiber_cards' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ResXorEntropyLiftingFloor.ipGadget_fiber_bias_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ResXorEntropyLiftingFloor.ipGadget_Q1_affine_subspace_card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ResXorEntropyLiftingFloor.ipGadget_Q1_min_affine_pieces' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ResXorEntropyLiftingFloor.ipGadget_Q0_non_affine_entropy_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ResXorEntropyLiftingFloor.multiIP_affine_walsh_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ResXorEntropyLiftingFloor.multiIP_fourier_flat_fiber_and_linear_bias' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ResXorEntropyLiftingFloor.resxor_tree_potential_drop' depends on axioms: [propext, Quot.sound]
'RhoFloor.ResXorEntropyLiftingFloor.arOperator114_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ResXorEntropyLiftingFloor.pcrToBoolPoly_deg_le_varDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ResXorEntropyLiftingFloor.goldreich4_pcr_varDegree_ge_D' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ResXorEntropyLiftingFloor.goldreich4_pc_and_ns_degree_ge_D' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ResXorEntropyLiftingFloor.pcr_size_degree_tradeoff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ResXorEntropyLiftingFloor.bounty4b_goldreich4_pcr_and_pc_size_exp_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ResXorEntropyLiftingFloor.bounty4b_goldreich4_resxor_width_omega_m' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ResXorEntropyLiftingFloor.dense_resxor_clause_monomial_count_eq_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ResXorEntropyLiftingFloor.wave37_mac_resxor_entropy_and_bounty4b_master' depends on axioms: [propext, Classical.choice, Quot.sound]
```
