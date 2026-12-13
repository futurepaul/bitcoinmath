# Track 8 Executive Brief — Cubic-Wire Erasure for `MM_n` & the Exact Degree-4 Guitar-Harmonics Wall

**Verdict:** **AUDITED BY ASTRA-6.3 (`xhigh`), ALL REVISIONS APPLIED, READY FOR STANDALONE PALOMAR PACKAGE + PAPER.**  
All 26 Lean 4 headline declarations in [Track8.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean) (`5,667` lines) compile with exit code `0`, ZERO errors, ZERO warnings, ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`, and axioms strictly `[propext, Classical.choice, Quot.sound]`.

> **Clear Local vs. External Separation:** `Track8.lean` locally verifies Step B (`stepB_mm_extraction_ceilSqrt`), Step A (`stepA_deg3_program_erasure`, `stepA_two_cuts_sharp_witness`), rank monotonicity (`f2MMTensorRank_mono`), the unconditional degree-3 reduction (`track8_deg3_mc_f2mm_ge_half_tensor_rank`), the transitivity plug-in wrapper (`track8_deg3_mc_f2mm_of_tensor_rank_lb`), the unbounded-degree affine-stepped peeling theorem (`guitar_harmonics_affine_stepped_unbounded_tensor_rank_le`), and the exact three-way Degree-4 Wall (`deg4_wall_*`). The **external** OpenAI Act I bound ($\omega_{\mathbb{F}_2} = 9/4$ / finite-size $R_{\mathbb{F}_2}(\mathrm{MM}_k) \ge k^{9/4}$) is NOT imported into `Track8.lean`; plugging it externally into our transitivity wrapper yields the asymptotic cubic-wire lower bound $\liminf_{n \to \infty} t / n^2 \ge 1/8$.

---

## 1. Mission 1 Verdicts (Degree-3 `MM_n`)

### Step B — Standalone Matrix Multiplication Extraction Under `h` Linear Constraints (`stepB_mm_extraction_ceilSqrt`)
- **Statement:** Given ANY $h$ homogeneous linear functionals $f_1, \dots, f_h : \mathbb{F}_2^{n\times n} \times \mathbb{F}_2^{n\times n} \to \mathbb{F}_2$ and $k = \max(0, n - 2\lceil\sqrt{h}\rceil)$, there exist linear maps $\Phi_A, \Phi_B : \mathbb{F}_2^{k\times k} \to \mathbb{F}_2^{n\times n}$ and $P \in \mathbb{F}_2^{k\times n}$, $Q \in \mathbb{F}_2^{n\times k}$ such that $f_s(\Phi_A X, \Phi_B Y) = 0$ for all $s$ and $P (\Phi_A X \cdot \Phi_B Y) Q = X Y$ identically.
- **Key audit points:**
  - *Pure integer double-counting:* $2^{\ell^2} \cdot 2^{\ell(n - \ell - 1)} = 2^{\ell n - \ell} < 2^{\ell n}$ strictly for all $\ell \ge 1$ (vacuous for $\ell = 0$). Zero off-by-one bugs.
  - *Step B(2) augmentation over $\mathbb{F}_2$:* Augmenting $U := U_1 + U_2$ ($\dim U \le 2\ell$) forces $(M_* + N)^\top v_i = M_*^\top v_i$ and hence $\mathrm{rowspace}(N) \subseteq W$ over *any* field (using $N^\top x = (M_* + N)^\top x - M_*^\top x$), while $\dim U^\perp \ge \max(0, n - 2\ell) = k$ matches the inner pairing rank with zero loss to $k$.
  - *$\mathbb{F}_2$ self-orthogonality:* Handled cleanly via nondegenerate Frobenius duality in B(3) and left radical $W_A^\perp \cap W_B$ ($\dim \le \ell$) in B(4).
- **Python stress test:** 132 adversarial suites across 20 $(n, h)$ pairs — **97 nontrivial $k \ge 1$ suites** verified exact bilinearity and constraint satisfaction (and 35 vacuous $k = 0$ boundary suites returning early).

### Step A — Two-Cut Cubic Erasure (`stepA_deg3_program_erasure`, `stepA_two_cuts_sharp_witness`)
- **Statement:** Every degree-$\le 3$ program $P$ on $\mathbb{F}_2^N$ collapses simultaneously to degree $\le 2$ on a linear subspace $V \le \mathbb{F}_2^N$ of codimension $\le 2t$ ($t = \dim \mathrm{span}(\text{cubic parts})$).
- **Key algebraic upgrade:** Purely linear symplectic basis $\Phi$ (no affine shift) + exact pointwise rank-4 identity $A \cdot B = (\ell_B + c_B) \cdot A$ over $\mathbb{F}_2$ (all 32 rank-4 kernel $B$'s). Cuts $\mu_1 = \alpha, \mu_2 = \beta + \ell_B$ reduce $u \cdot v$ pointwise to degree $\le 2$ for ALL constants $(c_1, c_2)$. Ranks $0$ and $\ge 6$ take $\le 1$ cut; ranks $2$ and $4$ take $\le 2$ cuts.
- **Exact sharpness (`Test 8`):** Kernel-verified in Lean (`stepA_two_cuts_sharp_witness`, no `native_decide`): on $\mathbb{F}_2^6$, $0/63$ single homogeneous cuts kill $(x_0 x_1 + x_2 x_3 + x_4)(x_0 x_2 + x_1 x_3 + x_5)$, while 2 cuts suffice.

### Main Theorem (`track8_deg3_mc_f2mm_ge_half_tensor_rank` + `f2MMTensorRank_mono`)
- Unconditional local Lean theorem:
  $$k = \max(0,\, n - 2\lceil\sqrt{2t}\rceil), \qquad R_{\mathbb{F}_2}(\mathrm{MM}_k) \;\le\; 2m.$$
- Exact finite-$n$ lower bound (using `f2MMTensorRank_mono`): whenever $1 \le q \le n$ and $2m < R_{\mathbb{F}_2}(\mathrm{MM}_q)$,
  $$t \;>\; \frac{1}{2}\left\lfloor \frac{n - q}{2} \right\rfloor^2.$$
- *External Act I (`ω_{𝔽₂} = 9/4`) consequence:* Any family of arbitrary-depth degree-$\le 3$ multipliers with $m = o(n^{9/4})$ (in particular $m = O(n^2)$) must satisfy $\liminf_{n \to \infty} t / n^2 \ge 1/8$.

---

## 2. Mission 2 Verdicts (Paul's Guitar-Harmonics Investigation)

1. **Stronger Unbounded-Degree Peeling Theorem (`guitar_harmonics_affine_stepped_unbounded_tensor_rank_le` — Astra upgrade):**  
   If a circuit computing $\mathrm{MM}_n$ satisfies `IsAffineSteppedAbove3` (every wire exceeding degree $3$ admits a semantic factorization through earlier wires with at least one globally affine operand — strictly more general than syntactic gate operands, with **NO global degree cap $d$** and **NO sum over higher levels**!), direct peeling at $d = c = 2$ gives:
   $$R_{\mathbb{F}_2}\!\big(\mathrm{MM}_{\max(0,\, n - 2\lceil\sqrt{2\,t_{\ge 3}}\rceil)}\big) \;\le\; 2m, \qquad t_{\ge 3} = \mathrm{degQuotDim}(P, 2).$$
   *(The earlier bounded-degree sum bound `guitar_harmonics_affine_stepped_deg_d_tensor_rank_le` is retained as a 4-line corollary via `f2MMTensorRank_mono`.)*

2. **Exact Sharp Three-Way Degree-4 Wall (`deg4_wall_affine_subspace_resists_lt_r_cuts`, `deg4_wall_killed_by_r_cuts`, `deg4_wall_three_operand_types`):**  
   - For every $r \ge 1$, the single quartic wire $w_r = A_r \cdot B_r$ on $\mathbb{F}_2^{4r}$ ($2r + 1$ ANDs, depth 2, $t_4 = 1$) resists **every linear AND affine subspace** of codimension $< r$, while codimension $r$ kills it identically ($c^*(w_r) = r$).
   - **All three** exact nonlinear degree-4 operand pairs are realized on the **same $4r$ variables** with identical product $u \cdot v = A_r \cdot B_r$ and explicit exact-degree lower bounds (`¬ IsDegLe 1`, `¬ IsDegLe 2`):
     - Exact $(2, 2)$: $u = A_r$, $v = B_r$
     - Exact $(3, 2)$: $u = A_r + z_0 (1 + B_r)$, $v = B_r$
     - Exact $(3, 3)$: $u = A_r + z_0 (A_r + B_r)$, $v = B_r + z_0 (A_r + B_r)$
   - **Precise scope:** Rules out a **uniform constant number of parity cuts per independent quartic direction**, NOT all parity-cut or output-sensitive restriction methods (e.g., for $n = 2s$, putting $w_r$ solely on the top $s$ rows of $A$ allows zeroing those rows while preserving an intact $\mathrm{MM}_s$).

---

## 3. Prior-Work Attribution Summary
- **Strassen's compression theorem** (Wigderson–Zuiddam Part III Thm 11.8; CCC 2026 *Asymptotic Rank Speedup Theorems, Revisited* §5.4 — also a candidate future large-field polarized route from constant $1/8$ toward $1/4$).
- **Boyar–Find** (`arXiv:1407.6169`, quadratic vs. unrestricted multiplicative complexity).
- **Yuki Obuchi** (`ObuchiYuki/math` `Flatten.lean` & `ADDITIVE.md` quotient invariant and 4-fiber proof; `ObuchiYuki/f2-matmul-and-complexity` unrestricted $> 2n^2$ bounds in the same underlying XOR–AND circuit model with unrestricted intermediate degree).
- **Carlet–Feukoua–Sălăgean (2025, Prop 8 & Thm 9)** (`doi:10.1007/s10623-025-01702-z`, degree-drop stability under affine restrictions).

---

## 4. Deliverables
- **Lean 4 Proof:** [Track8.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean) (`5,667` lines; `lake env lean RhoFloor/Frontier/Track8.lean` exits `0`, zero warnings, all 26 theorems strictly `[propext, Classical.choice, Quot.sound]`)
- **Lean Status & Axiom Audit:** [TRACK8_LEAN_STATUS.md](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/TRACK8_LEAN_STATUS.md)
- **Standalone Proof Draft:** [PROOF_DRAFT.md](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track8_cubic_wires_mm/PROOF_DRAFT.md)
- **Python Audit Scripts:** [audit_steps_a_and_b.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track8_cubic_wires_mm/audit_steps_a_and_b.py), [guitar_harmonics_deg4.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track8_cubic_wires_mm/guitar_harmonics_deg4.py), [check_deg4_cases32_33.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track8_cubic_wires_mm/check_deg4_cases32_33.py)
