# `algebraic-rigidity-and-ips`: Binary Matrix & 3-Tensor Rigidity, Exponential PC/PCR & Linear `Res(⊕)` Lower Bounds, Arbitrary-Field Determinantal Complexity, and Any-Order Functional `IPS_LIN` Lower Bounds

> **Lean Toolchain:** `leanprover/lean4:v4.36.0` · **Mathlib4:** `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
> **Verification Standard:** Self-contained Lean 4 (`module`) package (`Challenge.lean`, `Solution.lean`, `Audit.lean`, `comparator.json`, `formalization.yaml`). Zero `sorry` outside `Challenge.lean`, zero custom `axiom`, zero `native_decide`; all 11 headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]` and pass both `Audit.lean` and `lake comparator` (`nanoda_bin` + Lean default kernel). *(Note: `Challenge.lean` currently imports 9 project-local `Statements/` modules; submitting to Palomar Registry requires inlining statements into a single Mathlib-only `Challenge.lean` ≤ 1,000 lines / 100 KiB or splitting into smaller single-challenge packages, plus a public commit pin.)*
> **Author & Methodology Disclosure:** Authored by Paul Miller with AI assistance and mechanically verified in the Lean 4 kernel. Prior to external peer review, results are presented as *proved and verified here* rather than claimed as peer-reviewed priority results.

---

## Abstract

This standalone, pure-Mathlib4 Lean 4 formalization proves unconditional lower bounds across four core areas of algebraic complexity and algebraic proof complexity: **binary matrix and 3-tensor rigidity**, **propositional/algebraic proof complexity over expander-based 4-local constraint systems**, **exact determinantal complexity via the Mignon–Ressayre Hessian method**, and **order-oblivious functional lower bounds against linear Ideal Proof System (`IPS_LIN`) refutations with Read-Once Oblivious Algebraic Branching Program (`roABP`) cofactors**.

In plain mathematical terms, the package establishes four interconnected groups of theorems:
1. **Explicit Binary Matrix & 3-Tensor Super-Logarithmic Rigidity over $\mathbb{F}_2$:**
   - Using character-sum overlap bounds for distinct subsets of monic irreducible polynomials over $\mathbb{F}_p$ ($p \ge 2^B$, $B \ge 64$), the explicit $p \times p$ binary Legendre–Hankel matrix $L_p[x, y] = \mathbf{1}[\chi_2(x + y) = -1]$ (`legendreHankelF2 p`) and its circulant Toeplitz reindexing $T_p[x, y] = \mathbf{1}[\chi_2(x - y) = -1]$ (`circulantLegendreToeplitzF2 p`) both satisfy Valiant matrix rigidity $> \delta\,p^2$ at rank threshold $\lfloor Bu / (32v) \rfloor \cdot \lfloor B/2 \rfloor - 1$ for every $\delta \in [0, 1/2)$ and positive integers $u, v$ obeying the dyadic parameter relation $1 \le 2^v (1 - 2\delta)^u$, the lower bound $32v \le Bu$, and the degree cap $2 \cdot (2 \lfloor Bu / (32v) \rfloor) \le 2^{\lfloor B/8 \rfloor}$ (`legendreHankelF2_superlog_rigidity_any_delta`, `circulantLegendreToeplitzF2_superlog_rigidity_any_delta`).
   - Replacing linear shifts with monic irreducible quadratics $x^2 + yx + z$ yields an analogous CP-rank rigidity lower bound $> \delta \cdot p \cdot \lfloor p(p-1)/2 \rfloor$ at rank threshold $\lfloor Bu / (48v) \rfloor \cdot (2B) - 1$ for the explicit $p \times p \times p$ binary 3-tensor `tensor3QuadF2 p`, under the matching tensor hypotheses $48v \le Bu$ and $4 \cdot (2 \lfloor Bu / (48v) \rfloor) \le 2^{\lfloor B/8 \rfloor}$ (`tensor3_quad_f2_cp_superlog_rigidity`).
2. **Simultaneous Unconditional Proof-Complexity Lower Bounds & Refutational Completeness on a 4-Local Expander System (`Goldreich4Spec`):**
   - For every $k \ge 2^{103}$, there exists (nonconstructively, via probabilistic boundary expansion) a finite 4-local $\mathbb{F}_2$-constraint system `spec : Goldreich4Spec (2 * k) (2 * k + 1) 3` and an avoided target `y` such that **simultaneously**:
     - every Nullstellensatz refutation over $\mathbb{F}_2$ requires degree $\ge \lfloor k / 2^{99} \rfloor$;
     - every Polynomial Calculus (`PC`) and Polynomial Calculus with Resolution (`PCR`) refutation requires variable-support degree $\ge \lfloor k / 2^{99} \rfloor$ and exponential monomial size $\ge 2^{\lfloor k / 2^{204} \rfloor}$ (`bounty4b_goldreich4_pcr_and_pc_size_exp_unconditional`);
     - every general-DAG `Res(⊕)` refutation using the Itsykson–Sokolov `Res-Lin` / `Sem-Lin` inference rules (`semWeak`, general-side-clause `res`, and two-premise `sem2`) together with an enlarged `Goldreich4` axiom set (`q.deg ≤ 3`, which admits all four 3-literal linear pin clauses and all eight 4-CNF pin clauses, so the bound transfers to both standard encodings) requires maximum falsity-polynomial degree `pf.maxPolyDeg` (bounded above by the maximum across all clauses of semantic affine-codimension width, duplicate-free literal count, and raw list length `pf.maxWidth`) satisfying $\lfloor k / 2^{99} \rfloor \le 3 \cdot \mathrm{pf.maxPolyDeg}$ and $\mathrm{pf.maxPolyDeg} \le \mathrm{pf.maxWidth}$ (`bounty4b_goldreich4_resxor_width_omega_m`, bundled with inner-product discrepancy, fiber, and support estimates on a single witness `(spec, y)` in `wave37_mac_resxor_entropy_and_bounty4b_master`; the full Walsh identity is proved separately in `ResXor.lean`).
   - **Soundness & Refutational Completeness (Non-Vacuity):** For *every* `spec : Goldreich4Spec m N Δ_Q` and *every* target `y`, `Nonempty (ResXorProof spec y) ↔ spec.toPrinter.Avoids y` (`goldreich4_resxor_complete`, whose completeness direction builds an explicit refutation solely from standard 3-literal linear pin clauses using `semWeak` and `res`), certifying that the width lower bound is sound, complete, and genuinely non-vacuous on the expander family above.
   - For every $k \ge 2^{100}$, `wave36b_hybrid_swap_fmm_and_bounty4b_master` quantifies a separate expander pin witness `(spec, y)` with a degree-$\lfloor k / 2^{99} \rfloor$ dual-linear functional, empty syzygy-certificate theorem, and split-branch depth lower bounds, paired with exact 1-bit swap singlet identities, the numerical binomial-sum bound `swapRowRank lam i * swapColRank lam i ≤ 12^lam`, the recurrence bound `ttnBits f ≤ 4 * f`, and rational rate/hybrid inequalities.
3. **Arbitrary-Field Mignon–Ressayre Hessian Lower Bound & $\mathrm{dc}_{\mathbb{F}_2}(\mathrm{HC}_4) \ge 6$:**
   - Over *every* field $K$ (including characteristic $2$), if a multivariate polynomial $f$ admits an exact $n \times n$ affine determinantal representation (`HasExactDet n f`) and vanishes at $a$, then $\mathrm{rank}_K(H_f(a)) \le 2n$ (`mignon_ressayre_hessian_lb_any_field`).
   - Evaluating at the explicit 9-edge zero witness `hc4ZeroWitness` for the 4-vertex Hamiltonian cycle polynomial `hcPolyF2 4` over $\mathbb{F}_2$ certifies Hessian rank $\ge 12$ and therefore exact determinantal complexity $\ge 6$ (`hc4_exact_det_lb_f2`).
4. **Order-Oblivious Functional `IPS_LIN` Lower Bound against Prefix-Cut Width-$w$ Factorizations (`AnyOrderRoABP`) over $\mathbb{F}_2$:**
   - For every $m \ge 1$, every variable ordering `ord` of the $2m + \binom{2m}{2}$ variables of the $K_{2m}$ selector split system `obliviousAxiomsF2 m`, and every `IPSLinRefutation` over $\mathbb{F}_2$ whose `F`-axiom cofactors (`pf.cofactors i.castSucc`) are functionally computed on $\{0, 1\}^V$ by `AnyOrderRoABP`s of width $w$ in order `ord` (defined directly as a sum of $w$ separated left/right functions across every prefix cut of `ord` — a property satisfied by ordinary width-$w$ layered roABPs, though Lean does not define a separate layered graph type or translation), the width obeys $2^m \le 2mw$ (`orderOblivious_roabp_ipsLin_exp_lb_f2`), even with arbitrary unrestricted Boolean-axiom cofactors `boolCofactors` and an unconstrained final product-axiom cofactor.

---

## Challenge Provenance & Prior Literature Attribution

| Paper | Contribution Credited | Role in `algebraic-rigidity-and-ips` |
|---|---|---|
| Thierry Mignon & Nicolas Ressayre (*IMRN* 2004) | Hessian-rank lower bound $\mathrm{rank}(H_f(a)) \le 2n$ for exact determinantal representations | Formalized over *arbitrary* fields (including $\mathrm{char}\,K = 2$) and applied to `HC_4` over $\mathbb{F}_2$ (`mignon_ressayre_hessian_lb_any_field`, `hc4_exact_det_lb_f2`) |
| Russell Impagliazzo, Pavel Pudlák & Jiří Sgall (*CC* 1999); Michael Alekhnovich & Alexander Razborov (*FOCS* 2001 / *Steklov* 2003); Dmitry Itsykson & Dmitry Sokolov (*APAL* 2020) | Polynomial Calculus size–degree tradeoff (*Lower Bounds for the Polynomial Calculus and the Gröbner Basis Algorithm*), expander-based degree lower bounds, and `Res(⊕)` proof system | Adapted to the 4-local expander constraint system `Goldreich4Spec`, extended with general-DAG `Res(⊕)` width lower bounds, constructive refutational completeness (`goldreich4_resxor_complete`), and dual-linear / split-branch bounds |
| Leslie Valiant (1977); Josh Alman & Lijie Chen (*FOCS* 2019); Josh Alman (`arXiv:2608.06592`, 2026) | Matrix rigidity definition, *Efficient Construction of Rigid Matrices Using an NP Oracle*, and superlogarithmic-rank overlap-to-rigidity lemma (Lemma 2) | Exact `matrixRigidity` and 3-tensor `tensor3CPRigidity` definitions; super-logarithmic $\mathbb{F}_2$ lower bounds via character-sum overlap bounds |
| Joshua Grochow & Toniann Pitassi (*JACM* 2018); Michael Forbes, Amir Shpilka, Iddo Tzameret & Avi Wigderson (*Theory of Computing* 2021) | Ideal Proof System (`IPS`) and *Proof Complexity Lower Bounds from Algebraic Circuit Complexity* (`roABP`-`IPS`) | Adapted to the order-oblivious $K_{2m}$ selector split system over $\mathbb{F}_2$ (`orderOblivious_roabp_ipsLin_exp_lb_f2`) |

### Scope Disclosure (Page 1)

* **Shared Statement Modules:** To keep [`Challenge.lean`](./Challenge.lean) concise (`139` lines) while maintaining exact `lake comparator` declaration identity across all four domains, the shared pure-Mathlib definitions live in `AlgebraicRigidityIPS/Statements/*.lean` (imported by both `Challenge.lean` and `Solution.lean`; none of the 11 headline theorems are proved in `Statements/`).
* **Exact Rigidity Regime:** For any fixed error density $0 < \delta < 1/2$, choosing $B = \lfloor \log_2 p \rfloor$ and fixed positive integers $u, v$ satisfying $1 \le 2^v (1 - 2\delta)^u$ yields an attainable super-logarithmic rank threshold of order $\Theta\bigl(\frac{\log^2 p}{\log(1/(1-2\delta))}\bigr)$ (and at $\delta = 0$, the theorem holds with $u/v$ bounded by the degree cap `hDk_le`, which prevents vacuous rank thresholds $\ge p$). This is the super-logarithmic $\Theta(\log^2 p)$ regime, not Valiant's linear target-rank $\varepsilon p$ or near-linear $\Omega(p / \log\log p)$ regime; the 3-tensor theorem uses its own factor `48` and degree cap `4 * (2 * (B * u / (48 * v))) ≤ 2 ^ (B / 8)`.
* **Proof-System & `IPS_LIN` Model Boundaries:**
  - In `bounty4b_goldreich4_pcr_and_pc_size_exp_unconditional` and `wave37_mac_resxor_entropy_and_bounty4b_master`, the expander system `(spec, y)` is proved to exist non-constructively for every $k \ge 2^{103}$ (via probabilistic boundary expansion); constants ($2^{99}$, $2^{204}$) are concrete unoptimized proof-engineering constants. `wave36b_hybrid_swap_fmm_and_bounty4b_master` separately quantifies its witness `(spec, y)` for $k \ge 2^{100}$; its quantities `swapRowRank`, `swapColRank`, and `ttnBits` are defined directly as explicit binomial sums and a recurrence, and the master theorem establishes exact numerical bounds on those quantities.
  - `goldreich4_resxor_complete` proves the full soundness-and-completeness biconditional `Nonempty (ResXorProof spec y) ↔ spec.toPrinter.Avoids y` for the Itsykson–Sokolov `Res-Lin` / `Sem-Lin` inference rules (`semWeak`, general-side-clause `res`, `sem2`) with the enlarged `Goldreich4` axiom set (`q.deg ≤ 3`, admitting both standard 3-literal linear and 4-CNF pin encodings), confirming non-vacuity of the semantic degree-width bound `D ≤ 3 * pf.maxPolyDeg` (`≤ 3 * pf.maxWidth`).
  - `orderOblivious_roabp_ipsLin_exp_lb_f2` bounds *linear-in-axioms* `IPSLinRefutation` certificates where every problem-axiom cofactor `pf.cofactors i.castSucc` (for the $2\binom{2m}{2}$ 3-CNF axioms; the final product axiom `obliviousG0F2` is excluded via `i.castSucc` and Boolean-axiom cofactors `boolCofactors` are completely unrestricted) is computed functionally on $\{0, 1\}^V$ by a width-$w$ `AnyOrderRoABP` in the same variable order `ord` — where `AnyOrderRoABP` is defined directly by requiring a rank-$\le w$ separated factorization across every prefix cut of `ord` (ordinary width-$w$ layered roABPs give such factorizations by cutting at the $w$ states, though no separate layered graph definition or translation is formalized in Lean). It does not claim a general `IPS` lower bound.
* **Pure Complexity Scope:** `Goldreich4Spec` is treated purely as a finite 4-local expander constraint-satisfaction system for proof complexity.

For the full mathematical exposition and theorem index, see [`PROOF.md`](./PROOF.md).

---

## Headline Theorems (in `Challenge.lean` and `Solution.lean`)

All 11 headline theorems are declared in [`Challenge.lean`](./Challenge.lean) and proved without `sorry` in [`Solution.lean`](./Solution.lean) inside `namespace AlgebraicRigidityIPS`:

```lean
-- 1–3. Explicit Binary Matrix & 3-Tensor Rigidity over F_2
theorem legendreHankelF2_superlog_rigidity_any_delta {p B u v : ℕ} [Fact p.Prime]
    (hp_B : 2 ^ B ≤ p) (hB64 : 64 ≤ B) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hu_pos : 0 < u) (hv_pos : 0 < v) (hdyadic : (1 : ℝ) ≤ (2 : ℝ) ^ v * (1 - 2 * δ) ^ u)
    (hBu : 32 * v ≤ B * u) (hDk_le : 2 * (2 * (B * u / (32 * v))) ≤ 2 ^ (B / 8)) :
    δ * ((p : ℝ) ^ 2) < (matrixRigidity (legendreHankelF2 p) ((B * u / (32 * v)) * (B / 2) - 1) : ℝ)

theorem circulantLegendreToeplitzF2_superlog_rigidity_any_delta {p B u v : ℕ} [Fact p.Prime]
    (hp_B : 2 ^ B ≤ p) (hB64 : 64 ≤ B) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hu_pos : 0 < u) (hv_pos : 0 < v) (hdyadic : (1 : ℝ) ≤ (2 : ℝ) ^ v * (1 - 2 * δ) ^ u)
    (hBu : 32 * v ≤ B * u) (hDk_le : 2 * (2 * (B * u / (32 * v))) ≤ 2 ^ (B / 8)) :
    δ * ((p : ℝ) ^ 2) < (matrixRigidity (circulantLegendreToeplitzF2 p) ((B * u / (32 * v)) * (B / 2) - 1) : ℝ)

theorem tensor3_quad_f2_cp_superlog_rigidity {p B u v : ℕ} [Fact p.Prime]
    (hp_B : 2 ^ B ≤ p) (hB64 : 64 ≤ B) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hu_pos : 0 < u) (hv_pos : 0 < v) (hdyadic : (1 : ℝ) ≤ (2 : ℝ) ^ v * (1 - 2 * δ) ^ u)
    (hBu : 48 * v ≤ B * u) (hDk_le : 4 * (2 * (B * u / (48 * v))) ≤ 2 ^ (B / 8)) :
    δ * ((p : ℝ) * ((p * (p - 1) / 2 : ℕ) : ℝ)) <
      (tensor3CPRigidity (tensor3QuadF2 p) ((B * u / (48 * v)) * (2 * B) - 1) : ℝ)

-- 4–7. Exponential PC/PCR Size, General-DAG Res(⊕) Width & Completeness, and Master Bundle
theorem bounty4b_goldreich4_pcr_and_pc_size_exp_unconditional (k : ℕ) (hk : 2 ^ 103 ≤ k) :
    ∃ (spec : Goldreich4Spec (2 * k) (2 * k + 1) 3) (y : Fin (2 * k + 1) → ZMod 2),
      spec.toPrinter.Avoids y ∧
      (∀ pf : NSProof (ZMod 2) (2 * k) (goldreich4PCAxioms spec y), k / 2 ^ 99 ≤ pf.degree) ∧
      (∀ pf : PCProof (ZMod 2) (2 * k) (goldreich4PCAxioms spec y),
        k / 2 ^ 99 ≤ pf.varDegree ∧ 2 ^ (k / 2 ^ 204) ≤ pf.monomialSize) ∧
      (∀ pf : PCProof (ZMod 2) (2 * (2 * k)) (goldreich4PCRAxioms spec y),
        k / 2 ^ 99 ≤ pf.varDegree ∧ 2 ^ (k / 2 ^ 204) ≤ pf.monomialSize)

theorem bounty4b_goldreich4_resxor_width_omega_m {m N Δ_Q s_max D : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (hExp : IsGoldreich4BoundaryExpander spec s_max)
    (y : Fin N → ZMod 2) (hD5 : 5 ≤ D) (hD : 192 * D ≤ s_max)
    (pf : ResXorProof spec y) : D ≤ 3 * pf.maxPolyDeg ∧ pf.maxPolyDeg ≤ pf.maxWidth

theorem goldreich4_resxor_complete {m N Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2) :
    Nonempty (ResXorProof spec y) ↔ spec.toPrinter.Avoids y

theorem wave37_mac_resxor_entropy_and_bounty4b_master (k : ℕ) (hk : 2 ^ 103 ≤ k) : ...

-- 8–10. Arbitrary-Field Mignon–Ressayre Hessian Bound, HC_4 over F_2, & Any-Order roABP IPS_LIN
theorem mignon_ressayre_hessian_lb_any_field {K V : Type*} [Field K] [Fintype V]
    {n : ℕ} {f : MvPolynomial V K} (hdet : HasExactDet n f) (a : V → K)
    (hzero : MvPolynomial.eval a f = 0) :
    (hessianMatrix f a).rank ≤ 2 * n

theorem hc4_exact_det_lb_f2 :
    MvPolynomial.eval hc4ZeroWitness (hcPolyF2 4) = 0 ∧
    12 ≤ (hessianMatrix (hcPolyF2 4) hc4ZeroWitness).rank ∧
    ∀ n : ℕ, HasExactDet n (hcPolyF2 4) → 6 ≤ n

theorem orderOblivious_roabp_ipsLin_exp_lb_f2 {m w : ℕ} (hm : 1 ≤ m)
    (ord : ObliviousVar m ≃ Fin (Fintype.card (ObliviousVar m)))
    (pf : IPSLinRefutation (ZMod 2) (ObliviousVar m) (obliviousAxiomsF2 m))
    (P : ∀ i : Fin (Fintype.card (K2mEdge m × Bool)),
      AnyOrderRoABP (ZMod 2) (ObliviousVar m) ord w (pf.cofactors i.castSucc)) :
    2 ^ m ≤ 2 * m * w

-- 11. Hybrid Swap Identities, Rate Inequalities, & Dual-Linear / Syzygy / Split-Branch Master
theorem wave36b_hybrid_swap_fmm_and_bounty4b_master (k : ℕ) (hk : 2 ^ 100 ≤ k) : ...
```

---

## Package Layout

| File / Directory | Lines | Role |
|---|---:|---|
| [`Challenge.lean`](./Challenge.lean) | 139 | Pure-Mathlib4 statement interface (11 `sorry`-stubbed headline theorems importing `Statements/`) |
| [`Solution.lean`](./Solution.lean) | 3 | Comparator solution root re-exporting `AlgebraicRigidityIPS` |
| [`Audit.lean`](./Audit.lean) | 201 | `#print axioms` audit and programmatic `Challenge` vs. `Solution` check (119 shared declarations + 11 headline theorems) |
| [`AlgebraicRigidityIPS.lean`](./AlgebraicRigidityIPS.lean) | 139 | Library root assembling and exporting all 11 headline theorems |
| `AlgebraicRigidityIPS/Statements/` (9 files) | 1,087 | Pure-Mathlib4 definitions shared between `Challenge.lean` and `Solution.lean` |
| [`AlgebraicRigidityIPS/Rigidity.lean`](./AlgebraicRigidityIPS/Rigidity.lean) | 2,144 | Overlap-to-rigidity transfer for binary matrices and 3-tensors |
| [`AlgebraicRigidityIPS/CharacterSums.lean`](./AlgebraicRigidityIPS/CharacterSums.lean) | 4,859 | Character-sum overlap bounds for irreducible linear and quadratic polynomials over $\mathbb{F}_p$ |
| [`AlgebraicRigidityIPS/DeterminantsAndIPS.lean`](./AlgebraicRigidityIPS/DeterminantsAndIPS.lean) | 3,181 | Arbitrary-field Mignon–Ressayre Hessian rank bound, `HC_4` witness, and order-oblivious `roABP` `IPS_LIN` lower bound |
| [`AlgebraicRigidityIPS/HybridSwap.lean`](./AlgebraicRigidityIPS/HybridSwap.lean) | 3,389 | 1-bit swap outer-product decomposition, `12^λ` binomial-sum product bound, TTN budget, and dual-linear / syzygy / split-branch bounds |
| [`AlgebraicRigidityIPS/ResXor.lean`](./AlgebraicRigidityIPS/ResXor.lean) | 3,688 | PC/PCR exponential monomial-size, General-DAG Itsykson–Sokolov `Res-Lin` / `Sem-Lin` semantic degree-width lower bounds (`D ≤ 3 * pf.maxPolyDeg`), and soundness/completeness (`goldreich4_resxor_complete`) on `Goldreich4Spec` |
| `AlgebraicRigidityIPS/{BooleanPolynomials,DualLinear,Expansion,LocalMaps,PolynomialCalculus,PolynomialModels,QuadraticClosure}.lean` | 4,210 | Supporting Boolean ring, boundary-expansion, quadratic closure, and proof-system modules |
| [`comparator.json`](./comparator.json) | — | `lake comparator` specification (`enable_nanoda: true`) |
| [`formalization.yaml`](./formalization.yaml) | — | `formalization.yaml` v0.4 metadata manifest |
| [`PROOF.md`](./PROOF.md) | — | Mathematical proof guide and theorem index |
| [`LICENSE`](./LICENSE) | — | Apache License, Version 2.0 |

---

## Building and Verifying

Requirements: Lean 4 `v4.36.0` ([`lean-toolchain`](./lean-toolchain)) and Mathlib4 `v4.36.0` ([`lake-manifest.json`](./lake-manifest.json)).

```bash
# 1. Fetch Mathlib4 cache (optional)
lake exe cache get

# 2. Build Challenge, library/Solution with --wfail, and Audit
lake build Challenge && lake build --wfail AlgebraicRigidityIPS Solution Audit

# 3. Run Lean 4's Comparator (with Nanoda independent kernel check)
export PATH="$(dirname "$(elan which lean)"):$PATH"
lake comparator
# On hosts without bubblewrap (`bwrap`):
lake comparator --inadvisably-no-sandbox
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](./LICENSE)).
