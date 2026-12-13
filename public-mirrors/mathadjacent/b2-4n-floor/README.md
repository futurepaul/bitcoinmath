# `b2-4n-floor`: Tightened `4n − 8d` Full-`B_2` Circuit Lower Bounds, Computable Explicit `4N − O(N^{4/5})` Affine Dispersers, and Exact Beyond-`4n` Farkas Barriers

> **Lean Toolchain:** `leanprover/lean4:v4.36.0` · **Mathlib4:** `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
> **Verification Standard:** Self-contained Lean 4 (`module`) package prepared for Palomar submission pending a public commit pin (`Challenge.lean`, `Solution.lean`, `Audit.lean`, `comparator.json`, `formalization.yaml`). Zero `sorry` outside `Challenge.lean`, zero custom `axiom`, zero `native_decide`; all 16 headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
> **Author & Methodology Disclosure:** Authored by Paul Miller with AI assistance and mechanically verified in the Lean 4 kernel (plus `Audit.lean` and `lake comparator` / `nanoda_bin`). Prior to external peer review, results are presented as *proved and verified here* rather than claimed as peer-reviewed priority results.

---

## Abstract

This standalone, pure-Mathlib4 Lean 4 formalization proves unconditional circuit-size lower bounds over the **full 16-gate binary Boolean basis $B_2$** for $d$-dimensional affine dispersers, together with a computable bit-vector variant of the Ben-Sasson–Kopparty affine disperser yielding a $4N - 2^{15} N^{4/5}$ circuit-size lower bound (`explicit_computable_bskBits_4n_sub_n45`) for existentially selected padded functions (`padBoolFn hMN (bskFnBits pLow r t)`) with prime-degree irreducible moduli, and exact rational linear-programming duality barriers for the pairing, triplet, and extended local-potential transition systems studied here. No absolute circuit lower-bound record or priority claim on the $4n - 8d$ bound is asserted: a public November 5, 2026 CircuitBreaker submission (`Layr-Labs/circuitbreaker-llm-verifier`) already presents the exact $4n - 8d$ bound and same potential function (with a November 9 follow-up claiming $4n - 8d + 5$ for $d \ge 2$), CSLib Frontier already formalizes $4n - 9d$, and separate superlinear Element Distinctness circuit lower bounds were reported by OpenAI / Weis / Robin.

In plain mathematical terms, the package establishes five interconnected results:
1. **Demenkov–Kulikov `3n − 4d` and Tightened LP-Optimal `4n − 8d`:** Every unrestricted full-$B_2$ circuit computing a $d$-dimensional affine disperser on $n$ bits requires both $|C| \ge 3n - 4d$ (active up to $d < 3n/4$, including explicit Inner Product $\mathrm{IP}_k$ at $d = n/2 + 1$) and $|C| \ge 4n - 8d$ (tightening Mishra–Santhanam's $4n - 10d$ penalty by $+2d$ via the LP-optimal potential $W = s + 2q + 4I$ and the Constant-Wire Collision Lemma).
2. **Probabilistic `4n − O(log n)` Existence and the Walsh–Hadamard Certificate Barrier:** Exact finite counting gives non-constructive $d = O(\log n)$ affine dispersers achieving $|C| \ge 4n - O(\log n)$ (whereas Mishra–Santhanam `ECCC TR26-260` rev. 1, Nov. 3, 2026 prove $4n - 10d$ in Theorem 4.1 and obtain an explicit $4n - O(\log n)$ function in $\mathsf{P}$ in Theorem 1.1 via Xin Li's affine disperser). Meanwhile, Parseval's identity ($\sum_\alpha W_f(\alpha)^2 = 4^n \implies \max_\alpha |W_f(\alpha)| \ge 2^{n/2}$) proves that the specific Fourier bias certificate $\max_\alpha |W_f(\alpha)| < 2^d$ can never certify integer $d < \lfloor n/2 \rfloor + 1$ and therefore cannot unlock positive $4n - 8d$ bounds (which require $d < n/2$).
3. **Computable Bit-Vector BSK Variant Achieving `4N − 2^{15} N^{4/5}`:** Formalizing a self-contained finite-field algebraic engine (linear Cauchy–Davenport over prime-degree extensions of $\mathbb{F}_2$, characteristic-2 Moore determinant kernels, monotone tail-dominance, and $W$-fold discrete derivatives) together with a computable `Vector Bool n` bit-vector evaluator `bskFnBits` (implementing a reversed-block, shifted-exponent variant of Ben-Sasson–Kopparty with exponents $2^r - 1, \dots, 3, 1$ in place of $3, 7, \dots, 2^{r+1} - 1$) yields concrete full-$B_2$ milestones $|C| \ge 486{,}640 > 3N$ ($N = 162{,}090$) and $|C| \ge 23{,}591{,}280 > 3.5N$ ($N = 6{,}740{,}262$) for every admissible irreducible modulus, an explicit deficit theorem $4N \le |C| + 2^{15} N^{4/5}$ (`explicit_computable_bskBits_4n_sub_n45`), and $(4 - 1/K)N$ for every $K \ge 1$ (`explicit_computable_bskBits_asymptotic_4n_sub_4_5`).
4. **Exact Universal `c`-Invariant Beyond-`4n` Pairing-LP Barrier:** Across *every* rational pairing-promise entropy cost $c \in \mathbb{Q}$ (affine dispersers at $c = 1$, rational brackets $[0.415, 0.416]$ around the irrational quadratic-variety cost $\log_2(4/3) \approx 0.4150375$, and even $c = 0$), Farkas duality for the specified rational transition system `UniversalPairPotential c γ α β` proves $\gamma \le 4$ for every feasible solution (`universal_pair_farkas_le_4`); **at the optimal slope $\gamma = 4$**, every feasible solution satisfies $\alpha \ge 4$ and $\Gamma = \gamma + \alpha \ge 8$ (`universal_pair_farkas_alpha_ge_4`), attained tightly by the universal primal $(\gamma, \alpha, \beta) = (4, 4, 10 - 8c)$.
5. **Pure-`AND`-Chain vs. Full-`B_2` Tuple-LP Dichotomy & Extended Local-Potential LP Lock:** For the formalized rational transition-inequality systems (`PureANDChainTripletPotential`, `PureANDChainQuadPotential`, `FullB2HybridPairTripletPotential`, `ExtendedLocalPotential`), the pure-`AND`-chain triplet and quadruple LPs achieve exact optima $\gamma = 5, \Gamma = 10$ and $\gamma = 6, \Gamma = 12$ (matching the $5n - 10d$ and $6n - 12d$ step ratios; connecting these pure-`AND` tuple LPs to a full circuit induction is left outside this package), whereas the full-$B_2$ hybrid pair+triplet LP and extended split-weight/degree-1-bonus LP remain locked at $\gamma \le 4$ by independent `XOR`-gadget and asymmetric `AND`-gadget Farkas duals.

---

## Challenge Provenance & Prior Literature Attribution

This formalization stands directly on the affine-disperser and full-$B_2$ gate-elimination lineage and separates prior work, tightenings, and new results explicitly:

| Paper | Contribution Credited | Role in `b2-4n-floor` |
|---|---|---|
| Demenkov–Kulikov (MFCS 2011) | $3n - o(n)$ full-$B_2$ lower bound for affine dispersers | Formalized directly as `affineDisperser_b2_size_ge_3n` ($3n \le |C| + 4d$) |
| Ben-Sasson–Kopparty (STOC 2009 / SICOMP 2012) | Explicit finite-field $O(N^{4/5})$ affine disperser in $\mathsf{P}$ | A reversed-block, shifted-exponent variant ($2^r-1,\dots,3,1$ vs. $3,7,\dots,2^{r+1}-1$) is proved directly from first principles (`linear_cauchy_davenport`, `mooreDet_ne_zero_and_ker`, `wfold_deriv_bskSym`, `bskFn_isAffineDisperser`), tightened $2\times$ in the quadratic term of `bskDimTight`, and compiled to an executable bit-vector evaluator `bskFnBits` |
| Find–Golovnev–Hirsch–Kulikov (FOCS 2016; *Improving $3N$ Circuit Complexity Lower Bounds*, CC 32, article 13, 2023) | $(3 + \frac{1}{86})n - o(n)$ explicit full-$B_2$ bound | Background affine-disperser lineage (whose leading constant is surpassed by $4n - 8d$ for sublinear $d = o(n)$) |
| Li–Yang (STOC 2022, ECCC TR21-023) | $3.10n - o(n)$ explicit full-$B_2$ bound | Background affine-disperser lineage (whose leading constant is surpassed by $4n - 8d$ for sublinear $d = o(n)$) |
| **Om Swostik Mishra & Rahul Santhanam (`ECCC TR26-260`, rev. 1, November 3, 2026)** | **$4n - 10d$ for $d$-dimensional affine dispersers (Theorem 4.1, with counterexample algorithm for efficient $f$), explicit $4n - O(\log n)$ in $\mathsf{P}$ via Xin Li's construction (Theorem 1.1), and Remark 4.3 observing the slope-4 ceiling of their potential** | **Adapted & formalized:** formalized at $4n - 8d$ (`affineDisperser_b2_size_ge_4n_minus_8d`), recovering $4n - 10d$ as a corollary (`mishra_santhanam_4n_minus_10d`); Remark 4.3's slope-ceiling analysis is formalized via rational $c$-invariant, tuple, and extended local-potential LP systems in `FarkasBarrier.lean` |
| **CircuitBreaker submissions (`Layr-Labs/circuitbreaker-llm-verifier`, Nov. 5 & Nov. 9, 2026) & CSLib Frontier** | **Public Nov. 5 CircuitBreaker submission containing the exact $4n - 8d$ bound and the same potential function (Nov. 9 follow-up claiming $4n - 8d + 5$ for $d \ge 2$); CSLib Frontier `AffineDisperser4n.lean` formalizing $4n - 9d$** | **Prior public work explicitly credited:** the $4n - 8d$ bound and potential function are not claimed as original priority; this package provides a self-contained Lean 4 formalization alongside the computable BSK variant and exact rational Farkas LP duality theorems |
| **Formalized in `b2-4n-floor`** | **(1) Self-contained Lean 4 proof of $4n - 8d$ via $W = s + 2q + 4I$ & Constant-Wire Collision Lemma; (2) executable `bskFnBits` + Rabin criterion + concrete $> 3N / > 3.5N$, explicit $4N - 2^{15}N^{4/5}$, and $(4 - 1/K)N$ bounds; (3) exact rational Farkas LP optima and penalty floors for the formalized pairing, tuple, and extended local-potential transition systems** | **Full library builds with `--wfail` (`0 sorry`); the 16 headline theorems in `Challenge.lean` are checked via `Audit.lean` and `lake comparator` (Nanoda)** |

### Scope Disclosure (Page 1)

* **Computability, uniformity, & runtime boundary:** `bskFnBits pLow r t` is a computable Lean function (strict `Array`-backed `Vector Bool n`, zero `noncomputable`, zero `Classical.choose`) given $(n, r, t)$ and the low $n$ bits `pLow` of a monic irreducible degree-$n$ polynomial over $\mathbb{F}_2$. We do **not** formalize a uniform polynomial-time algorithm for selecting $(n, r, t, p_{\mathrm{low}})$ or a formal Turing-machine running-time bound inside Lean. For concrete primes (`n = 5, 7`), irreducibility is kernel-proved via `irreducible_of_prime_deg_rabin` (`irreducible_pLow5`, `irreducible_pLow7`); for arbitrary $N \ge 2^{50}$ with $q = \lfloor \log_2 N / 5 \rfloor$, `exists_irred_monicPolyOfBits`, `explicit_computable_bskBits_4n_sub_n45`, and `explicit_computable_bskBits_asymptotic_4n_sub_4_5` prove **existence** of the prime $n \in (2^{3q}, 2^{3q+1}]$ and irreducible modulus `pLow` via Bertrand's postulate and cyclic-unit generators in `GaloisField 2 n` (their proofs internally construct witnesses obeying $1 \le t \le r \le n$, though the exported existential statements omit those inequalities and state `Nat.Prime n ∧ Irreducible (monicPolyOfBits pLow)`).
* **Complementarity of `4n − 8d` vs. `3n − 4d`:** Comparing leading constants ($4n$ vs. $3n$) applies in the sublinear regime $d = o(n)$ (e.g., `O(log n)` dispersers, or `bskDimTight` under the balanced parameter choice $r = \lfloor N/n \rfloor$, $t = \lfloor \sqrt{r} \rfloor$ in `ExplicitBSK.lean`—whereas for arbitrary parameters such as $r = t = 1$, `bskDimTight n 1 1 = n`). Pointwise, $4n - 8d$ exceeds $3n - 4d$ whenever $d < n/4$. In the intermediate regime $n/4 < d < n/2$, $4n - 8d$ remains positive, but $3n - 4d$ is strictly stronger; for $n/2 \le d < 3n/4$ (such as Inner Product $\mathrm{IP}_k$ with $d = k + 1 = n/2 + 1$), $4n - 8d$ is vacuous while `affineDisperser_b2_size_ge_3n` still yields $2k \le |C| + 4$ (`innerProd_b2_size_ge`).
* **Circuit-model convention vs. Mishra–Santhanam §2.1 & Farkas LP scope:** In `B2Circuit`, output wires may point directly to primary inputs (`B2Wire.input`) and constant inputs are not provided as free vertices (for `n ≥ 1`, constant functions are realized at cost `1` via a constant `B2Op` gate fed by an existing input wire). In `FarkasBarrier.lean`, all theorems prove exact rational LP optima over the specified transition-inequality structures (`UniversalPairPotential`, `PureANDChainTripletPotential`, `FullB2HybridPairTripletPotential`, `ExtendedLocalPotential`); they do not assert a meta-theorem over all conceivable non-local circuit arguments, nor do the pure-`AND` tuple LP optima formalize a separate pure-`AND` circuit gate-elimination induction.

For the full mathematical exposition and Theorem-to-Lean Concordance table, see [`PROOF.md`](./PROOF.md).

---

## Headline Theorems (in `Challenge.lean` and `Solution.lean`)

All 16 headline theorems are declared in [`Challenge.lean`](./Challenge.lean) and exported without `sorry` by [`Solution.lean`](./Solution.lean) inside `namespace B2FourNFloor`:

```lean
-- 1. Demenkov–Kulikov (MFCS 2011): 3n - 4d in full B_2
theorem affineDisperser_b2_size_ge_3n {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsAffineDisperser f d) (C : B2Circuit n 1)
    (hcomp : ∀ x : Fin n → Bool, C.eval x 0 = f x) :
    3 * n ≤ C.size + 4 * d

-- 2. Mishra–Santhanam (ECCC TR26-260): 4n - 10d in full B_2
theorem mishra_santhanam_4n_minus_10d {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsAffineDisperser f d) (C : B2Circuit n 1)
    (hcomp : ∀ x : Fin n → Bool, C.eval x 0 = f x) :
    4 * n ≤ C.size + 10 * d

-- 3. Tightened LP-Optimal 4n - 8d in full B_2
theorem affineDisperser_b2_size_ge_4n_minus_8d {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsAffineDisperser f d) (C : B2Circuit n 1)
    (hcomp : ∀ x : Fin n → Bool, C.eval x 0 = f x) :
    4 * n ≤ C.size + 8 * d

-- 4. Unconditional Probabilistic 4n - O(log n) Existence
theorem exists_func_b2_size_ge_4n_sub_log (n : ℕ) (hn : 1 ≤ n) :
    ∃ f : (Fin n → Bool) → Bool,
      ∀ (C : B2Circuit n 1), (∀ x : Fin n → Bool, C.eval x 0 = f x) →
        4 * n ≤ C.size + 8 * logDisperserDim n

-- 5. Walsh–Hadamard Parseval Barrier
theorem walsh_parseval_barrier {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∃ α : Fin n → ZMod 2, (2 ^ n : ℤ) ≤ (walshCoeff f α) ^ 2

-- 6–11. Computable BSK Variant 4N - 8D, Irreducible Modulus Existence, Concrete Milestones, 4N - 2^15 N^(4/5), & Asymptotic (4 - 1/K)N
theorem bskFnBits_b2_size_ge_4n_minus_8d {n r t : ℕ} (hn_prime : Nat.Prime n)
    (ht : 1 ≤ t) (htr : t ≤ r) (hrn : r ≤ n)
    (pLow : Fin n → Bool) (hp_irred : Irreducible (monicPolyOfBits pLow))
    (C : B2Circuit (r * n) 1) (hcomp : ∀ x : Fin (r * n) → Bool, C.eval x 0 = bskFnBits pLow r t x) :
    4 * (r * n) ≤ C.size + 8 * bskDimTight n r t

theorem exists_irred_monicPolyOfBits (n : ℕ) (hn : 1 ≤ n) :
    ∃ pLow : Fin n → Bool, Irreducible (monicPolyOfBits pLow)

theorem explicit_bsk_milestone_gt_3n
    (pLow : Fin 1801 → Bool) (hp_irred : Irreducible (monicPolyOfBits pLow))
    (C : B2Circuit (90 * 1801) 1) (hcomp : ∀ x, C.eval x 0 = bskFnBits pLow 90 10 x) :
    486640 ≤ C.size ∧ 3 * (90 * 1801) < C.size

theorem explicit_bsk_milestone_gt_3_5n
    (pLow : Fin 22027 → Bool) (hp_irred : Irreducible (monicPolyOfBits pLow))
    (C : B2Circuit (306 * 22027) 1) (hcomp : ∀ x, C.eval x 0 = bskFnBits pLow 306 18 x) :
    23591280 ≤ C.size ∧ 7 * (306 * 22027) < 2 * C.size

theorem explicit_computable_bskBits_asymptotic_4n_sub_4_5 :
    ∀ K : ℕ, 1 ≤ K → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ (n r t : ℕ) (hMN : r * n ≤ N) (pLow : Fin n → Bool),
        Nat.Prime n ∧ Irreducible (monicPolyOfBits pLow) ∧
        let f : (Fin N → Bool) → Bool := padBoolFn hMN (bskFnBits pLow r t)
        ∀ C : B2Circuit N 1, (∀ x, C.eval x 0 = f x) → (4 * K - 1) * N ≤ K * C.size

theorem explicit_computable_bskBits_4n_sub_n45 :
    ∀ N : ℕ, 2 ^ 50 ≤ N →
      ∃ (n r t : ℕ) (hMN : r * n ≤ N) (pLow : Fin n → Bool),
        Nat.Prime n ∧ Irreducible (monicPolyOfBits pLow) ∧
        let f : (Fin N → Bool) → Bool := padBoolFn hMN (bskFnBits pLow r t)
        ∀ C : B2Circuit N 1, (∀ x, C.eval x 0 = f x) →
          4 * N ≤ C.size + 2 ^ 15 * 2 ^ (4 * (Nat.log 2 N / 5)) ∧
          (2 ^ (4 * (Nat.log 2 N / 5))) ^ 5 ≤ N ^ 4

-- 12–16. Exact Universal c-Invariant Beyond-4n Farkas Barriers & Triplet/Extended-Potential Dichotomy
theorem universal_pair_farkas_le_4 {c γ α β : ℚ} (h : UniversalPairPotential c γ α β) : γ ≤ 4
theorem universal_pair_farkas_alpha_ge_4 {c α β : ℚ} (h : UniversalPairPotential c 4 α β) : 4 ≤ α ∧ 8 ≤ 4 + α
theorem triplet_pure_and_chain_5n_tight :
    PureANDChainTripletPotential 5 5 8 ∧
    (∀ γ α β₃, PureANDChainTripletPotential γ α β₃ → γ ≤ 5) ∧
    (∀ α β₃, PureANDChainTripletPotential 5 α β₃ → 5 ≤ α)
theorem full_b2_hybrid_triplet_barrier_4n :
    FullB2HybridPairTripletPotential 4 4 2 6 ∧
    (∀ γ α β₂ β₃, FullB2HybridPairTripletPotential γ α β₂ β₃ → γ ≤ 4) ∧
    (∀ α β₂ β₃, FullB2HybridPairTripletPotential 4 α β₂ β₃ → 4 ≤ α)
theorem extended_local_potential_barrier_4n :
    ExtendedLocalPotential 4 1 1 4 2 6 0 ∧
    (∀ γ wA wX α β₂ β₃ δ, ExtendedLocalPotential γ wA wX α β₂ β₃ δ → γ ≤ 4)
```

---

## Package Layout

| File | Lines | Role |
|---|---:|---|
| [`Challenge.lean`](./Challenge.lean) | 298 | Pure-Mathlib4 statement interface (37 public definitions and 16 `sorry`-stubbed headline theorems) |
| [`Solution.lean`](./Solution.lean) | 30 | Comparator solution root re-exporting all proved theorems in `B2FourNFloor` |
| [`Audit.lean`](./Audit.lean) | 145 | `#print axioms` audit and programmatic `Challenge` vs. `Solution` type, body, constructor (`InductiveVal.ctors`), and foundation verification |
| [`B2FourNFloor.lean`](./B2FourNFloor.lean) | 42 | Library root importing all 11 submodules |
| [`B2FourNFloor/Defs.lean`](./B2FourNFloor/Defs.lean) | 217 | Core public definitions matching `Challenge.lean` verbatim |
| [`B2FourNFloor/CircuitCore.lean`](./B2FourNFloor/CircuitCore.lean) | 915 | 16-gate `B2Op` classification, acyclic suffix `simplifyAcyc`, and Constant-Wire Collision Lemma (`simplifyAcyc_collision`) |
| [`B2FourNFloor/FairState.lean`](./B2FourNFloor/FairState.lean) | 1,135 | `PairEntry`, invertible weight-$\le 3$ `AffEq` solver, `FairState n`, subspace extraction, and faithful `B2Circuit` embedding |
| [`B2FourNFloor/FairPrimitives.lean`](./B2FourNFloor/FairPrimitives.lean) | 2,568 | Core `FairState` simplification, affine exchange (`AR`), and pairing (`PC`/`PF`) primitives |
| [`B2FourNFloor/Normalization.lean`](./B2FourNFloor/Normalization.lean) | 1,236 | Multi-constant substitution, collision wrapper, well-founded normalization, and head-AR promotion |
| [`B2FourNFloor/DemenkovKulikov.lean`](./B2FourNFloor/DemenkovKulikov.lean) | 246 | Demenkov–Kulikov `3n - 4d` full-$B_2$ gate-elimination lower bound (`affineDisperser_b2_size_ge_3n`) |
| [`B2FourNFloor/FourNMinus8d.lean`](./B2FourNFloor/FourNMinus8d.lean) | 1,922 | Tightened `4n - 8d` (`affineDisperser_b2_size_ge_4n_minus_8d`) and numerical corollary `4n - 10d` |
| [`B2FourNFloor/ExistenceAndWalsh.lean`](./B2FourNFloor/ExistenceAndWalsh.lean) | 637 | Probabilistic `4n - O(log n)` existence, Walsh–Hadamard Parseval barrier, and explicit `IP_k` bound |
| [`B2FourNFloor/FiniteFieldAlgebra.lean`](./B2FourNFloor/FiniteFieldAlgebra.lean) | 1,485 | Linear Cauchy–Davenport over prime-degree $\mathbb{F}_2$-extensions, char-2 Moore determinant kernel, monotone tail-dominance, and $W$-fold discrete derivative |
| [`B2FourNFloor/ExplicitBSK.lean`](./B2FourNFloor/ExplicitBSK.lean) | 1,914 | Tightened `bskDimTight` pigeonhole, lower-triangular decomposition, computable `bskFnBits` equivalence, Rabin criterion, concrete milestones, `4N - 2^{15} N^{4/5}`, and asymptotic `(4 - 1/K)N` theorems |
| [`B2FourNFloor/FarkasBarrier.lean`](./B2FourNFloor/FarkasBarrier.lean) | 129 | Exact rational Farkas proofs of the universal $c$-invariant $4n$ barrier, pure-`AND`-chain $5n$/$6n$ vs. full-$B_2$ $4n$ dichotomy, and extended local-potential double-lock |
| [`comparator.json`](./comparator.json) | — | `lake comparator` specification (`enable_nanoda: true`) |
| [`formalization.yaml`](./formalization.yaml) | — | `formalization.yaml` v0.4 metadata manifest (prepared for Palomar submission pending public commit pin) |
| [`PROOF.md`](./PROOF.md) | — | Human-readable end-to-end mathematical proof, Theorem-to-Lean Concordance, and bibliography |
| [`LICENSE`](./LICENSE) | — | Apache License, Version 2.0 |
| [`.gitignore`](./.gitignore) | — | Build-artifact ignore rules (`.lake/`, `build/`, `*.olean`, etc.) |

---

## Building and Verifying

Requirements: Lean 4 `v4.36.0` (automatically selected via [`lean-toolchain`](./lean-toolchain)) and Mathlib4 `v4.36.0` (pinned in [`lake-manifest.json`](./lake-manifest.json)).

```bash
# 1. Fetch Mathlib4 cache (optional, avoids building Mathlib from source)
lake exe cache get

# 2. Build Challenge, default targets (B2FourNFloor, Solution) with --wfail, and Audit
lake build Challenge && lake build --wfail B2FourNFloor Solution Audit

# 3. Run Lean 4's Comparator (with Nanoda independent kernel check)
export PATH="$(dirname "$(elan which lean)"):$PATH"
#    On Linux with bubblewrap (`bwrap`):
lake comparator
#    On hosts without `bwrap`:
lake comparator --inadvisably-no-sandbox
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](./LICENSE)).
